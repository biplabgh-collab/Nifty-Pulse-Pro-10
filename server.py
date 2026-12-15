"""
================================================================================
NiftyPulse AI Pro v10.1 — m.Stock (Mirae Asset) Trading API Real-Time 5m Engine
================================================================================
"""

import os
import json
import time
import struct
import asyncio
import logging
import threading
from datetime import datetime, timedelta, timezone
from typing import Dict, List, Optional, Any, Tuple

import requests
from fastapi import FastAPI, WebSocket, WebSocketDisconnect, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import JSONResponse

try:
    import websocket as websocket_client
    WS_LIB_OK = True
except Exception:
    WS_LIB_OK = False

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger("NiftyPulseV101")

IST = timezone(timedelta(hours=5, minutes=30))
DATA_DIR = os.getenv("NP_DATA_DIR", ".").strip() or "."
os.makedirs(DATA_DIR, exist_ok=True)

SETTINGS_FILE = os.path.join(DATA_DIR, "np_v101_settings.json")
SCRIP_CACHE_FILE = os.path.join(DATA_DIR, "mstock_scripmaster.json")

MSTOCK_BASE = "https://api.mstock.trade"
MSTOCK_WS_BASE = "wss://ws.mstock.trade"

DEMO_FALLBACK_ENABLED = os.getenv("ALLOW_DEMO_FALLBACK", "false").strip().lower() in ("1", "true", "yes")


def get_api_key() -> str:
    return (os.getenv("MSTOCK_API_KEY") or "").strip()


MSTOCK_CLIENT_CODE = os.getenv("MSTOCK_CLIENT_CODE", "").strip()
MSTOCK_PASSWORD = os.getenv("MSTOCK_PASSWORD", "").strip()
ENV_MSTOCK_TOKEN = os.getenv("MSTOCK_ACCESS_TOKEN", "").strip()

DEFAULT_SETTINGS = {
    "appTitle": "NiftyPulse AI Pro v10.1",
    "adminPin": os.getenv("ADMIN_PIN", "998877"),
    "activationCodes": os.getenv("ACTIVATION_CODES", "NP-OWNER-2026, NP-USER-02, SW-OWNER-2026"),
    "mstockAccessToken": ENV_MSTOCK_TOKEN,
    "mstockTokenDate": "",
    "entryMinPct": 60,
    "strongMinPct": 72,
    "slAtrMult": 1.35,
    "minSlPts": 16,
    "maxSlPts": 45,
    "rrTarget1": 1.5,
    "rrTarget2": 2.5,
    "niftyLotSize": 75,
    "srZonePts": 22,
    "intradayTickers": "HDFCBANK, RELIANCE, ICICIBANK, SBIN, INFY, TCS, TATAMOTORS, AXISBANK, BHARTIARTL, BAJFINANCE",
    "stockMinPct": 60,
    "stockMaxSlPct": 1.15,
    "fiiCashCr": 1250.0,
    "diiCashCr": 980.0,
    "fiiIndexFutCr": 420.0,
    "fiiDateLabel": "Latest Session",
    "marketOverride": "AUTO",
    "eventBannerText": "",
    "maintenanceMode": False,
    "maintenanceMsg": "NiftyPulse v10.1 updating. Please check back in 1 minute."
}

STOCK_NAMES = {
    "HDFCBANK": "HDFC Bank", "RELIANCE": "Reliance Ind", "ICICIBANK": "ICICI Bank",
    "SBIN": "SBI", "INFY": "Infosys", "TCS": "TCS", "TATAMOTORS": "Tata Motors",
    "AXISBANK": "Axis Bank", "BHARTIARTL": "Bharti Airtel", "BAJFINANCE": "Bajaj Finance",
    "LT": "L&T", "M&M": "M&M", "SUNPHARMA": "Sun Pharma", "KOTAKBANK": "Kotak Bank",
    "TATASTEEL": "Tata Steel", "HINDALCO": "Hindalco", "MARUTI": "Maruti Suzuki",
    "HAL": "HAL", "BEL": "Bharat Elec", "TRENT": "Trent Ltd"
}

HEAVYWEIGHT_WEIGHTS = {
    "HDFCBANK": 11.8, "RELIANCE": 9.4, "ICICIBANK": 8.6,
    "INFY": 6.2, "BHARTIARTL": 4.3, "TCS": 4.1
}

STATE_LOCK = threading.RLock()


def sanitize_token(raw_val: Optional[str]) -> str:
    if not raw_val:
        return ""
    cleaned = str(raw_val).replace("\x00", "").strip()
    if cleaned.lower().startswith("bearer "):
        cleaned = cleaned[7:].strip()
    if " " in cleaned:
        cleaned = cleaned.split()[-1].strip()
    return cleaned


def load_settings() -> Dict[str, Any]:
    with STATE_LOCK:
        data = dict(DEFAULT_SETTINGS)
        if os.path.exists(SETTINGS_FILE):
            try:
                with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
                    saved = json.load(f)
                if isinstance(saved, dict):
                    data.update(saved)
            except Exception as e:
                logger.warning(f"Settings load fallback: {e}")

        data["mstockAccessToken"] = sanitize_token(data.get("mstockAccessToken") or ENV_MSTOCK_TOKEN)
        return data


def save_settings(new_data: Dict[str, Any]) -> Dict[str, Any]:
    with STATE_LOCK:
        cur = load_settings()
        for k in DEFAULT_SETTINGS:
            if k in new_data:
                cur[k] = new_data[k]

        cur["mstockAccessToken"] = sanitize_token(cur.get("mstockAccessToken"))

        if isinstance(cur.get("activationCodes"), list):
            codes = []
            for item in cur["activationCodes"]:
                if isinstance(item, dict) and item.get("code"):
                    codes.append(str(item["code"]).strip().upper())
                elif isinstance(item, str) and item.strip():
                    codes.append(item.strip().upper())
            cur["activationCodes"] = ", ".join(codes)

        for nk in [
            "entryMinPct", "strongMinPct", "slAtrMult", "minSlPts", "maxSlPts",
            "rrTarget1", "rrTarget2", "niftyLotSize", "srZonePts",
            "stockMinPct", "stockMaxSlPct", "fiiCashCr", "diiCashCr", "fiiIndexFutCr"
        ]:
            try:
                cur[nk] = float(cur[nk])
            except Exception:
                pass

        cur["entryMinPct"] = int(max(55, min(85, cur["entryMinPct"])))
        cur["strongMinPct"] = int(max(cur["entryMinPct"] + 5, min(92, cur["strongMinPct"])))
        cur["niftyLotSize"] = int(max(25, min(200, cur["niftyLotSize"])))
        cur["maintenanceMode"] = bool(cur["maintenanceMode"] in [True, "true", "True", 1])

        try:
            with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
                json.dump(cur, f, indent=2)
        except Exception as e:
            logger.warning(f"Settings save warning: {e}")
        return cur


def public_settings(s: Dict[str, Any]) -> Dict[str, Any]:
    hidden = {"adminPin", "activationCodes", "mstockAccessToken"}
    return {k: v for k, v in s.items() if k not in hidden}


def now_ist() -> datetime:
    return datetime.now(IST)


def ist_str() -> str:
    return now_ist().strftime("%I:%M:%S %p IST")


def is_market_open_ist(dt: Optional[datetime] = None) -> bool:
    cur = dt or now_ist()
    if cur.weekday() >= 5:
        return False
    mins = cur.hour * 60 + cur.minute
    return (9 * 60 + 15) <= mins <= (15 * 60 + 30)


def round2(x: float) -> float:
    return round(float(x or 0.0), 2)


def clamp(v: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, v))


def parse_dt_ist(val: Any) -> Optional[datetime]:
    if val is None:
        return None
    if isinstance(val, (int, float)):
        ts = float(val)
        if ts > 1e12:
            ts /= 1000.0
        try:
            return datetime.fromtimestamp(ts, tz=IST)
        except Exception:
            return None
    s = str(val).strip()
    if not s or len(s) < 6:
        return None
    if s.isdigit():
        try:
            ts = float(s)
            if ts > 1e12:
                ts /= 1000.0
            return datetime.fromtimestamp(ts, tz=IST)
        except Exception:
            return None
    for fmt in (
        "%Y-%m-%d %H:%M:%S",
        "%Y-%m-%d %H:%M",
        "%Y-%m-%dT%H:%M:%S%z",
        "%Y-%m-%dT%H:%M:%S",
        "%d-%m-%Y %H:%M:%S",
        "%d-%m-%Y %H:%M",
    ):
        try:
            dt = datetime.strptime(s[:19], fmt)
            return dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
        except Exception:
            continue
    try:
        dt = datetime.fromisoformat(s)
        return dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
    except Exception:
        return None


def ema_series(vals: List[float], period: int) -> List[float]:
    if not vals:
        return []
    k = 2.0 / (period + 1)
    out = [vals[0]]
    for i in range(1, len(vals)):
        out.append(vals[i] * k + out[i - 1] * (1.0 - k))
    return out


def calc_rsi(closes: List[float], period: int = 14) -> float:
    n = len(closes)
    if n < period + 2:
        return 50.0
    gains, losses = 0.0, 0.0
    for i in range(n - period, n):
        d = closes[i] - closes[i - 1]
        if d >= 0:
            gains += d
        else:
            losses -= d
    if losses == 0:
        return 100.0
    rs = (gains / period) / (losses / period)
    return round2(100.0 - (100.0 / (1.0 + rs)))


def calc_atr(bars: List[Dict[str, float]], period: int = 14) -> float:
    n = len(bars)
    if n < period + 2:
        return round2(bars[-1]["c"] * 0.0015) if bars else 15.0
    trs = []
    for i in range(1, n):
        trs.append(max(
            bars[i]["h"] - bars[i]["l"],
            abs(bars[i]["h"] - bars[i - 1]["c"]),
            abs(bars[i]["l"] - bars[i - 1]["c"])
        ))
    sl = trs[-period:]
    return round2(sum(sl) / len(sl))


def resample_bars(bars: List[Dict[str, Any]], factor: int) -> List[Dict[str, Any]]:
    out = []
    for i in range(0, len(bars), factor):
        ch = bars[i:i + factor]
        if not ch:
            continue
        out.append({
            "t": ch[-1]["t"],
            "day": ch[-1]["day"],
            "hhmm": ch[-1]["hhmm"],
            "o": ch[0]["o"],
            "h": max(b["h"] for b in ch),
            "l": min(b["l"] for b in ch),
            "c": ch[-1]["c"],
            "v": sum(b.get("v", 0) for b in ch)
        })
    return out


def calc_supertrend(bars: List[Dict[str, float]], period: int = 10, mult: float = 3.0) -> str:
    n = len(bars)
    if n < period + 3:
        return "NEUTRAL"
    tr = [bars[0]["h"] - bars[0]["l"]]
    for i in range(1, n):
        tr.append(max(
            bars[i]["h"] - bars[i]["l"],
            abs(bars[i]["h"] - bars[i - 1]["c"]),
            abs(bars[i]["l"] - bars[i - 1]["c"])
        ))
    atr = ema_series(tr, period)
    upper, lower, direction = [], [], []
    for k in range(n):
        hl2 = (bars[k]["h"] + bars[k]["l"]) / 2.0
        bu = hl2 + mult * atr[k]
        bl = hl2 - mult * atr[k]
        if k == 0:
            upper.append(bu)
            lower.append(bl)
            direction.append(1)
        else:
            fu = bu if (bu < upper[k - 1] or bars[k - 1]["c"] > upper[k - 1]) else upper[k - 1]
            fl = bl if (bl > lower[k - 1] or bars[k - 1]["c"] < lower[k - 1]) else lower[k - 1]
            upper.append(fu)
            lower.append(fl)
            prev_d = direction[k - 1]
            if prev_d == 1:
                direction.append(-1 if bars[k]["c"] < fl else 1)
            else:
                direction.append(1 if bars[k]["c"] > fu else -1)
    return "BULL" if direction[-1] == 1 else "BEAR"


def calc_session_vwap(bars: List[Dict[str, Any]]) -> Dict[str, Any]:
    if not bars:
        return {"vwap": 0.0, "above": False, "volRatio": 1.0, "volSurge": False}
    last_day = bars[-1]["day"]
    today = [b for b in bars if b["day"] == last_day] or bars[-25:]
    cum_pv, cum_v = 0.0, 0.0
    for b in today:
        tp = (b["h"] + b["l"] + b["c"]) / 3.0
        vol = float(b.get("v", 0) or 0)
        cum_pv += tp * vol
        cum_v += vol
    price = bars[-1]["c"]
    vwap = round2(cum_pv / cum_v) if cum_v > 0 else round2(price)
    prev_vols = [float(b.get("v", 0) or 0) for b in bars[-16:-1] if float(b.get("v", 0) or 0) > 0]
    avg_v = (sum(prev_vols) / len(prev_vols)) if prev_vols else 1.0
    last_v = float(today[-1].get("v", 0) or 0)
    vol_ratio = round2(last_v / avg_v) if avg_v > 0 else 1.0
    return {
        "vwap": vwap,
        "above": price >= vwap,
        "volRatio": vol_ratio,
        "volSurge": vol_ratio >= 1.25
    }


def detect_sr_zones(bars_5m: List[Dict[str, Any]], bars_15m: List[Dict[str, Any]], prev_close: float) -> Dict[str, Any]:
    price = bars_5m[-1]["c"]
    last_day = bars_5m[-1]["day"]
    today_5m = [b for b in bars_5m if b["day"] == last_day]
    prev_5m = [b for b in bars_5m if b["day"] != last_day]

    if prev_5m:
        prev_day = prev_5m[-1]["day"]
        p_bars = [b for b in prev_5m if b["day"] == prev_day]
        pdh = round2(max(b["h"] for b in p_bars))
        pdl = round2(min(b["l"] for b in p_bars))
    else:
        pdh = round2(prev_close * 1.005)
        pdl = round2(prev_close * 0.995)

    pivot = round2((pdh + pdl + prev_close) / 3.0)
    bc_raw = (pdh + pdl) / 2.0
    tc_raw = (pivot - bc_raw) + pivot
    cpr_tc = round2(max(bc_raw, tc_raw))
    cpr_bc = round2(min(bc_raw, tc_raw))
    cpr_width_pct = round2(((cpr_tc - cpr_bc) / pivot) * 100.0) if pivot else 0.3

    orb_bars = today_5m[:3] if len(today_5m) >= 3 else today_5m
    orb_high = round2(max(b["h"] for b in orb_bars)) if orb_bars else round2(price + 20)
    orb_low = round2(min(b["l"] for b in orb_bars)) if orb_bars else round2(price - 20)

    recent_15m = bars_15m[-24:] if len(bars_15m) >= 24 else bars_15m
    swing_res = round2(max(b["h"] for b in recent_15m)) if recent_15m else round2(price + 30)
    swing_sup = round2(min(b["l"] for b in recent_15m)) if recent_15m else round2(price - 30)

    supports = sorted(set([pdl, cpr_bc, orb_low, swing_sup]))
    resistances = sorted(set([pdh, cpr_tc, orb_high, swing_res]))

    nearest_sup = max([s for s in supports if s <= price + 8], default=swing_sup)
    nearest_res = min([r for r in resistances if r >= price - 8], default=swing_res)

    return {
        "pdh": pdh, "pdl": pdl, "pivot": pivot,
        "cprTc": cpr_tc, "cprBc": cpr_bc, "cprWidthPct": cpr_width_pct,
        "cprType": "NARROW (TRENDING)" if cpr_width_pct <= 0.25 else ("WIDE (CHOP)" if cpr_width_pct >= 0.55 else "NORMAL"),
        "orbHigh": orb_high, "orbLow": orb_low,
        "swingSup": swing_sup, "swingRes": swing_res,
        "nearestSup": round2(nearest_sup),
        "nearestRes": round2(nearest_res),
        "distToSup": round2(price - nearest_sup),
        "distToRes": round2(nearest_res - price)
    }


class MacroCache:
    def __init__(self):
        self.last_fetch = 0.0
        self.data = {
            "crude": {"price": 72.10, "pct": -0.85},
            "usdinr": {"price": 84.35, "pct": -0.12},
            "us10y": {"price": 4.18, "pct": -0.60},
            "sp500": {"price": 6050.0, "pct": 0.45}
        }

    def get(self) -> Dict[str, Any]:
        if time.time() - self.last_fetch < 300:
            return self.data
        tickers = [("crude", "BZ=F"), ("usdinr", "INR=X"), ("us10y", "^TNX"), ("sp500", "^GSPC")]
        for key, sym in tickers:
            try:
                url = f"https://query1.finance.yahoo.com/v8/finance/chart/{sym}?range=2d&interval=1d"
                r = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=4)
                if r.status_code == 200:
                    meta = r.json()["chart"]["result"][0]["meta"]
                    p = float(meta.get("regularMarketPrice", 0))
                    pc = float(meta.get("chartPreviousClose", p))
                    if p > 0 and pc > 0:
                        self.data[key] = {"price": round2(p), "pct": round2(((p - pc) / pc) * 100.0)}
            except Exception:
                pass
        self.last_fetch = time.time()
        return self.data


macro_cache = MacroCache()


class MStockLiveEngine:
    def __init__(self):
        self.connected = False
        self.ws_running = False
        self.rest_poller_running = False
        self.last_ws_tick_ts = 0.0
        self.mode_label = "STANDBY (SET MSTOCK TOKEN)"
        self.last_error = ""
        self.ws_app = None
        self.last_login_client_code = ""
        self.last_login_api_flavor = "typeb"
        self._bootstrap_lock = threading.Lock()

        self.tokens: Dict[str, Dict[str, Any]] = {}
        self.token_to_key: Dict[str, str] = {}
        self.live_ticks: Dict[str, Dict[str, Any]] = {}
        self.bars_1m: Dict[str, List[Dict[str, Any]]] = {}
        self.bars_5m: Dict[str, List[Dict[str, Any]]] = {}
        self.prev_close: Dict[str, float] = {}
        self.option_chain_meta: Dict[str, Any] = {}
        self.lock = threading.Lock()

    def _set_diag(self, msg: str):
        if msg:
            self.last_error = str(msg)[:400]
            logger.warning(f"DIAG: {self.last_error}")

    def _headers(self, access_token: str) -> Dict[str, str]:
        return {
            "X-Mirae-Version": "1",
            "Authorization": f"Bearer {access_token}",
            "X-PrivateKey": get_api_key(),
            "Content-Type": "application/json"
        }

    def has_token(self) -> Tuple[bool, str]:
        s = load_settings()
        tok = sanitize_token(s.get("mstockAccessToken") or ENV_MSTOCK_TOKEN)
        api_key = get_api_key()
        return (bool(api_key and tok), tok)

    @staticmethod
    def _safe_json(resp: requests.Response) -> Dict[str, Any]:
        try:
            j = resp.json()
            return j if isinstance(j, dict) else {"raw": str(j)}
        except Exception:
            return {"raw": (resp.text or "").strip()[:300]}

    def login_step1(self, client_code: str, password: str) -> Dict[str, Any]:
        api_key = get_api_key()
        if not api_key:
            return {"ok": False, "error": "MSTOCK_API_KEY missing in Render Environment Variables."}

        cc = (client_code or MSTOCK_CLIENT_CODE).strip()
        pw = (password or MSTOCK_PASSWORD).strip()
        if not cc or not pw:
            return {"ok": False, "error": "Enter both m.Stock Client Code and Password/PIN."}

        self.last_login_client_code = cc
        last_err_msg = ""

        typeb_url = f"{MSTOCK_BASE}/openapi/typeb/connect/login"
        typeb_headers = {
            "X-Mirae-Version": "1",
            "X-PrivateKey": api_key,
            "Content-Type": "application/json"
        }
        typeb_payloads = [
            {"clientcode": cc, "password": pw, "state": "np_v101"},
            {"username": cc, "password": pw, "state": "np_v101"},
        ]

        for payload in typeb_payloads:
            try:
                r = requests.post(typeb_url, json=payload, headers=typeb_headers, timeout=12)
                data = self._safe_json(r)
                logger.info(f"m.Stock TypeB login status={r.status_code} body={data}")
                if r.status_code == 200 and (
                    str(data.get("status", "")).lower() in ("true", "success") or data.get("data")
                ):
                    self.last_login_api_flavor = "typeb"
                    d = data.get("data") or {}
                    jwt_tok = sanitize_token(d.get("jwtToken") or d.get("access_token") or "")
                    if jwt_tok:
                        self.activate_token(jwt_tok)
                        return {"ok": True, "directToken": True, "message": "Logged in directly! m.Stock Live Stream started."}
                    req_tok = d.get("refreshToken") or d.get("request_token") or ""
                    return {
                        "ok": True,
                        "directToken": False,
                        "refreshToken": req_tok,
                        "message": data.get("message", "OTP/TOTP triggered. Enter 6-digit OTP/TOTP below.")
                    }
                msg = data.get("message") or data.get("error") or data.get("raw") or f"HTTP {r.status_code}"
                last_err_msg = f"TypeB ({r.status_code}): {msg}"
            except Exception as e:
                last_err_msg = str(e)

        try:
            typea_url = f"{MSTOCK_BASE}/openapi/typea/connect/login"
            typea_headers = {
                "X-Mirae-Version": "1",
                "X-PrivateKey": api_key,
                "Content-Type": "application/x-www-form-urlencoded"
            }
            r_a = requests.post(typea_url, data={"username": cc, "password": pw}, headers=typea_headers, timeout=12)
            data_a = self._safe_json(r_a)
            logger.info(f"m.Stock TypeA login status={r_a.status_code} body={data_a}")
            if r_a.status_code == 200 and (
                str(data_a.get("status", "")).lower() in ("true", "success") or data_a.get("data")
            ):
                self.last_login_api_flavor = "typea"
                d_a = data_a.get("data") or {}
                jwt_tok = sanitize_token(d_a.get("access_token") or d_a.get("jwtToken") or "")
                if jwt_tok:
                    self.activate_token(jwt_tok)
                    return {"ok": True, "directToken": True, "message": "Logged in directly! m.Stock Live Stream started."}
                req_tok = d_a.get("request_token") or d_a.get("refreshToken") or ""
                return {
                    "ok": True,
                    "directToken": False,
                    "refreshToken": req_tok,
                    "message": data_a.get("message", "OTP/TOTP sent! Enter 6-digit OTP or Authenticator TOTP below.")
                }
            msg_a = data_a.get("message") or data_a.get("error") or data_a.get("raw") or f"HTTP {r_a.status_code}"
            last_err_msg = f"{last_err_msg} | TypeA ({r_a.status_code}): {msg_a}"
        except Exception as e:
            last_err_msg = f"{last_err_msg} | {e}"

        logger.warning(f"m.Stock login failed: {last_err_msg}")
        return {"ok": False, "error": last_err_msg or "m.Stock login failed (400). Use Option A JWT Token if TOTP-only."}

    def verify_otp_step2(self, otp: str, refresh_token: str = "") -> Dict[str, Any]:
        api_key = get_api_key()
        if not api_key:
            return {"ok": False, "error": "MSTOCK_API_KEY missing in Render Environment Variables."}

        code = (otp or "").strip()
        rtok = (refresh_token or "").strip()
        if not code:
            return {"ok": False, "error": "Please enter the 6-digit OTP or Authenticator TOTP."}

        last_err_msg = ""

        try:
            url_b = f"{MSTOCK_BASE}/openapi/typeb/session/token"
            headers_b = {
                "X-Mirae-Version": "1",
                "X-PrivateKey": api_key,
                "Content-Type": "application/json"
            }
            payloads_b = [
                {"refreshToken": rtok, "otp": code},
                {"refreshToken": rtok, "totp": code},
                {"clientcode": self.last_login_client_code or MSTOCK_CLIENT_CODE, "otp": code, "refreshToken": rtok},
            ]
            for pl in payloads_b:
                r = requests.post(url_b, json=pl, headers=headers_b, timeout=12)
                data = self._safe_json(r)
                logger.info(f"m.Stock TypeB token status={r.status_code} body={data}")
                d = data.get("data") or {}
                jwt_tok = sanitize_token(
                    d.get("jwtToken") or d.get("access_token") or data.get("jwtToken") or data.get("access_token") or ""
                )
                if jwt_tok:
                    self.activate_token(jwt_tok)
                    return {"ok": True, "message": "m.Stock Verified! Daily Live Token Activated."}
                msg = data.get("message") or data.get("error") or data.get("raw") or f"HTTP {r.status_code}"
                last_err_msg = f"TypeB Token ({r.status_code}): {msg}"
        except Exception as e:
            last_err_msg = str(e)

        headers_a = {
            "X-Mirae-Version": "1",
            "X-PrivateKey": api_key,
            "Content-Type": "application/x-www-form-urlencoded"
        }
        typea_attempts = [
            (f"{MSTOCK_BASE}/openapi/typea/session/token", {"api_key": api_key, "request_token": rtok or code, "checksum": "L"}),
            (f"{MSTOCK_BASE}/openapi/typea/session/verifytotp", {"api_key": api_key, "totp": code}),
        ]
        for url_a, form_a in typea_attempts:
            try:
                r_a = requests.post(url_a, data=form_a, headers=headers_a, timeout=12)
                data_a = self._safe_json(r_a)
                logger.info(f"m.Stock TypeA token ({url_a.split('/')[-1]}) status={r_a.status_code} body={data_a}")
                d_a = data_a.get("data") or {}
                jwt_tok = sanitize_token(
                    d_a.get("access_token") or d_a.get("jwtToken") or data_a.get("access_token") or data_a.get("jwtToken") or ""
                )
                if jwt_tok:
                    self.activate_token(jwt_tok)
                    return {"ok": True, "message": "m.Stock OTP/TOTP Verified! Daily Live Token Activated."}
                msg_a = data_a.get("message") or data_a.get("error") or data_a.get("raw") or f"HTTP {r_a.status_code}"
                last_err_msg = f"{last_err_msg} | TypeA ({r_a.status_code}): {msg_a}"
            except Exception as e:
                last_err_msg = f"{last_err_msg} | {e}"

        return {"ok": False, "error": last_err_msg or "Invalid OTP/TOTP or expired session."}

    def activate_token(self, token_str: str):
        clean_tok = sanitize_token(token_str)
        save_settings({
            "mstockAccessToken": clean_tok,
            "mstockTokenDate": now_ist().strftime("%Y-%m-%d %I:%M %p")
        })
        self.mode_label = "CONNECTING m.STOCK..."
        self.last_error = ""
        threading.Thread(target=self.bootstrap, daemon=True).start()

    def bootstrap(self):
        with self._bootstrap_lock:
            ok, token = self.has_token()
            if not ok:
                self.connected = False
                self.mode_label = "STANDBY (SET MSTOCK TOKEN)"
                self._set_diag("Missing MSTOCK_API_KEY or token.")
                if DEMO_FALLBACK_ENABLED:
                    self._seed_demo_fallback()
                logger.warning(self.last_error)
                return False

            try:
                logger.info("Bootstrapping m.Stock Type B Real-Time Engine...")
                self._resolve_all_tokens(token)
                self._seed_historical_candles(token)
                self.connected = True
                self.mode_label = "mSTOCK LIVE STREAM"
                self._start_websocket(token)
                self._start_rest_quote_poller()
                logger.info(f"m.Stock Live Engine Active! bars_5m_nifty={len(self.bars_5m.get('NIFTY', []))}, lastError={self.last_error}")
                return True
            except Exception as e:
                self.connected = False
                self._set_diag(f"Bootstrap fail: {e}")
                self.mode_label = "TOKEN EXPIRED / RETRY"
                if DEMO_FALLBACK_ENABLED:
                    self._seed_demo_fallback()
                logger.error(f"m.Stock bootstrap error: {e}")
                return False

    def _load_scrip_master(self, token: str) -> List[Dict[str, Any]]:
        need_download = True
        if os.path.exists(SCRIP_CACHE_FILE):
            age = time.time() - os.path.getmtime(SCRIP_CACHE_FILE)
            if age < 14 * 3600 and os.path.getsize(SCRIP_CACHE_FILE) > 100:
                need_download = False
        if need_download:
            logger.info("Downloading m.Stock OpenAPIScripMaster...")
            url = f"{MSTOCK_BASE}/openapi/typeb/instruments/OpenAPIScripMaster"
            r = requests.get(url, headers=self._headers(token), timeout=25)
            if r.status_code != 200:
                self._set_diag(f"ScripMaster HTTP {r.status_code}: {(r.text or '')[:160]}")
            r.raise_for_status()
            with open(SCRIP_CACHE_FILE, "wb") as f:
                f.write(r.content)
        with open(SCRIP_CACHE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
            return data if isinstance(data, list) else []

    def _resolve_all_tokens(self, token: str):
        scrips = self._load_scrip_master(token)
        settings = load_settings()
        wanted_eq = [s.strip().upper().replace(".NS", "") for s in settings["intradayTickers"].split(",") if s.strip()]
        if "NIFTYBEES" not in wanted_eq:
            wanted_eq.append("NIFTYBEES")

        with self.lock:
            self.tokens = {
                "NIFTY": {"token": "99926000", "exch": "NSE", "exchType": 1, "symbol": "Nifty 50", "name": "Nifty 50 Spot"},
                "BANKNIFTY": {"token": "99926009", "exch": "NSE", "exchType": 1, "symbol": "Nifty Bank", "name": "Bank Nifty"},
                "INDIAVIX": {"token": "99919000", "exch": "NSE", "exchType": 1, "symbol": "India VIX", "name": "India VIX"}
            }

        nifty_futs = []
        nifty_opts = []
        today_dt = now_ist().date()

        for row in scrips:
            if not isinstance(row, dict):
                continue
            exch = str(row.get("exch_seg") or row.get("exchange") or "").upper()
            sym = str(row.get("symbol") or row.get("tradingsymbol") or "")
            name = str(row.get("name") or "")
            inst = str(row.get("instrumenttype") or row.get("instrument_type") or "").upper()
            tok = str(row.get("token") or row.get("instrument_token") or "")
            if not tok:
                continue

            if exch == "NSE" and (sym.endswith("-EQ") or inst in ("EQ", "")):
                base = sym.replace("-EQ", "").upper()
                if base in wanted_eq:
                    with self.lock:
                        self.tokens[base] = {"token": tok, "exch": "NSE", "exchType": 1, "symbol": sym, "name": STOCK_NAMES.get(base, base)}

            elif exch == "NFO" and name.upper() == "NIFTY":
                exp_str = str(row.get("expiry", ""))
                exp_dt = None
                for fmt in ("%d%b%Y", "%Y-%m-%d", "%d-%b-%Y"):
                    try:
                        exp_dt = datetime.strptime(exp_str, fmt).date()
                        break
                    except Exception:
                        pass
                if not exp_dt or exp_dt < today_dt:
                    continue
                if "FUT" in inst:
                    nifty_futs.append((exp_dt, row, tok, sym))
                elif "OPT" in inst or sym.endswith("CE") or sym.endswith("PE"):
                    strike_raw = float(row.get("strike", 0) or 0)
                    strike = round(strike_raw / 100.0) if strike_raw > 100000 else round(strike_raw)
                    opt_type = "CE" if sym.endswith("CE") else ("PE" if sym.endswith("PE") else "")
                    if opt_type and strike > 0:
                        nifty_opts.append((exp_dt, strike, opt_type, tok, sym))

        if nifty_futs:
            nifty_futs.sort(key=lambda x: x[0])
            _, _, f_tok, f_sym = nifty_futs[0]
            with self.lock:
                self.tokens["NIFTY_FUT"] = {"token": f_tok, "exch": "NFO", "exchType": 2, "symbol": f_sym, "name": "Nifty Futures"}

        q_map = self._fetch_rest_quotes(token, {"NSE": ["99926000"]})
        with self.lock:
            if "99926000" in q_map and q_map["99926000"].get("ltp", 0) > 0:
                spot_ltp = q_map["99926000"]["ltp"]
            elif self.bars_5m.get("NIFTY"):
                spot_ltp = self.bars_5m["NIFTY"][-1]["c"]
            else:
                spot_ltp = 0.0

        atm = int(round(spot_ltp / 50.0) * 50) if spot_ltp > 0 else 0
        if atm > 0 and nifty_opts:
            nifty_opts.sort(key=lambda x: x[0])
            nearest_exp = nifty_opts[0][0]
            exp_label = nearest_exp.strftime("%d %b")
            target_strikes = {
                "CE_ITM": (atm - 50, "CE"),
                "CE_ATM": (atm, "CE"),
                "PE_ITM": (atm + 50, "PE"),
                "PE_ATM": (atm, "PE")
            }
            with self.lock:
                self.option_chain_meta = {"atm": atm, "expiry": exp_label}
                for exp_dt, st_val, otype, o_tok, o_sym in nifty_opts:
                    if exp_dt != nearest_exp:
                        continue
                    for okey, (tst, totype) in target_strikes.items():
                        if st_val == tst and otype == totype:
                            self.tokens[okey] = {
                                "token": o_tok, "exch": "NFO", "exchType": 2,
                                "symbol": o_sym, "strike": st_val, "optType": otype, "expiry": exp_label
                            }

        with self.lock:
            self.token_to_key = {v["token"]: k for k, v in self.tokens.items()}
            tok_count = len(self.tokens)
        logger.info(f"Resolved {tok_count} m.Stock live instruments (ATM {atm}).")

    def _fetch_rest_quotes(self, token: str, exch_tokens: Dict[str, List[str]]) -> Dict[str, Dict[str, Any]]:
        out = {}
        try:
            url = f"{MSTOCK_BASE}/openapi/typeb/instruments/quote"
            payload = {"mode": "OHLC", "exchangeTokens": exch_tokens}
            r = requests.post(url, json=payload, headers=self._headers(token), timeout=6)
            if r.status_code != 200:
                r = requests.request("GET", url, json=payload, headers=self._headers(token), timeout=6)
            if r.status_code != 200:
                self._set_diag(f"Quote HTTP {r.status_code}: {(r.text or '')[:160]}")
                return out
            j = r.json()
            fetched = (j.get("data") or {}).get("fetched") or []
            if isinstance(j.get("data"), list):
                fetched = j.get("data")
            if not fetched:
                self._set_diag(f"Quote empty fetched: {str(j)[:180]}")
            for item in fetched:
                if not isinstance(item, dict):
                    continue
                tok = str(item.get("symbolToken") or item.get("token") or "")
                ltp = float(
                    item.get("ltp")
                    or item.get("lastTradedPrice")
                    or item.get("last_price")
                    or item.get("close")
                    or item.get("closedPrice")
                    or 0
                )
                opn = float(item.get("open") or item.get("openPrice") or ltp or 0)
                high = float(item.get("high") or item.get("highPrice") or ltp or 0)
                low = float(item.get("low") or item.get("lowPrice") or ltp or 0)
                close = float(item.get("close") or item.get("closedPrice") or 0)
                vol = float(item.get("tradeVolume") or item.get("volume") or 0)
                oi = float(item.get("opnInterest") or item.get("openInterest") or 0)
                if tok and ltp > 0:
                    out[tok] = {
                        "ltp": round2(ltp),
                        "open": round2(opn),
                        "high": round2(high),
                        "low": round2(low),
                        "close": round2(close),
                        "vol": vol,
                        "oi": oi
                    }
        except Exception as e:
            self._set_diag(f"Quote err: {e}")
        return out

    def _extract_candle_rows(self, j: Any) -> List[Any]:
        if isinstance(j, list):
            return j
        if isinstance(j, dict):
            d = j.get("data")
            if isinstance(d, list):
                return d
            if isinstance(d, dict):
                for k in ("candles", "rows", "history", "data"):
                    if isinstance(d.get(k), list):
                        return d[k]
        return []

    def _seed_historical_candles(self, token: str):
        end_dt = now_ist()
        start_5m = end_dt - timedelta(days=4)
        start_1m = end_dt - timedelta(days=1)
        url = f"{MSTOCK_BASE}/openapi/typeb/instruments/historical"

        with self.lock:
            token_items = list(self.tokens.items())

        for key, info in token_items:
            if key.startswith("CE_") or key.startswith("PE_") or key == "INDIAVIX":
                continue
            try:
                payload = {
                    "exchange": info["exch"],
                    "symboltoken": info["token"],
                    "interval": "FIVE_MINUTE",
                    "fromdate": start_5m.strftime("%Y-%m-%d 09:15"),
                    "todate": end_dt.strftime("%Y-%m-%d %H:%M")
                }
                r = requests.post(url, json=payload, headers=self._headers(token), timeout=8)
                if r.status_code != 200:
                    r = requests.request("GET", url, json=payload, headers=self._headers(token), timeout=8)
                if r.status_code == 200:
                    j = r.json()
                    rows = self._extract_candle_rows(j)
                    bars = self._parse_candles(rows)
                    if bars:
                        with self.lock:
                            self.bars_5m[key] = bars
                            self._derive_prev_close(key, bars)
                    elif key == "NIFTY":
                        self._set_diag(f"NIFTY 5m empty/unparsed: {str(j)[:180]}")
                    elif rows:
                        logger.warning(f"m.Stock 5m sample unrecognized {key}: {str(rows[0])[:120]}")
                elif key == "NIFTY":
                    self._set_diag(f"NIFTY 5m HTTP {r.status_code}: {(r.text or '')[:160]}")
                time.sleep(0.25)
            except Exception as e:
                if key == "NIFTY":
                    self._set_diag(f"NIFTY 5m err: {e}")
                logger.warning(f"m.Stock 5m seed skip {key}: {e}")

        try:
            payload1 = {
                "exchange": "NSE",
                "symboltoken": "99926000",
                "interval": "ONE_MINUTE",
                "fromdate": start_1m.strftime("%Y-%m-%d 09:15"),
                "todate": end_dt.strftime("%Y-%m-%d %H:%M")
            }
            r1 = requests.post(url, json=payload1, headers=self._headers(token), timeout=8)
            if r1.status_code != 200:
                r1 = requests.request("GET", url, json=payload1, headers=self._headers(token), timeout=8)
            if r1.status_code == 200:
                rows1 = self._extract_candle_rows(r1.json())
                bars1 = self._parse_candles(rows1)
                if bars1:
                    with self.lock:
                        self.bars_1m["NIFTY"] = bars1
        except Exception as e:
            self._set_diag(f"1m err: {e}")
            logger.warning(f"m.Stock 1m seed skip: {e}")

        with self.lock:
            atm_val = self.option_chain_meta.get("atm", 0)
            has_nifty_5m = bool(self.bars_5m.get("NIFTY"))
        if atm_val == 0 and has_nifty_5m:
            try:
                self._resolve_all_tokens(token)
            except Exception:
                pass

        with self.lock:
            need_quote_bars = not self.bars_5m.get("NIFTY")
            token_items_q = list(self.tokens.items())

        if need_quote_bars and token_items_q:
            nse_toks = [v["token"] for _, v in token_items_q if v.get("exchType") == 1]
            nfo_toks = [v["token"] for _, v in token_items_q if v.get("exchType") == 2]
            req_map = {}
            if nse_toks:
                req_map["NSE"] = nse_toks
            if nfo_toks:
                req_map["NFO"] = nfo_toks
            q_map = self._fetch_rest_quotes(token, req_map)
            if q_map:
                dt_now = now_ist()
                day_now = dt_now.strftime("%Y-%m-%d")
                prev_day_str = (dt_now - timedelta(days=1)).strftime("%Y-%m-%d")
                hhmm_now = dt_now.strftime("%H:%M")
                ts_now = int(dt_now.timestamp() * 1000)
                with self.lock:
                    for key, info in token_items_q:
                        qv = q_map.get(info.get("token", ""))
                        if not qv or qv.get("ltp", 0) <= 0:
                            continue
                        ltp_v = qv["ltp"]
                        opn_v = qv.get("open") or ltp_v
                        hi_v = max(qv.get("high") or ltp_v, opn_v, ltp_v)
                        lo_v = min(qv.get("low") or ltp_v, opn_v, ltp_v)
                        cls_v = qv.get("close") or 0.0
                        if cls_v > 0:
                            self.prev_close[key] = cls_v
                        self.live_ticks[key] = {
                            "ltp": ltp_v,
                            "vol": qv.get("vol", 0),
                            "oi": qv.get("oi", 0),
                            "ts": time.time(),
                        }
                        if not self.bars_5m.get(key):
                            base_p = cls_v if cls_v > 0 else opn_v
                            bars_seed = [
                                {
                                    "t": ts_now - 300000,
                                    "day": prev_day_str,
                                    "hhmm": "15:25",
                                    "o": base_p,
                                    "h": max(base_p, opn_v),
                                    "l": min(base_p, opn_v),
                                    "c": base_p,
                                    "v": 1000,
                                },
                                {
                                    "t": ts_now,
                                    "day": day_now,
                                    "hhmm": hhmm_now,
                                    "o": opn_v,
                                    "h": hi_v,
                                    "l": lo_v,
                                    "c": ltp_v,
                                    "v": qv.get("vol", 1000) or 1000,
                                },
                            ]
                            self.bars_5m[key] = bars_seed

    def _parse_candles(self, rows: Any) -> List[Dict[str, Any]]:
        out = []
        if not isinstance(rows, list):
            return out
        for r in rows:
            try:
                if isinstance(r, dict):
                    raw_t = r.get("timestamp") or r.get("time") or r.get("date") or r.get("datetime")
                    dt = parse_dt_ist(raw_t)
                    o = float(r.get("open", 0) or 0)
                    h = float(r.get("high", 0) or 0)
                    l = float(r.get("low", 0) or 0)
                    c = float(r.get("close", 0) or 0)
                    v = float(r.get("volume", 0) or 0)
                elif isinstance(r, (list, tuple)) and len(r) >= 5:
                    dt = parse_dt_ist(r[0])
                    o = float(r[1] or 0)
                    h = float(r[2] or 0)
                    l = float(r[3] or 0)
                    c = float(r[4] or 0)
                    v = float(r[5] or 0) if len(r) > 5 else 0.0
                else:
                    continue

                if not dt or c <= 0:
                    continue

                o = o or c
                h = max(h, o, c)
                l = min(l, o, c) if l > 0 else min(o, c)
                out.append({
                    "t": int(dt.timestamp() * 1000),
                    "day": dt.strftime("%Y-%m-%d"),
                    "hhmm": dt.strftime("%H:%M"),
                    "o": o, "h": h, "l": l, "c": c,
                    "v": v
                })
            except Exception:
                continue
        return out

    def _derive_prev_close(self, key: str, bars: List[Dict[str, Any]]):
        if not bars:
            return
        last_day = bars[-1]["day"]
        prev_bars = [b for b in bars if b["day"] != last_day]
        if prev_bars:
            pday = prev_bars[-1]["day"]
            exact = [b for b in prev_bars if b["day"] == pday]
            self.prev_close[key] = exact[-1]["c"]
        else:
            self.prev_close[key] = bars[0]["o"]

    def _start_websocket(self, token: str):
        if self.ws_running or not WS_LIB_OK:
            if not WS_LIB_OK:
                self._set_diag("websocket-client not installed (WS_LIB_OK=False)")
            return
        api_key = get_api_key()

        def run_ws():
            self.ws_running = True
            try:
                while True:
                    ok, cur_tok = self.has_token()
                    if not ok or cur_tok != token:
                        break
                    try:
                        ws_url = f"{MSTOCK_WS_BASE}?API_KEY={api_key}&ACCESS_TOKEN={cur_tok}"
                        with self.lock:
                            nse_tokens = [v["token"] for v in self.tokens.values() if v["exchType"] == 1]
                            nfo_tokens = [v["token"] for v in self.tokens.values() if v["exchType"] == 2]
                        tlist = []
                        if nse_tokens:
                            tlist.append({"exchangeType": 1, "tokens": nse_tokens})
                        if nfo_tokens:
                            tlist.append({"exchangeType": 2, "tokens": nfo_tokens})

                        def on_open(ws):
                            logger.info("m.Stock WebSocket Connected! Sending LOGIN & Subscribe...")
                            ws.send(f"LOGIN:{cur_tok}")
                            sub_msg = {
                                "correlationID": "np_v101",
                                "action": 1,
                                "params": {"mode": 3, "tokenList": tlist}
                            }
                            ws.send(json.dumps(sub_msg))

                        def on_message(ws, message):
                            if isinstance(message, bytes):
                                self._parse_mstock_binary(message)

                        def on_error(ws, err):
                            self._set_diag(f"WS err: {err}")
                            logger.warning(f"m.Stock WS error: {err}")

                        def on_close(ws, code, msg):
                            self._set_diag(f"WS closed ({code}): {msg}")
                            logger.warning("m.Stock WS closed; retrying in 5s...")

                        self.ws_app = websocket_client.WebSocketApp(
                            ws_url, on_open=on_open, on_message=on_message, on_error=on_error, on_close=on_close
                        )
                        self.ws_app.run_forever(ping_interval=25, ping_timeout=10)
                    except Exception as e:
                        self._set_diag(f"WS thread err: {e}")
                        logger.warning(f"m.Stock WS thread cycle err: {e}")
                    time.sleep(5)
            finally:
                self.ws_running = False

        threading.Thread(target=run_ws, daemon=True).start()

    def _parse_mstock_binary(self, buf: bytes):
        try:
            if len(buf) < 51:
                return
            tok_raw = buf[2:27].split(b"\x00")[0].decode("ascii", errors="ignore").strip()
            with self.lock:
                key = self.token_to_key.get(tok_raw)
            if not key:
                return
            ltp_paise = struct.unpack("<q", buf[43:51])[0]
            if ltp_paise <= 0:
                return
            ltp = round2(ltp_paise / 100.0)
            vol = struct.unpack("<q", buf[67:75])[0] if len(buf) >= 75 else 0
            close_p = round2(struct.unpack("<q", buf[115:123])[0] / 100.0) if len(buf) >= 123 else 0.0
            oi = struct.unpack("<d", buf[131:139])[0] if len(buf) >= 139 else 0.0

            ts_now = time.time()
            self.last_ws_tick_ts = ts_now
            with self.lock:
                if close_p > 0:
                    self.prev_close[key] = close_p
                self.live_ticks[key] = {"ltp": ltp, "vol": vol, "oi": oi, "ts": ts_now}
                self._update_live_candles(key, ltp)
        except Exception as e:
            self._set_diag(f"Bin parse err: {e}")

    def _start_rest_quote_poller(self):
        if self.rest_poller_running:
            return

        def poll_loop():
            self.rest_poller_running = True
            while True:
                try:
                    ok, tok = self.has_token()
                    with self.lock:
                        tokens_snap = list(self.tokens.values())
                    if ok and tokens_snap and (time.time() - self.last_ws_tick_ts > 2.0):
                        nse_toks = [v["token"] for v in tokens_snap if v["exchType"] == 1]
                        nfo_toks = [v["token"] for v in tokens_snap if v["exchType"] == 2]
                        req_map = {}
                        if nse_toks:
                            req_map["NSE"] = nse_toks
                        if nfo_toks:
                            req_map["NFO"] = nfo_toks
                        q_map = self._fetch_rest_quotes(tok, req_map)
                        if q_map:
                            now_ts = time.time()
                            with self.lock:
                                for t_str, qv in q_map.items():
                                    k = self.token_to_key.get(t_str)
                                    if not k:
                                        continue
                                    if qv.get("close", 0) > 0:
                                        self.prev_close[k] = qv["close"]
                                    self.live_ticks[k] = {"ltp": qv["ltp"], "vol": qv["vol"], "oi": qv["oi"], "ts": now_ts}
                                    self._update_live_candles(k, qv["ltp"])
                except Exception as e:
                    self._set_diag(f"Poller err: {e}")
                time.sleep(1.2)

        threading.Thread(target=poll_loop, daemon=True).start()

    def _update_live_candles(self, key: str, ltp: float):
        dt = now_ist()
        day_str = dt.strftime("%Y-%m-%d")

        m5 = (dt.minute // 5) * 5
        slot5 = dt.replace(minute=m5, second=0, microsecond=0)
        hhmm5 = slot5.strftime("%H:%M")
        b5 = self.bars_5m.setdefault(key, [])
        if b5 and b5[-1]["day"] == day_str and b5[-1]["hhmm"] == hhmm5:
            b5[-1]["c"] = ltp
            if ltp > b5[-1]["h"]:
                b5[-1]["h"] = ltp
            if ltp < b5[-1]["l"]:
                b5[-1]["l"] = ltp
        else:
            b5.append({"t": int(slot5.timestamp() * 1000), "day": day_str, "hhmm": hhmm5, "o": ltp, "h": ltp, "l": ltp, "c": ltp, "v": 100})
            if len(b5) > 250:
                del b5[0]

        if key == "NIFTY":
            slot1 = dt.replace(second=0, microsecond=0)
            hhmm1 = slot1.strftime("%H:%M")
            b1 = self.bars_1m.setdefault("NIFTY", [])
            if b1 and b1[-1]["day"] == day_str and b1[-1]["hhmm"] == hhmm1:
                b1[-1]["c"] = ltp
                if ltp > b1[-1]["h"]:
                    b1[-1]["h"] = ltp
                if ltp < b1[-1]["l"]:
                    b1[-1]["l"] = ltp
            else:
                b1.append({"t": int(slot1.timestamp() * 1000), "day": day_str, "hhmm": hhmm1, "o": ltp, "h": ltp, "l": ltp, "c": ltp, "v": 100})
                if len(b1) > 200:
                    del b1[0]

    def _seed_demo_fallback(self):
        if not DEMO_FALLBACK_ENABLED:
            return
        dt = now_ist()
        day_str = dt.strftime("%Y-%m-%d")
        prev_day = (dt - timedelta(days=1)).strftime("%Y-%m-%d")
        base_n = 25950.0
        b5, b1 = [], []
        for i in range(60):
            ts5 = dt - timedelta(minutes=(60 - i) * 5)
            d_k = prev_day if i < 25 else day_str
            p = base_n + ((i - 30) * 1.1)
            b5.append({
                "t": int(ts5.timestamp() * 1000), "day": d_k, "hhmm": ts5.strftime("%H:%M"),
                "o": round2(p - 6), "h": round2(p + 11), "l": round2(p - 10), "c": round2(p),
                "v": 145000 + (i % 5) * 35000
            })
        for j in range(40):
            ts1 = dt - timedelta(minutes=(40 - j))
            p = b5[-1]["c"] + ((j - 20) * 0.35)
            b1.append({
                "t": int(ts1.timestamp() * 1000), "day": day_str, "hhmm": ts1.strftime("%H:%M"),
                "o": round2(p - 2), "h": round2(p + 4), "l": round2(p - 4), "c": round2(p), "v": 32000
            })
        with self.lock:
            self.prev_close["NIFTY"] = 25890.0
            self.prev_close["BANKNIFTY"] = 53400.0
            self.prev_close["NIFTYBEES"] = 295.0
            self.bars_5m["NIFTY"] = b5
            self.bars_5m["NIFTY_FUT"] = [dict(x, c=x["c"] + 45, h=x["h"] + 45, l=x["l"] + 45) for x in b5]
            self.bars_5m["NIFTYBEES"] = [dict(x, c=round2(x["c"] / 88.0), h=round2(x["h"] / 88.0), l=round2(x["l"] / 88.0)) for x in b5]
            self.bars_5m["BANKNIFTY"] = [dict(x, c=round2(x["c"] * 2.06), h=round2(x["h"] * 2.06), l=round2(x["l"] * 2.06)) for x in b5]
            self.bars_1m["NIFTY"] = b1

    def build_snapshot(self) -> Dict[str, Any]:
        settings = load_settings()
        tok_ok, _ = self.has_token()
        cur_dt = now_ist()
        mkt_open = is_market_open_ist(cur_dt)

        with self.lock:
            n_bars_5m = [dict(b) for b in self.bars_5m.get("NIFTY", [])]
            n_bars_1m = [dict(b) for b in self.bars_1m.get("NIFTY", [])]
            fut_bars = [dict(b) for b in self.bars_5m.get("NIFTY_FUT", [])]
            bees_bars = [dict(b) for b in self.bars_5m.get("NIFTYBEES", [])]
            bank_bars = [dict(b) for b in self.bars_5m.get("BANKNIFTY", [])]
            ticks_copy = {k: dict(v) for k, v in self.live_ticks.items()}
            prev_close_copy = dict(self.prev_close)
            bars_5m_copy = {k: [dict(b) for b in v] for k, v in self.bars_5m.items()}
            tok_count = len(self.tokens)

        if not n_bars_5m:
            if DEMO_FALLBACK_ENABLED:
                self._seed_demo_fallback()
                return self.build_snapshot()
            return {
                "ok": True,
                "version": "10.1",
                "brokerSource": "m.Stock Trading API (Type B)",
                "engineMode": "STANDBY (SET MSTOCK TOKEN)" if not tok_ok else self.mode_label,
                "brokerConnected": False,
                "tokenActive": tok_ok,
                "demoEnabled": False,
                "marketOpen": mkt_open,
                "lastError": self.last_error or f"No NIFTY 5m bars. tokens={tok_count}, ticks={len(ticks_copy)}, ws={self.ws_running}",
                "serverTime": ist_str(),
                "settings": public_settings(settings),
                "nifty": {"price": 0.0, "chg": 0.0, "pct": 0.0, "dir1m": "FLAT", "dir5m": "FLAT", "dir15m": "FLAT"},
                "sr": {},
                "bees": {"price": 0.0, "vwap": 0.0, "above": False, "volRatio": 0.0, "volSurge": False},
                "futures": {"vwap": 0.0, "above": False, "volRatio": 0.0},
                "bankNifty": {"price": 0.0, "pct": 0.0, "dir": "FLAT"},
                "vix": {"price": 0.0},
                "fiiDii": {
                    "fiiCashCr": settings["fiiCashCr"], "diiCashCr": settings["diiCashCr"],
                    "fiiIndexFutCr": settings["fiiIndexFutCr"], "dateLabel": settings["fiiDateLabel"],
                    "bias": "NEUTRAL"
                },
                "macro": macro_cache.get(),
                "signal": {
                    "side": "WAIT",
                    "action": "STANDBY — ACTIVATE m.STOCK TOKEN IN ADMIN",
                    "biasColor": "AMBER",
                    "callProb": 0, "putProb": 0, "activeProb": 0,
                    "isBullDom": True, "zoneStatus": "WAITING FOR LIVE FEED"
                },
                "heavyweights": {"bullCount": 0, "bearCount": 0, "list": []},
                "stocks": []
            }

        spot = n_bars_5m[-1]["c"]
        prev_c = prev_close_copy.get("NIFTY", n_bars_5m[0]["o"])
        chg = round2(spot - prev_c)
        pct = round2((chg / prev_c) * 100.0) if prev_c else 0.0

        c5 = [b["c"] for b in n_bars_5m]
        ema9_5m = round2(ema_series(c5, 9)[-1])
        ema21_5m = round2(ema_series(c5, 21)[-1])
        rsi_5m = calc_rsi(c5, 14)
        atr_5m = max(10.0, calc_atr(n_bars_5m, 14))
        st_5m = calc_supertrend(n_bars_5m, 10, 3.0)
        last5 = n_bars_5m[-1]
        dcr_5m = round(((last5["c"] - last5["l"]) / max(0.01, last5["h"] - last5["l"])) * 100)

        bars_15m = resample_bars(n_bars_5m, 3)
        c15 = [b["c"] for b in bars_15m]
        ema21_15m = round2(ema_series(c15, 21)[-1])
        rsi_15m = calc_rsi(c15, 14)
        st_15m = calc_supertrend(bars_15m, 10, 3.0)

        if n_bars_1m:
            c1 = [b["c"] for b in n_bars_1m]
            ema5_1m = round2(ema_series(c1, 5)[-1])
            ema13_1m = round2(ema_series(c1, 13)[-1])
            last1 = n_bars_1m[-1]
            dcr_1m = round(((last1["c"] - last1["l"]) / max(0.01, last1["h"] - last1["l"])) * 100)
            dir_1m = "BULL" if (spot > ema5_1m and ema5_1m >= ema13_1m and dcr_1m >= 55) else (
                "BEAR" if (spot < ema5_1m and ema5_1m <= ema13_1m and dcr_1m <= 45) else "FLAT"
            )
        else:
            ema5_1m, dir_1m = ema9_5m, "FLAT"

        dir_5m = "BULL" if (spot > ema9_5m and ema9_5m >= ema21_5m) else ("BEAR" if (spot < ema9_5m and ema9_5m <= ema21_5m) else "FLAT")
        dir_15m = "BULL" if (spot > ema21_15m and st_15m == "BULL") else ("BEAR" if (spot < ema21_15m and st_15m == "BEAR") else "FLAT")

        sr = detect_sr_zones(n_bars_5m, bars_15m, prev_c)
        zone_pts = float(settings.get("srZonePts", 22))
        at_support = sr["distToSup"] <= zone_pts
        at_resistance = sr["distToRes"] <= zone_pts

        fut_vwap = calc_session_vwap(fut_bars if fut_bars else n_bars_5m)
        bees_vwap = calc_session_vwap(bees_bars)
        bees_price = bees_bars[-1]["c"] if bees_bars else 0.0

        bank_price = bank_bars[-1]["c"] if bank_bars else 0.0
        bank_pc = prev_close_copy.get("BANKNIFTY", bank_price)
        bank_pct = round2(((bank_price - bank_pc) / bank_pc) * 100.0) if bank_pc else 0.0
        bank_dir = "BULL" if bank_pct >= 0.15 else ("BEAR" if bank_pct <= -0.15 else "FLAT")

        hw_list, bull_wt, bear_wt, tot_wt, b_cnt, s_cnt = [], 0.0, 0.0, 0.0, 0, 0
        for hsym, hwt in HEAVYWEIGHT_WEIGHTS.items():
            hb = bars_5m_copy.get(hsym, [])
            if not hb:
                continue
            hp = hb[-1]["c"]
            hpc = prev_close_copy.get(hsym, hp)
            hpct = round2(((hp - hpc) / hpc) * 100.0) if hpc else 0.0
            hst = "BULL" if hpct >= 0.15 else ("BEAR" if hpct <= -0.15 else "FLAT")
            tot_wt += hwt
            if hst == "BULL":
                bull_wt += hwt
                b_cnt += 1
            elif hst == "BEAR":
                bear_wt += hwt
                s_cnt += 1
            hw_list.append({"sym": hsym, "name": STOCK_NAMES.get(hsym, hsym), "wt": hwt, "price": hp, "pct": hpct, "status": hst})
        hw_ratio = ((bull_wt - bear_wt) / tot_wt) if tot_wt > 0 else 0.0

        fii_net = float(settings.get("fiiCashCr", 0)) + float(settings.get("fiiIndexFutCr", 0))
        dii_net = float(settings.get("diiCashCr", 0))
        inst_net = fii_net + (dii_net * 0.5)

        macro = macro_cache.get()
        vix_p = ticks_copy.get("INDIAVIX", {}).get("ltp", 0.0)

        bull_pts, bear_pts = 0.0, 0.0
        if dir_5m == "BULL":
            bull_pts += 16
        elif dir_5m == "BEAR":
            bear_pts += 16
        if st_5m == "BULL":
            bull_pts += 8
        elif st_5m == "BEAR":
            bear_pts += 8

        if dir_15m == "BULL":
            bull_pts += 10
        elif dir_15m == "BEAR":
            bear_pts += 10
        if at_support and (dir_1m == "BULL" or dcr_5m >= 58):
            bull_pts += 14
        elif at_resistance and (dir_1m == "BEAR" or dcr_5m <= 42):
            bear_pts += 14
        else:
            if dir_1m == "BULL":
                bull_pts += 8
            elif dir_1m == "BEAR":
                bear_pts += 8

        if fut_vwap["above"] and bees_vwap["above"]:
            bull_pts += 12
            if bees_vwap["volSurge"] or fut_vwap["volSurge"]:
                bull_pts += 6
        elif (not fut_vwap["above"]) and (not bees_vwap["above"]):
            bear_pts += 12
            if bees_vwap["volSurge"] or fut_vwap["volSurge"]:
                bear_pts += 6
        else:
            bull_pts += 4
            bear_pts += 4

        if hw_ratio > 0.15:
            bull_pts += 8
        elif hw_ratio < -0.15:
            bear_pts += 8
        if bank_dir == "BULL":
            bull_pts += 6
        elif bank_dir == "BEAR":
            bear_pts += 6

        if inst_net >= 600:
            bull_pts += 10
        elif inst_net >= 150:
            bull_pts += 6
        elif inst_net <= -600:
            bear_pts += 10
        elif inst_net <= -150:
            bear_pts += 6
        else:
            bull_pts += 3
            bear_pts += 3

        if macro["crude"]["pct"] <= -0.8:
            bull_pts += 3
        elif macro["crude"]["pct"] >= 1.2:
            bear_pts += 3
        if macro["usdinr"]["pct"] <= -0.15:
            bull_pts += 3
        elif macro["usdinr"]["pct"] >= 0.25:
            bear_pts += 3
        if macro["sp500"]["pct"] >= 0.35:
            bull_pts += 4
        elif macro["sp500"]["pct"] <= -0.45:
            bear_pts += 4

        call_prob = int(clamp(round(bull_pts), 0, 100))
        put_prob = int(clamp(round(bear_pts), 0, 100))
        is_bull_dom = call_prob >= put_prob
        active_prob = call_prob if is_bull_dom else put_prob
        min_pct = int(settings.get("entryMinPct", 60))
        strong_pct = int(settings.get("strongMinPct", 72))

        if is_bull_dom:
            adv_trigger = round2(max(spot, sr["nearestSup"] + 8)) if at_support else round2(spot + 5)
            zone_status = f"SUPPORT BOUNCE ZONE ({sr['nearestSup']})" if at_support else f"5m BULLISH MOMENTUM (Above {ema9_5m})"
        else:
            adv_trigger = round2(min(spot, sr["nearestRes"] - 8)) if at_resistance else round2(spot - 5)
            zone_status = f"RESISTANCE REJECTION ZONE ({sr['nearestRes']})" if at_resistance else f"5m BEARISH MOMENTUM (Below {ema9_5m})"

        sl_pts = round2(clamp(atr_5m * float(settings.get("slAtrMult", 1.35)), float(settings.get("minSlPts", 16)), float(settings.get("maxSlPts", 45))))
        if is_bull_dom:
            spot_sl = round2(min(spot - sl_pts, sr["nearestSup"] - 6)) if at_support else round2(spot - sl_pts)
            spot_sl = round2(max(spot - float(settings.get("maxSlPts", 45)), spot_sl))
            actual_sl = round2(spot - spot_sl)
            spot_t1 = round2(spot + actual_sl * float(settings.get("rrTarget1", 1.5)))
            spot_t2 = round2(spot + actual_sl * float(settings.get("rrTarget2", 2.5)))
        else:
            spot_sl = round2(max(spot + sl_pts, sr["nearestRes"] + 6)) if at_resistance else round2(spot + sl_pts)
            spot_sl = round2(min(spot + float(settings.get("maxSlPts", 45)), spot_sl))
            actual_sl = round2(spot_sl - spot)
            spot_t1 = round2(spot - actual_sl * float(settings.get("rrTarget1", 1.5)))
            spot_t2 = round2(spot - actual_sl * float(settings.get("rrTarget2", 2.5)))

        atm = int(round(spot / 50.0) * 50)
        if is_bull_dom:
            opt_key = "CE_ITM" if "CE_ITM" in ticks_copy else "CE_ATM"
            strike_name = f"{atm - 50} CE (1-ITM)"
            opt_ltp = ticks_copy.get(opt_key, {}).get("ltp", 0.0)
            opt_oi = ticks_copy.get(opt_key, {}).get("oi", 0)
        else:
            opt_key = "PE_ITM" if "PE_ITM" in ticks_copy else "PE_ATM"
            strike_name = f"{atm + 50} PE (1-ITM)"
            opt_ltp = ticks_copy.get(opt_key, {}).get("ltp", 0.0)
            opt_oi = ticks_copy.get(opt_key, {}).get("oi", 0)

        opt_sl_pts = max(8.0, round2(actual_sl * 0.56))
        opt_sl = round2(max(5.0, opt_ltp - opt_sl_pts)) if opt_ltp > 0 else 0.0
        opt_t1 = round2(opt_ltp + opt_sl_pts * float(settings.get("rrTarget1", 1.5))) if opt_ltp > 0 else 0.0
        opt_t2 = round2(opt_ltp + opt_sl_pts * float(settings.get("rrTarget2", 2.5))) if opt_ltp > 0 else 0.0

        sig_side = "WAIT"
        action_txt = f"WAIT — EDGE {active_prob}% (NEED {min_pct}%+)"
        bias_color = "AMBER"
        if not self.connected or not tok_ok:
            action_txt = "STANDBY — ACTIVATE m.STOCK TOKEN"
        elif settings.get("marketOverride") == "WAIT_LOCK":
            action_txt = "WAIT — ADMIN LOCKED"
        elif active_prob >= min_pct:
            if is_bull_dom and settings.get("marketOverride") != "BEARISH_ONLY":
                sig_side = "CALL"
                bias_color = "GREEN"
                action_txt = "STRONG CALL (CE) — NEXT 5M BULL" if active_prob >= strong_pct else "BUY CALL (CE) — 5M SETUP"
            elif (not is_bull_dom) and settings.get("marketOverride") != "BULLISH_ONLY":
                sig_side = "PUT"
                bias_color = "RED"
                action_txt = "STRONG PUT (PE) — NEXT 5M BEAR" if active_prob >= strong_pct else "BUY PUT (PE) — 5M SETUP"

        stocks_out = self._evaluate_stocks(settings, is_bull_dom, active_prob, bars_5m_copy, prev_close_copy)

        return {
            "ok": True,
            "version": "10.1",
            "brokerSource": "m.Stock Trading API (Type B)",
            "engineMode": self.mode_label if tok_ok else "STANDBY (SET MSTOCK TOKEN)",
            "brokerConnected": bool(self.connected and tok_ok),
            "tokenActive": tok_ok,
            "demoEnabled": DEMO_FALLBACK_ENABLED,
            "marketOpen": mkt_open,
            "lastError": self.last_error,
            "serverTime": ist_str(),
            "settings": public_settings(settings),
            "nifty": {
                "price": spot, "chg": chg, "pct": pct,
                "ema9_5m": ema9_5m, "ema21_5m": ema21_5m, "rsi5m": rsi_5m, "atr5m": atr_5m, "dcr5m": dcr_5m,
                "ema21_15m": ema21_15m, "rsi15m": rsi_15m, "st15m": st_15m,
                "ema5_1m": ema5_1m, "dir1m": dir_1m, "dir5m": dir_5m, "dir15m": dir_15m
            },
            "sr": sr,
            "bees": {"price": bees_price, "vwap": bees_vwap["vwap"], "above": bees_vwap["above"], "volRatio": bees_vwap["volRatio"], "volSurge": bees_vwap["volSurge"]},
            "futures": {"vwap": fut_vwap["vwap"], "above": fut_vwap["above"], "volRatio": fut_vwap["volRatio"]},
            "bankNifty": {"price": bank_price, "pct": bank_pct, "dir": bank_dir},
            "vix": {"price": vix_p},
            "fiiDii": {
                "fiiCashCr": settings["fiiCashCr"], "diiCashCr": settings["diiCashCr"],
                "fiiIndexFutCr": settings["fiiIndexFutCr"], "dateLabel": settings["fiiDateLabel"],
                "bias": "BULLISH" if inst_net >= 150 else ("BEARISH" if inst_net <= -150 else "NEUTRAL")
            },
            "macro": macro,
            "signal": {
                "side": sig_side, "action": action_txt, "biasColor": bias_color,
                "callProb": call_prob, "putProb": put_prob, "activeProb": active_prob,
                "isBullDom": is_bull_dom, "zoneStatus": zone_status,
                "advanceTrigger": adv_trigger,
                "entryZone": f"{round2(spot - 5)} - {round2(spot + 5)}",
                "spotSl": spot_sl, "slPts": actual_sl, "trailSl": ema9_5m,
                "spotT1": spot_t1, "spotT2": spot_t2,
                "strikeName": strike_name, "optLtp": opt_ltp, "optOi": opt_oi,
                "optSl": opt_sl, "optSlPts": opt_sl_pts, "optT1": opt_t1, "optT2": opt_t2
            },
            "heavyweights": {"bullCount": b_cnt, "bearCount": s_cnt, "list": hw_list},
            "stocks": stocks_out
        }

    def _evaluate_stocks(
        self,
        settings: Dict[str, Any],
        nifty_bull: bool,
        nifty_prob: int,
        bars_5m_map: Optional[Dict[str, List[Dict[str, Any]]]] = None,
        prev_close_map: Optional[Dict[str, float]] = None,
    ) -> List[Dict[str, Any]]:
        if bars_5m_map is None or prev_close_map is None:
            with self.lock:
                bars_5m_map = {k: [dict(b) for b in v] for k, v in self.bars_5m.items()}
                prev_close_map = dict(self.prev_close)

        wanted = [s.strip().upper().replace(".NS", "") for s in settings["intradayTickers"].split(",") if s.strip()][:10]
        min_pct = int(settings.get("stockMinPct", 60))
        max_sl_pct = float(settings.get("stockMaxSlPct", 1.15))
        rr1 = float(settings.get("rrTarget1", 1.5))
        rr2 = float(settings.get("rrTarget2", 2.5))
        out = []

        for sym in wanted:
            sb = bars_5m_map.get(sym, [])
            if len(sb) < 15:
                continue
            lp = sb[-1]["c"]
            pc = prev_close_map.get(sym, lp)
            pct = round2(((lp - pc) / pc) * 100.0) if pc else 0.0

            closes = [b["c"] for b in sb]
            e9 = round2(ema_series(closes, 9)[-1])
            e21 = round2(ema_series(closes, 21)[-1])
            rsi = calc_rsi(closes, 14)
            atr = max(round2(lp * 0.002), calc_atr(sb, 14))
            vw = calc_session_vwap(sb)
            b15 = resample_bars(sb, 3)
            sr = detect_sr_zones(sb, b15, pc)

            last_b = sb[-1]
            dcr = round(((last_b["c"] - last_b["l"]) / max(0.01, last_b["h"] - last_b["l"])) * 100)

            b_pts, s_pts = 0.0, 0.0
            if lp > e9 and e9 >= e21:
                b_pts += 26
            elif lp < e9 and e9 <= e21:
                s_pts += 26
            if vw["above"]:
                b_pts += 18
                if vw["volSurge"]:
                    b_pts += 10
            else:
                s_pts += 18
                if vw["volSurge"]:
                    s_pts += 10
            if dcr >= 60:
                b_pts += 12
            elif dcr <= 40:
                s_pts += 12
            if 55 <= rsi <= 76:
                b_pts += 10
            elif 24 <= rsi <= 45:
                s_pts += 10
            if sr["distToSup"] <= lp * 0.004:
                b_pts += 12
            elif sr["distToRes"] <= lp * 0.004:
                s_pts += 12
            if nifty_prob >= 58:
                if nifty_bull:
                    b_pts += 12
                else:
                    s_pts += 12

            c_prob = int(clamp(round(b_pts), 0, 100))
            p_prob = int(clamp(round(s_pts), 0, 100))
            is_buy = c_prob >= p_prob
            prob = c_prob if is_buy else p_prob

            side = "WAIT"
            act = f"WAIT ({prob}%)"
            if prob >= min_pct:
                if is_buy and settings.get("marketOverride") != "BEARISH_ONLY":
                    side = "BUY"
                    act = "STRONG BUY" if prob >= 72 else "BUY (LONG)"
                elif (not is_buy) and settings.get("marketOverride") != "BULLISH_ONLY":
                    side = "SELL"
                    act = "STRONG SELL" if prob >= 72 else "SELL (SHORT)"

            sl_dist = round2(clamp(atr * 1.35, lp * 0.003, lp * (max_sl_pct / 100.0)))
            if is_buy:
                adv_trig = round2(max(lp, sr["nearestSup"] + lp * 0.0015)) if sr["distToSup"] <= lp * 0.004 else round2(lp * 1.001)
                sl = round2(lp - sl_dist)
                t1 = round2(lp + sl_dist * rr1)
                t2 = round2(lp + sl_dist * rr2)
            else:
                adv_trig = round2(min(lp, sr["nearestRes"] - lp * 0.0015)) if sr["distToRes"] <= lp * 0.004 else round2(lp * 0.999)
                sl = round2(lp + sl_dist)
                t1 = round2(lp - sl_dist * rr1)
                t2 = round2(lp - sl_dist * rr2)

            nifty_synced = (side == "BUY" and nifty_bull and nifty_prob >= 58) or (side == "SELL" and (not nifty_bull) and nifty_prob >= 58)

            out.append({
                "sym": sym, "name": STOCK_NAMES.get(sym, sym), "price": lp, "pct": pct,
                "side": side, "action": act, "isBuy": is_buy, "prob": prob,
                "advanceTrigger": adv_trig,
                "entryZone": f"{round2(lp * 0.999)} - {round2(lp * 1.001)}",
                "stopLoss": sl, "slPct": round2((sl_dist / lp) * 100.0), "riskPerShare": max(0.5, sl_dist),
                "target1": t1, "target2": t2,
                "vwap": vw["vwap"], "aboveVwap": vw["above"], "volRatio": vw["volRatio"],
                "nearestSup": sr["nearestSup"], "nearestRes": sr["nearestRes"],
                "niftySynced": nifty_synced
            })

        out.sort(key=lambda x: (1 if x["side"] != "WAIT" else 0, x["prob"]), reverse=True)
        return out


engine = MStockLiveEngine()

app = FastAPI(title="NiftyPulse AI Pro v10.1 m.Stock Trading API Backend")
app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"], allow_credentials=True, allow_methods=["*"], allow_headers=["*"]
)


class ConnectionManager:
    def __init__(self):
        self.active: List[WebSocket] = []

    async def connect(self, ws: WebSocket):
        await ws.accept()
        self.active.append(ws)

    def disconnect(self, ws: WebSocket):
        if ws in self.active:
            self.active.remove(ws)

    async def broadcast(self, payload: str):
        dead = []
        for ws in self.active:
            try:
                await ws.send_text(payload)
            except Exception:
                dead.append(ws)
        for d in dead:
            self.disconnect(d)


ws_manager = ConnectionManager()


async def live_broadcast_loop():
    while True:
        try:
            if ws_manager.active:
                snap = engine.build_snapshot()
                await ws_manager.broadcast(json.dumps(snap))
        except Exception as e:
            logger.error(f"Broadcast error: {e}")
        await asyncio.sleep(1.0)


@app.on_event("startup")
async def on_startup():
    threading.Thread(target=engine.bootstrap, daemon=True).start()
    asyncio.create_task(live_broadcast_loop())


@app.get("/")
@app.get("/health")
def health():
    tok_ok, _ = engine.has_token()
    return {
        "ok": True,
        "version": "10.1",
        "broker": "m.Stock Trading API",
        "mode": engine.mode_label if tok_ok else "STANDBY (SET MSTOCK TOKEN)",
        "brokerConnected": bool(engine.connected and tok_ok),
        "tokenActive": tok_ok,
        "demoEnabled": DEMO_FALLBACK_ENABLED,
        "lastError": engine.last_error,
        "serverTime": ist_str()
    }


@app.get("/api/verify_code")
def verify_code(code: str = ""):
    s = load_settings()
    valid = [c.strip().upper() for c in str(s.get("activationCodes", "")).split(",") if c.strip()]
    ok = code.strip().upper() in valid
    return {
        "ok": ok,
        "message": "NiftyPulse v10.1 m.Stock Activated" if ok else "Invalid Activation Code",
        "settings": public_settings(s) if ok else None
    }


@app.get("/api/live")
def api_live():
    s = load_settings()
    if s.get("maintenanceMode"):
        return {"ok": True, "maintenance": True, "maintenanceMsg": s.get("maintenanceMsg"), "settings": public_settings(s)}
    return engine.build_snapshot()


@app.get("/api/admin_get")
def admin_get(pin: str = ""):
    s = load_settings()
    if pin.strip() != str(s.get("adminPin", "")).strip():
        return JSONResponse(status_code=403, content={"ok": False, "error": "Invalid Admin PIN"})
    raw_tok = sanitize_token(s.get("mstockAccessToken", ""))
    tok_ok = bool(get_api_key() and raw_tok)
    masked_tok = (raw_tok[:10] + "...") if len(raw_tok) > 10 else raw_tok
    return {
        "ok": True,
        "serverTime": ist_str(),
        "mode": engine.mode_label if tok_ok else "STANDBY (SET MSTOCK TOKEN)",
        "brokerConnected": bool(engine.connected and tok_ok),
        "tokenActive": tok_ok,
        "lastError": engine.last_error,
        "hasApiKey": bool(get_api_key()),
        "maskedToken": masked_tok,
        "tokenDate": s.get("mstockTokenDate", ""),
        "settings": s
    }


@app.post("/api/admin_save")
async def admin_save(request: Request):
    body = await request.json()
    s = load_settings()
    if str(body.get("pin", "")).strip() != str(s.get("adminPin", "")).strip():
        return JSONResponse(status_code=403, content={"ok": False, "error": "Invalid Admin PIN"})
    updated = save_settings(body.get("settings", {}))
    if sanitize_token(updated.get("mstockAccessToken")):
        threading.Thread(target=engine.bootstrap, daemon=True).start()
    return {"ok": True, "message": "v10.1 Settings & FII/DII Saved!", "settings": updated}


@app.post("/api/admin_mstock_login")
async def admin_mstock_login(request: Request):
    body = await request.json()
    s = load_settings()
    if str(body.get("pin", "")).strip() != str(s.get("adminPin", "")).strip():
        return JSONResponse(status_code=403, content={"ok": False, "error": "Invalid Admin PIN"})
    cc = body.get("clientCode") or MSTOCK_CLIENT_CODE
    pw = body.get("password") or MSTOCK_PASSWORD
    return engine.login_step1(cc, pw)


@app.post("/api/admin_mstock_otp")
async def admin_mstock_otp(request: Request):
    body = await request.json()
    s = load_settings()
    if str(body.get("pin", "")).strip() != str(s.get("adminPin", "")).strip():
        return JSONResponse(status_code=403, content={"ok": False, "error": "Invalid Admin PIN"})
    return engine.verify_otp_step2(body.get("otp", ""), body.get("refreshToken", ""))


@app.post("/api/admin_mstock_token")
async def admin_mstock_token(request: Request):
    body = await request.json()
    s = load_settings()
    if str(body.get("pin", "")).strip() != str(s.get("adminPin", "")).strip():
        return JSONResponse(status_code=403, content={"ok": False, "error": "Invalid Admin PIN"})
    tok = sanitize_token(body.get("accessToken", ""))
    if not tok:
        return JSONResponse(status_code=400, content={"ok": False, "error": "Access Token cannot be empty"})
    engine.activate_token(tok)
    return {"ok": True, "message": "Daily m.Stock Access Token Saved & Live Stream Started!"}


@app.websocket("/ws")
async def websocket_endpoint(ws: WebSocket):
    await ws_manager.connect(ws)
    try:
        while True:
            await ws.receive_text()
    except WebSocketDisconnect:
        ws_manager.disconnect(ws)
