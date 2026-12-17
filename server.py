"""
================================================================================
NiftyPulse AI Pro v11.2 — m.Stock Real-Time Engine (Verified-Data + Breakout Planner + Journal)
Upgrades in v11.0:
  1. Full Global Macro Engine (24% weight): Gold, DXY, USD/INR, Brent Crude,
     US 10Y Yield, S&P 500, Nikkei 225, Hang Seng, Europe DAX, India/GIFT Proxy.
  2. Auto FII / DII Cash Fetcher from NSE (with seamless Admin fallback).
  3. 1m + 5m + 15m Triple-Trend Sync + 5-Min S/R Consolidation Breakout Engine.
  4. Live Option OI PCR + India VIX Filter + Strict Backend Safety Locks.
================================================================================
"""

import os
import re
import io
import csv
import json
import time
import hmac
import math
import base64
import struct
import asyncio
import hashlib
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
logger = logging.getLogger("NiftyPulseV112")

IST = timezone(timedelta(hours=5, minutes=30))
DATA_DIR = os.getenv("NP_DATA_DIR", ".").strip() or "."
os.makedirs(DATA_DIR, exist_ok=True)

SETTINGS_FILE = os.path.join(DATA_DIR, "np_v112_settings.json")
SCRIP_CACHE_FILE = os.path.join(DATA_DIR, "mstock_scripmaster.json")

MSTOCK_BASE = "https://api.mstock.trade"
MSTOCK_WS_URLS = ["wss://ws.mstock.trade", "wss://ws.miraeassetmaps.in"]

DEMO_FALLBACK_ENABLED = os.getenv("ALLOW_DEMO_FALLBACK", "false").strip().lower() in ("1", "true", "yes")


def get_api_key() -> str:
    return (os.getenv("MSTOCK_API_KEY") or "").strip()


MSTOCK_CLIENT_CODE = os.getenv("MSTOCK_CLIENT_CODE", "").strip()
MSTOCK_PASSWORD = os.getenv("MSTOCK_PASSWORD", "").strip()
ENV_MSTOCK_TOKEN = os.getenv("MSTOCK_ACCESS_TOKEN", "").strip()
MSTOCK_TOTP_SECRET = re.sub(r"\s+", "", os.getenv("MSTOCK_TOTP_SECRET", "")).upper()
ALLOW_CLOSED_SIGNALS = os.getenv("ALLOW_CLOSED_SIGNALS", "false").strip().lower() in ("1", "true", "yes")

DEFAULT_SETTINGS = {
    "appTitle": "NiftyPulse AI Pro v11.2",
    "adminPin": os.getenv("ADMIN_PIN", "998877"),
    "activationCodes": os.getenv("ACTIVATION_CODES", "NP-OWNER-2026, NP-USER-02, SW-OWNER-2026"),
    "mstockAccessToken": ENV_MSTOCK_TOKEN,
    "mstockTokenDate": "",
    "entryMinPct": 62,
    "strongMinPct": 75,
    "slAtrMult": 1.35,
    "minSlPts": 16,
    "maxSlPts": 45,
    "rrTarget1": 1.5,
    "rrTarget2": 2.5,
    "niftyLotSize": 65,
    "srZonePts": 24,
    "requireConsolidation": False,
    "intradayTickers": "HDFCBANK, RELIANCE, ICICIBANK, SBIN, INFY, TCS, LT, AXISBANK, BHARTIARTL, BAJFINANCE",
    "stockMinPct": 62,
    "stockMaxSlPct": 1.15,
    "fiiCashCr": 0.0,
    "diiCashCr": 0.0,
    "fiiIndexFutCr": 0.0,
    "fiiDateLabel": "Not set",
    "autoFiiEnabled": True,
    "marketOverride": "AUTO",
    "entryMode": "BREAKOUT",
    "mtfAlign": "ALL",
    "consolBars": 8,
    "consolMaxAtr": 2.8,
    "breakFreshBars": 4,
    "macroMaxPts": 14,
    "macroConflictBlock": True,
    "noTradeOpenMin": 15,
    "noTradeCloseMin": 20,
    "expiryCutoff": "14:30",
    "vixMax": 22,
    "flipCooldownMin": 10,
    "maxSignalsPerDay": 4,
    "maxConsecLoss": 3,
    "rsiOversold": 28,
    "rsiOverbought": 72,
    "eventBannerText": "",
    "maintenanceMode": False,
    "maintenanceMsg": "NiftyPulse v11.2 updating. Please check back in 1 minute."
}

STOCK_NAMES = {
    "HDFCBANK": "HDFC Bank", "RELIANCE": "Reliance Ind", "ICICIBANK": "ICICI Bank",
    "SBIN": "SBI", "INFY": "Infosys", "TCS": "TCS", "TATAMOTORS": "Tata Motors", "TMPV": "Tata Motors PV",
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


def totp_now(secret: str, step: int = 30, digits: int = 6, offset: int = 0) -> str:
    key = base64.b32decode(secret + "=" * (-len(secret) % 8), casefold=True)
    counter = int(time.time() // step) + offset
    h = hmac.new(key, struct.pack(">Q", counter), hashlib.sha1).digest()
    o = h[-1] & 0x0F
    code = (struct.unpack(">I", h[o:o + 4])[0] & 0x7FFFFFFF) % (10 ** digits)
    return str(code).zfill(digits)


def norm_scrip(row: Dict[str, Any]) -> Optional[Dict[str, Any]]:
    if not isinstance(row, dict):
        return None
    def g(*ks):
        for k in ks:
            v = row.get(k)
            if v not in (None, ""):
                return str(v).strip()
        return ""
    tok = g("token", "instrument_token", "symboltoken")
    exch = g("exch_seg", "exchange").upper()
    inst = g("instrumenttype", "instrument_type").upper()
    a, b = g("symbol", "tradingsymbol"), g("name")
    if not tok or not exch:
        return None
    def pick(suffixes):
        for s in (a, b):
            if s.upper().endswith(suffixes):
                return s
        return ""
    if inst.startswith("OPT"):
        tsym = pick(("CE", "PE")) or a
    elif inst.startswith("FUT"):
        tsym = pick(("FUT",)) or a
    elif inst in ("EQ", ""):
        tsym = pick(("-EQ",)) or a
    else:
        tsym = a
    under = b if tsym == a else a
    return {"token": tok, "exch": exch, "inst": inst, "tsym": tsym, "under": under,
            "a": a.upper(), "b": b.upper(), "expiry": g("expiry"),
            "strike": g("strike"), "lot": g("lotsize")}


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
            "stockMinPct", "stockMaxSlPct", "fiiCashCr", "diiCashCr", "fiiIndexFutCr",
            "consolBars", "consolMaxAtr", "breakFreshBars", "macroMaxPts", "noTradeOpenMin", "noTradeCloseMin",
            "vixMax", "flipCooldownMin", "maxSignalsPerDay", "maxConsecLoss", "rsiOversold", "rsiOverbought"
        ]:
            try:
                cur[nk] = float(cur[nk])
            except Exception:
                pass
        cur["entryMinPct"] = int(max(55, min(85, cur["entryMinPct"])))
        cur["strongMinPct"] = int(max(cur["entryMinPct"] + 5, min(92, cur["strongMinPct"])))
        cur["niftyLotSize"] = int(max(25, min(200, cur["niftyLotSize"])))
        cur["maintenanceMode"] = bool(cur["maintenanceMode"] in [True, "true", "True", 1])
        cur["autoFiiEnabled"] = bool(cur.get("autoFiiEnabled", True) in [True, "true", "True", 1])
        cur["requireConsolidation"] = bool(cur.get("requireConsolidation", False) in [True, "true", "True", 1])
        cur["macroConflictBlock"] = bool(cur.get("macroConflictBlock") in [True, "true", "True", 1])
        cur["entryMode"] = cur.get("entryMode") if cur.get("entryMode") in ("BREAKOUT", "SCORE") else "BREAKOUT"
        cur["mtfAlign"] = cur.get("mtfAlign") if cur.get("mtfAlign") in ("ALL", "BALANCED", "OFF") else "ALL"
        cur["consolBars"] = int(max(4, min(20, cur["consolBars"])))
        cur["consolMaxAtr"] = float(max(1.2, min(6.0, cur["consolMaxAtr"])))
        cur["breakFreshBars"] = int(max(1, min(10, cur["breakFreshBars"])))
        cur["macroMaxPts"] = float(max(0, min(25, cur["macroMaxPts"])))
        cur["noTradeOpenMin"] = int(max(0, min(60, cur["noTradeOpenMin"])))
        cur["noTradeCloseMin"] = int(max(0, min(60, cur["noTradeCloseMin"])))
        cur["maxSignalsPerDay"] = int(max(1, min(20, cur["maxSignalsPerDay"])))
        cur["maxConsecLoss"] = int(max(1, min(10, cur["maxConsecLoss"])))
        cur["flipCooldownMin"] = int(max(0, min(60, cur["flipCooldownMin"])))
        if not re.fullmatch(r"\d{1,2}:\d{2}", str(cur.get("expiryCutoff", ""))):
            cur["expiryCutoff"] = "14:30"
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
        "%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M", "%Y-%m-%dT%H:%M:%S%z",
        "%Y-%m-%dT%H:%M:%S", "%d-%m-%Y %H:%M:%S", "%d-%m-%Y %H:%M",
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
            "t": ch[-1]["t"], "day": ch[-1]["day"], "hhmm": ch[-1]["hhmm"],
            "o": ch[0]["o"], "h": max(b["h"] for b in ch),
            "l": min(b["l"] for b in ch), "c": ch[-1]["c"],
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
            upper.append(bu); lower.append(bl); direction.append(1)
        else:
            fu = bu if (bu < upper[k - 1] or bars[k - 1]["c"] > upper[k - 1]) else upper[k - 1]
            fl = bl if (bl > lower[k - 1] or bars[k - 1]["c"] < lower[k - 1]) else lower[k - 1]
            upper.append(fu); lower.append(fl)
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
    ref_bar = today[-2] if len(today) >= 2 else today[-1]
    last_v = float(ref_bar.get("v", 0) or 0)
    vol_ratio = round2(last_v / avg_v) if avg_v > 0 else 1.0
    return {"vwap": vwap, "above": price >= vwap, "volRatio": vol_ratio, "volSurge": vol_ratio >= 1.25}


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
        "nearestSup": round2(nearest_sup), "nearestRes": round2(nearest_res),
        "distToSup": round2(price - nearest_sup), "distToRes": round2(nearest_res - price)
    }


def macro_analysis(m: Dict[str, Any], st: Dict[str, Any]) -> Dict[str, Any]:
    """Turns global cues into one Nifty bias score (+ = bullish) with a reason for every factor."""
    maxpts = float(st.get("macroMaxPts", 12))

    def val(k):
        d = m.get(k) or {}
        return (float(d.get("pct", 0.0)), True) if d.get("ok") else (0.0, False)

    def avg(keys):
        vs = [val(k)[0] for k in keys if val(k)[1]]
        return (sum(vs) / len(vs), True) if vs else (0.0, False)

    # (label, pct, ok, weight, scale, inverted, bull_text, bear_text)
    us, us_ok = avg(["sp500", "nasdaq"])
    asia, asia_ok = avg(["nikkei", "hangseng"])
    rows = [
        ("US Market (S&P/Nasdaq)", us, us_ok, 4, 0.9, False, "US market shokto", "US market durbol"),
        ("Asia (Nikkei/Hang Seng)", asia, asia_ok, 3, 1.2, False, "Asia shokto", "Asia durbol"),
        ("Europe (DAX)", *val("dax"), 2, 1.0, False, "Europe shokto", "Europe durbol"),
        ("Crude Oil", *val("crude"), 3, 2.0, True, "Crude komche (India-r jonno bhalo)", "Crude barche (India-r jonno kharap)"),
        ("USD/INR (Rupee)", *val("usdinr"), 3, 0.35, True, "Rupee shokto", "Rupee durbol"),
        ("Dollar Index (DXY)", *val("dxy"), 2, 0.5, True, "Dollar durbol (FII inflow-e sohayok)", "Dollar shokto (FII outflow-er chap)"),
        ("US 10Y Yield", *val("us10y"), 2, 2.5, True, "Yield komche", "Yield barche (equity-te chap)"),
        ("Gold", *val("gold"), 1, 1.5, True, "Gold shanto (risk-on)", "Gold lafacche (risk-off/bhoy)"),
        ("India ETF (INDY, US-listed)", *val("giftProxy"), 1, 1.0, False, "India ETF shokto", "India ETF durbol"),
    ]
    tw = sum(r[3] for r in rows)
    factors, total, live = [], 0.0, 0
    for name, pct, ok, w, scale, inv, tb, tr in rows:
        if not ok:
            factors.append({"name": name, "pct": None, "effect": 0.0, "stance": "NA", "text": "data ashe ni"})
            continue
        live += 1
        raw = clamp(pct / scale, -1.0, 1.0) * (-1.0 if inv else 1.0) * w
        eff = raw * (maxpts / tw) if tw else 0.0
        total += eff
        stance = "BULL" if eff >= 0.35 else ("BEAR" if eff <= -0.35 else "NEUTRAL")
        txt = tb if stance == "BULL" else (tr if stance == "BEAR" else "Neutral / chhoto move")
        factors.append({"name": name, "pct": round2(pct), "effect": round2(eff), "stance": stance, "text": f"{txt} ({pct:+.2f}%)"})
    bias = "BULLISH" if total >= 0.25 * maxpts else ("BEARISH" if total <= -0.25 * maxpts else "NEUTRAL")
    if live == 0:
        bias = "NO DATA"
        total = 0.0
    return {"net": round2(total), "max": maxpts, "bias": bias, "live": live, "factors": factors,
            "strong": abs(total) >= 0.5 * maxpts and live > 0}


def detect_breakout(bars: List[Dict[str, Any]], atr: float, spot: float, w_cfg: int, max_atr: float, fresh: int) -> Dict[str, Any]:
    """5m consolidation box -> breakout / retest / fake-break detector (today's candles only)."""
    out = {"state": "NONE", "confirmed": False, "dir": "", "boxHigh": 0.0, "boxLow": 0.0, "age": 0,
           "text": "5m range banche ni - trend/choppy", "waitMsg": "NO CLEAN 5M RANGE YET"}
    if not bars or atr <= 0:
        return out
    day = bars[-1]["day"]
    db = [b for b in bars if b["day"] == day]
    n = len(db)
    if n < 8:
        out["text"] = "Early session - 5m range banchte somoy lagbe"
        out["waitMsg"] = "EARLY SESSION - RANGE BUILDING"
        return out
    W = max(5, min(w_cfg, n - 3))
    buf = max(2.0, 0.1 * atr)
    for k in range(0, fresh + 1):
        end = n - 1 - k
        start = end - W
        if start < 0:
            break
        box = db[start:end]
        bh = max(b["h"] for b in box)
        bl = min(b["l"] for b in box)
        rng = bh - bl
        if rng > max_atr * atr or rng < 0.5 * atr:
            continue
        post = db[end:]                      # bars after the box (last one is the forming candle)
        done = post[:-1]                      # completed post-box candles
        out.update({"boxHigh": round2(bh), "boxLow": round2(bl), "age": k})
        up_close = any(b["c"] > bh + buf for b in done)
        dn_close = any(b["c"] < bl - buf for b in done)
        live_up = spot > bh + buf + 0.25 * atr
        live_dn = spot < bl - buf - 0.25 * atr
        if up_close or dn_close or live_up or live_dn:
            if (up_close or live_up) and not (dn_close or live_dn):
                d = "UP"
            elif (dn_close or live_dn) and not (up_close or live_up):
                d = "DOWN"
            else:
                out.update({"state": "CHOP", "text": "Dui dik-e fake break - choppy", "waitMsg": "CHOPPY - BOTH SIDE BREAK"})
                return out
            edge = bh if d == "UP" else bl
            ext = (spot - edge) if d == "UP" else (edge - spot)
            inside_again = (spot < bh) if d == "UP" else (spot > bl)
            if inside_again:
                out.update({"state": "FAKE", "dir": d, "text": f"FAKE BREAK {d} - price box-e fire esheche", "waitMsg": "FAKE BREAK - WAIT"})
                return out
            if ext > 2.2 * atr:
                out.update({"state": "LATE_" + d, "dir": d, "text": f"Breakout {d} hoye geche ({round(ext)} pts age) - chase na, pullback wait",
                            "waitMsg": "BREAKOUT EXTENDED - WAIT PULLBACK"})
                return out
            retest = ext <= 0.6 * atr and k >= 1
            out.update({"state": ("RETEST_" if retest else "BREAKOUT_") + d, "confirmed": True, "dir": d,
                        "text": f"5M BOX {round2(bl)}-{round2(bh)} {'RETEST HOLD' if retest else 'BREAKOUT'} {d}",
                        "waitMsg": ""})
            return out
        if k == 0:
            out.update({"state": "CONSOLIDATING", "dir": "",
                        "text": f"5M CONSOLIDATION {round2(bl)} - {round2(bh)} ({round2(rng)} pts)",
                        "waitMsg": f"CONSOLIDATING {round2(bl)}-{round2(bh)} - BREAK WAIT",
                        "upTrigger": round2(bh + buf), "downTrigger": round2(bl - buf)})
            return out
    return out


def detect_consolidation_breakout(bars_5m, spot, atr_5m, sr, zone_pts, settings=None) -> Dict[str, Any]:
    """v11.2: candle-CLOSE confirmed breakout / retest / fake-break / late-chase detector on today's 5m box."""
    st = settings or {}
    bo = detect_breakout(bars_5m, atr_5m, spot, int(st.get("consolBars", 8)), float(st.get("consolMaxAtr", 2.8)), int(st.get("breakFreshBars", 4)))
    raw = bo["state"]
    if raw in ("BREAKOUT_UP", "RETEST_UP"):
        state = "BREAKOUT_UP"
    elif raw in ("BREAKOUT_DOWN", "RETEST_DOWN"):
        state = "BREAKDOWN_DN"
    elif raw == "CONSOLIDATING":
        state = "CONSOLIDATING"
    else:
        state = "EXPANSION"
    bh, bl = bo.get("boxHigh", 0.0), bo.get("boxLow", 0.0)
    have_box = bh > 0 and bl > 0
    near_sup = bool(have_box and abs(bl - sr.get("nearestSup", bl)) <= zone_pts * 1.25)
    near_res = bool(have_box and abs(bh - sr.get("nearestRes", bh)) <= zone_pts * 1.25)
    out = dict(bo)
    out.update({
        "state": state, "rawState": raw, "boxHigh": bh or spot, "boxLow": bl or spot,
        "boxRange": round2(bh - bl) if have_box else 0.0, "tight": have_box and state != "EXPANSION",
        "nearSR": near_sup or near_res, "nearSup": near_sup, "nearRes": near_res, "label": bo.get("text", "")
    })
    return out


JOURNAL_FILE = os.path.join(DATA_DIR, "np_v102_journal.json")


class SignalJournal:
    """Paper-tracks every live signal (index points / R-multiple) so the REAL win-rate becomes visible."""

    def __init__(self):
        self.lock = threading.RLock()
        self.trades: List[Dict[str, Any]] = []
        self.pending: Optional[Tuple[str, float]] = None
        try:
            with open(JOURNAL_FILE, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, list):
                self.trades = d[-600:]
        except Exception:
            pass

    def _save(self):
        try:
            with open(JOURNAL_FILE, "w", encoding="utf-8") as f:
                json.dump(self.trades[-600:], f)
        except Exception as e:
            logger.warning(f"journal save: {e}")

    @staticmethod
    def _close(t: Dict[str, Any], status: str, exit_px: float, now_dt):
        risk = max(0.01, abs(t["entry"] - t["sl"]))
        move = (exit_px - t["entry"]) if t["side"] == "CALL" else (t["entry"] - exit_px)
        t["status"] = status
        t["exit"] = round2(exit_px)
        t["r"] = round2(move / risk)
        t["points"] = round2(move)
        t["closedAt"] = now_dt.strftime("%H:%M:%S")
        t["mins"] = int(max(0, (time.time() - t["openTs"]) / 60))

    def update(self, side: str, spot: float, plan: Dict[str, Any], mkt_open: bool):
        now_dt = now_ist()
        mins = now_dt.hour * 60 + now_dt.minute
        with self.lock:
            changed = False
            op = next((t for t in self.trades if t["status"] == "OPEN"), None)
            if op and spot > 0:
                long = op["side"] == "CALL"
                if (long and spot <= op["sl"]) or ((not long) and spot >= op["sl"]):
                    self._close(op, "SL", op["sl"], now_dt); changed = True
                elif (long and spot >= op["t1"]) or ((not long) and spot <= op["t1"]):
                    self._close(op, "T1", op["t1"], now_dt); changed = True
                elif mins >= 15 * 60 + 20 or (time.time() - op["openTs"]) > 90 * 60 or not mkt_open:
                    self._close(op, "TIME", spot, now_dt); changed = True
            elif side in ("CALL", "PUT") and mkt_open and plan.get("sl") and spot > 0:
                if self.pending and self.pending[0] == side:
                    if time.time() - self.pending[1] >= 15:
                        self.trades.append({
                            "id": int(time.time()), "date": now_dt.strftime("%Y-%m-%d"), "time": now_dt.strftime("%H:%M:%S"),
                            "side": side, "entry": round2(spot), "sl": plan["sl"], "t1": plan["t1"], "t2": plan["t2"],
                            "prob": plan.get("prob", 0), "strike": plan.get("strike", ""), "why": plan.get("why", "")[:140],
                            "optRisk": plan.get("optRisk", 0), "lot": plan.get("lot", 65),
                            "status": "OPEN", "openTs": time.time()})
                        self.pending = None
                        changed = True
                else:
                    self.pending = (side, time.time())
            if side not in ("CALL", "PUT"):
                self.pending = None
            if changed:
                self.trades = self.trades[-600:]
                self._save()

    def today_guard(self) -> Dict[str, Any]:
        today = now_ist().strftime("%Y-%m-%d")
        with self.lock:
            tt = [t for t in self.trades if t["date"] == today]
        closed = [t for t in tt if t["status"] != "OPEN"]
        consec = 0
        for t in reversed(closed):
            if t.get("r", 0) <= 0:
                consec += 1
            else:
                break
        return {"signalsToday": len(tt), "consecLoss": consec, "dayR": round2(sum(t.get("r", 0) for t in closed))}

    def stats(self) -> Dict[str, Any]:
        with self.lock:
            tr = list(self.trades)
        closed = [t for t in tr if t["status"] != "OPEN"]

        def agg(lst):
            n = len(lst)
            w = sum(1 for t in lst if t.get("r", 0) > 0)
            tot = sum(t.get("r", 0) for t in lst)
            inr = sum(t.get("r", 0) * t.get("optRisk", 0) * t.get("lot", 65) for t in lst)
            return {"n": n, "wins": w, "losses": n - w, "winRate": round(100.0 * w / n, 1) if n else 0.0,
                    "totalR": round2(tot), "avgR": round2(tot / n) if n else 0.0, "estInr": int(round(inr))}
        today = now_ist().strftime("%Y-%m-%d")
        return {
            "all": agg(closed), "today": agg([t for t in closed if t["date"] == today]),
            "call": agg([t for t in closed if t["side"] == "CALL"]), "put": agg([t for t in closed if t["side"] == "PUT"]),
            "open": next((t for t in tr if t["status"] == "OPEN"), None),
            "recent": list(reversed(tr[-25:])), "guard": self.today_guard()
        }

    def reset(self):
        with self.lock:
            self.trades = []
            self.pending = None
            self._save()


journal = SignalJournal()


MACRO_SYMBOLS = {
    "gold": ("GC=F", "Gold (COMEX)"), "dxy": ("DX-Y.NYB", "Dollar Index (DXY)"), "usdinr": ("INR=X", "USD / INR"),
    "crude": ("BZ=F", "Brent Crude"), "us10y": ("^TNX", "US 10Y Yield"), "sp500": ("^GSPC", "US S&P 500"),
    "nasdaq": ("^IXIC", "US Nasdaq"), "nikkei": ("^N225", "Asia Nikkei 225"), "hangseng": ("^HSI", "Asia Hang Seng"),
    "dax": ("^GDAXI", "Europe DAX"), "giftProxy": ("INDY", "India ETF INDY (US-listed proxy)"),
}


class GlobalMacroCache:
    """Global cues from Yahoo Finance. v11.2: NO fake default numbers (ok=False until really fetched),
    correct previous-close (daily %), parallel fetch, never blocks the event loop."""

    def __init__(self):
        self.last_fetch = 0.0
        self.busy = False
        self.data = {k: {"price": 0.0, "pct": 0.0, "ok": False, "name": v[1]} for k, v in MACRO_SYMBOLS.items()}

    def _fetch_one(self, key: str):
        sym, label = MACRO_SYMBOLS[key]
        try:
            url = f"https://query1.finance.yahoo.com/v8/finance/chart/{sym}?range=5d&interval=1d"
            r = requests.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=6)
            if r.status_code != 200:
                return
            res = r.json()["chart"]["result"][0]
            meta = res["meta"]
            ts = res.get("timestamp") or []
            cl = (res["indicators"]["quote"][0].get("close") or [])
            pairs = [(t, c) for t, c in zip(ts, cl) if c is not None]
            if not pairs:
                return
            price = float(meta.get("regularMarketPrice") or pairs[-1][1])
            last_t, last_c = pairs[-1]
            rt = int(meta.get("regularMarketTime") or last_t)
            off = int(meta.get("gmtoffset") or 0)
            same_day = ((last_t + off) // 86400) == ((rt + off) // 86400)
            prev = float(pairs[-2][1]) if (same_day and len(pairs) >= 2) else float(last_c)
            if price > 0 and prev > 0:
                self.data[key] = {"price": round2(price), "pct": round2((price - prev) / prev * 100.0), "ok": True, "name": label}
        except Exception:
            pass

    def _refresh(self):
        try:
            from concurrent.futures import ThreadPoolExecutor
            with ThreadPoolExecutor(max_workers=6) as ex:
                for k in MACRO_SYMBOLS:
                    ex.submit(self._fetch_one, k)
        finally:
            self.last_fetch = time.time()
            self.busy = False

    def get(self) -> Dict[str, Any]:
        if time.time() - self.last_fetch >= 240 and not self.busy:
            self.busy = True
            threading.Thread(target=self._refresh, daemon=True).start()
        return self.data


class FiiDiiAutoCache:
    """Auto-fetches latest FII/DII Cash Net from NSE public API with graceful fallback to Admin settings."""

    def __init__(self):
        self.last_fetch = 0.0
        self.busy = False
        self.auto_ok = False
        self.fii_cash = None
        self.dii_cash = None
        self.date_label = ""

    def _refresh(self):
        try:
            sess = requests.Session()
            hdr = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/124.0.0.0 Safari/537.36",
                "Accept": "application/json, text/plain, */*",
                "Accept-Language": "en-US,en;q=0.9",
                "Referer": "https://www.nseindia.com/reports/fii-dii"
            }
            sess.get("https://www.nseindia.com", headers=hdr, timeout=6)
            r = sess.get("https://www.nseindia.com/api/fiidiiTradeReact", headers=hdr, timeout=8)
            if r.status_code == 200:
                rows = r.json()
                fii_v, dii_v, dt_lbl = None, None, ""
                for row in rows:
                    cat = str(row.get("category", "")).upper()
                    net_val = float(str(row.get("netValue", "0")).replace(",", ""))
                    if "FII" in cat or "FPI" in cat:
                        fii_v = round2(net_val)
                        dt_lbl = str(row.get("date", "")).strip()
                    elif "DII" in cat:
                        dii_v = round2(net_val)
                if fii_v is not None and dii_v is not None:
                    self.fii_cash = fii_v
                    self.dii_cash = dii_v
                    self.date_label = f"NSE Auto ({dt_lbl})" if dt_lbl else "NSE Auto Live"
                    self.auto_ok = True
                    logger.info(f"Auto FII/DII fetched: FII={fii_v} Cr, DII={dii_v} Cr ({dt_lbl})")
        except Exception as e:
            logger.info(f"Auto FII/DII NSE fetch skipped (using Admin fallback): {e}")
        finally:
            self.last_fetch = time.time()
            self.busy = False

    def get(self, settings: Dict[str, Any]) -> Dict[str, Any]:
        if settings.get("autoFiiEnabled", True) and (time.time() - self.last_fetch >= 1800) and not self.busy:
            self.busy = True
            threading.Thread(target=self._refresh, daemon=True).start()
        if settings.get("autoFiiEnabled", True) and self.auto_ok and self.fii_cash is not None:
            return {
                "fiiCashCr": self.fii_cash,
                "diiCashCr": self.dii_cash,
                "fiiIndexFutCr": float(settings.get("fiiIndexFutCr", 0)),
                "dateLabel": self.date_label,
                "source": "AUTO_NSE"
            }
        return {
            "fiiCashCr": float(settings.get("fiiCashCr", 0)),
            "diiCashCr": float(settings.get("diiCashCr", 0)),
            "fiiIndexFutCr": float(settings.get("fiiIndexFutCr", 0)),
            "dateLabel": settings.get("fiiDateLabel", "Manual Admin"),
            "source": "MANUAL_ADMIN"
        }


macro_cache = GlobalMacroCache()
fii_cache = FiiDiiAutoCache()


class MStockLiveEngine:

    def __init__(self):
        self.connected = False
        self.ws_running = False
        self.ws_connected = False
        self.rest_poller_running = False
        self.watchdog_running = False
        self.ws_gen = 0
        self.ws_app = None
        self.last_ws_tick_ts = 0.0
        self.mode_label = "STANDBY (SET MSTOCK TOKEN)"
        self.last_error = ""
        self.pending_login: Dict[str, str] = {}
        self._bootstrap_lock = threading.Lock()
        self.token_invalid = False
        self.boot_date = ""
        self.last_boot_try = 0.0
        self.auto_login_blocked = ""
        self.auto_attempts: Dict[str, int] = {}
        self.last_auto_try = 0.0
        self.lot_size = 0
        self.stats = {"wsTicks": 0, "restOk": 0, "restFail": 0, "histOk": 0, "histFail": 0, "autoLogins": 0}

        self.tokens: Dict[str, Dict[str, Any]] = {}
        self.token_to_key: Dict[str, str] = {}
        self.live_ticks: Dict[str, Dict[str, Any]] = {}
        self.bars_1m: Dict[str, List[Dict[str, Any]]] = {}
        self.bars_5m: Dict[str, List[Dict[str, Any]]] = {}
        self.prev_close: Dict[str, float] = {}
        self.option_chain_meta: Dict[str, Any] = {}
        self.opt_pool: List[Tuple[Any, int, str, str, str]] = []
        self.cum_vol: Dict[str, float] = {}
        self.ws_div: Dict[str, float] = {}
        self.index_hist_poll: Dict[str, float] = {}
        self.nifty_sig_lock: Dict[str, Any] = {}
        self.expiry_date = None
        self.last_issue: Dict[str, Any] = {}
        self._prev_side = "WAIT"
        self.index_hist_poll: Dict[str, float] = {}
        self.stock_sig_locks: Dict[str, Dict[str, Any]] = {}
        self.lock = threading.RLock()

    def _headers(self, access_token: str) -> Dict[str, str]:
        return {
            "X-Mirae-Version": "1",
            "Authorization": f"Bearer {access_token}",
            "X-PrivateKey": get_api_key(),
            "Content-Type": "application/json"
        }

    def _data_call(self, url: str, token: str, payload: Optional[Dict[str, Any]], timeout: float = 8.0) -> requests.Response:
        r = requests.request("GET", url, json=payload, headers=self._headers(token), timeout=timeout)
        if r.status_code in (404, 405):
            r = requests.request("POST", url, json=payload, headers=self._headers(token), timeout=timeout)
        if r.status_code in (401, 403):
            self.token_invalid = True
        return r

    @staticmethod
    def _body_flag(data: Dict[str, Any]) -> Tuple[bool, str]:
        st = str(data.get("status", "")).strip().lower()
        ok = st in ("true", "success", "ok")
        msg = str(data.get("message") or data.get("error") or data.get("raw") or "").strip()
        return ok, msg

    def validate_token(self, token: str) -> Tuple[str, str]:
        if not get_api_key():
            return "invalid", "MSTOCK_API_KEY Render Environment-e nei."
        try:
            r = requests.request(
                "GET", f"{MSTOCK_BASE}/openapi/typeb/instruments/quote",
                json={"mode": "LTP", "exchangeTokens": {"NSE": ["3045"]}},
                headers=self._headers(token), timeout=10)
            data = self._safe_json(r)
            ok, msg = self._body_flag(data)
            ecode = str(data.get("errorcode") or data.get("error_type") or "")
            if r.status_code == 200 and (ok or (data.get("data") or {}).get("fetched")):
                self.token_invalid = False
                return "valid", "Token valid"
            if r.status_code in (401, 403) or ecode in ("IA401", "IA403"):
                return "invalid", f"m.Stock token/API-key reject korlo ({r.status_code} {ecode}): {msg[:140]}"
            return "unknown", f"Probe HTTP {r.status_code}: {msg[:140]}"
        except Exception as e:
            return "unknown", f"Probe network error: {e}"

    def login_step1(self, client_code: str, password: str) -> Dict[str, Any]:
        api_key = get_api_key()
        if not api_key:
            return {"ok": False, "error": "MSTOCK_API_KEY missing in Render Environment Variables."}
        cc = (client_code or MSTOCK_CLIENT_CODE).strip()
        pw = (password or MSTOCK_PASSWORD).strip()
        if not cc or not pw:
            return {"ok": False, "error": "Client Code ar Password duto-i dite hobe."}
        try:
            r = requests.post(
                f"{MSTOCK_BASE}/openapi/typeb/connect/login",
                json={"clientcode": cc, "password": pw, "totp": "", "state": ""},
                headers={"X-Mirae-Version": "1", "X-PrivateKey": api_key, "Content-Type": "application/json"},
                timeout=15)
            data = self._safe_json(r)
            ok, msg = self._body_flag(data)
            d = data.get("data") or {}
            if r.status_code == 200 and ok and isinstance(d, dict):
                pend_jwt = sanitize_token(d.get("jwtToken") or "")
                pend_ref = sanitize_token(d.get("refreshToken") or "")
                self.pending_login = {"jwt": pend_jwt, "refresh": pend_ref, "ts": str(time.time())}
                return {"ok": True, "directToken": False, "refreshToken": pend_ref or pend_jwt,
                        "message": msg or "OTP/TOTP step: 6-digit code nicher box-e din."}
            return {"ok": False, "error": f"m.Stock login failed ({r.status_code}): {msg or str(data)[:160]}"}
        except Exception as e:
            return {"ok": False, "error": f"Login network error: {e}"}

    def _finish_session(self, data: Dict[str, Any], pending: Dict[str, str]) -> Tuple[str, str]:
        d = data.get("data") or {}
        if not isinstance(d, dict):
            return "", "no data"
        tok = sanitize_token(d.get("jwtToken") or d.get("access_token") or "")
        if not tok or tok == pending.get("jwt"):
            return "", "session token pawa jayni"
        return tok, ""

    def verify_otp_step2(self, otp: str, refresh_token: str = "", mode: str = "") -> Dict[str, Any]:
        api_key = get_api_key()
        if not api_key:
            return {"ok": False, "error": "MSTOCK_API_KEY missing in Render Environment Variables."}
        code = re.sub(r"\D", "", otp or "")
        if not code and MSTOCK_TOTP_SECRET:
            code = totp_now(MSTOCK_TOTP_SECRET)
        if not code:
            return {"ok": False, "error": "6-digit OTP / Authenticator TOTP din."}
        pend = dict(self.pending_login or {})
        cands = []
        for c in (refresh_token, pend.get("refresh"), pend.get("jwt")):
            c = sanitize_token(c or "")
            if c and c not in cands:
                cands.append(c)
        if not cands:
            return {"ok": False, "error": "Age 'Send OTP' (Step 1) korun, tarpor OTP din."}
        hdr = {"X-Mirae-Version": "1", "X-PrivateKey": api_key, "Content-Type": "application/json"}
        errs = []
        for rt in cands:
            attempts = []
            if mode != "totp":
                attempts.append(("session/token", {"refreshToken": rt, "otp": code}))
            if mode != "otp":
                attempts.append(("session/verifytotp", {"refreshToken": rt, "totp": code}))
            for path, body in attempts:
                try:
                    r = requests.post(f"{MSTOCK_BASE}/openapi/typeb/{path}", json=body, headers=hdr, timeout=15)
                    data = self._safe_json(r)
                    ok, msg = self._body_flag(data)
                    tok, why = self._finish_session(data, pend)
                    if tok and (ok or r.status_code == 200):
                        return self.activate_token(tok, source="login")
                    errs.append(f"{path}({r.status_code}): {msg or why}")
                except Exception as e:
                    errs.append(f"{path}: {e}")
        return {"ok": False, "error": " | ".join(errs[-3:]) or "OTP/TOTP verify failed."}

    def auto_login_possible(self) -> bool:
        return bool(get_api_key() and MSTOCK_CLIENT_CODE and MSTOCK_PASSWORD and MSTOCK_TOTP_SECRET)

    def auto_login(self, force: bool = False) -> Dict[str, Any]:
        if not self.auto_login_possible():
            return {"ok": False, "error": "Auto-login-er jonno MSTOCK_API_KEY, MSTOCK_CLIENT_CODE, MSTOCK_PASSWORD, MSTOCK_TOTP_SECRET lagbe."}
        today = now_ist().strftime("%Y-%m-%d")
        if self.auto_login_blocked and not force:
            return {"ok": False, "error": self.auto_login_blocked}
        if self.auto_attempts.get(today, 0) >= 6 and not force:
            return {"ok": False, "error": "Ajker auto-login limit (6) sesh. Admin theke manual korun."}
        self.auto_attempts[today] = self.auto_attempts.get(today, 0) + 1
        self.last_auto_try = time.time()
        if force:
            self.auto_login_blocked = ""
        res = self.login_step1(MSTOCK_CLIENT_CODE, MSTOCK_PASSWORD)
        if not res.get("ok"):
            err = res.get("error", "")
            if re.search(r"invalid (user|username|password)|attempts remaining|locked|blocked", err, re.I):
                self.auto_login_blocked = f"Auto-login PAUSED (password/clientcode vul?): {err[:150]}"
            self._set_diag(f"Auto-login step1: {err}")
            return res
        res2 = self.verify_otp_step2(totp_now(MSTOCK_TOTP_SECRET), res.get("refreshToken", ""), mode="totp")
        if res2.get("ok"):
            self.stats["autoLogins"] += 1
        else:
            self._set_diag(f"Auto-login TOTP: {res2.get('error')}")
        return res2

    def activate_token(self, token_str: str, source: str = "manual") -> Dict[str, Any]:
        clean_tok = sanitize_token(token_str)
        if not clean_tok:
            return {"ok": False, "error": "Token khali."}
        state, msg = self.validate_token(clean_tok)
        if state == "invalid":
            self._set_diag(f"Token rejected: {msg}")
            return {"ok": False, "error": msg + " — notun Daily token/OTP login korun."}
        save_settings({"mstockAccessToken": clean_tok, "mstockTokenDate": now_ist().strftime("%Y-%m-%d %I:%M %p")})
        self.token_invalid = False
        self.mode_label = "CONNECTING m.STOCK..."
        self.last_error = ""
        threading.Thread(target=self.bootstrap, daemon=True).start()
        note = "" if state == "valid" else f" (warning: {msg})"
        return {"ok": True, "message": "m.Stock Token verified & Live Stream started!" + note}

    def bootstrap(self):
        with self._bootstrap_lock:
            self.last_boot_try = time.time()
            ok, token = self.has_token()
            if not ok:
                self.connected = False
                self.mode_label = "STANDBY (SET MSTOCK TOKEN)"
                self._set_diag("Missing MSTOCK_API_KEY or token." if not get_api_key() else "Token nei - Admin theke login/token din.")
                if DEMO_FALLBACK_ENABLED:
                    self._seed_demo_fallback()
                return False
            state, msg = self.validate_token(token)
            if state == "invalid":
                self.connected = False
                self.token_invalid = True
                self.mode_label = "TOKEN EXPIRED / RE-LOGIN NEEDED"
                self._set_diag(msg)
                return False
            try:
                self._resolve_all_tokens(token)
                self._seed_historical_candles(token)
                self.connected = True
                self.boot_date = now_ist().strftime("%Y-%m-%d")
                self.mode_label = "mSTOCK LIVE STREAM"
                self._start_websocket(token)
                self._start_rest_quote_poller()
                return True
            except Exception as e:
                self.connected = False
                self._set_diag(f"Bootstrap fail: {e}")
                self.mode_label = "RETRYING m.STOCK..."
                return False

    def start_watchdog(self):
        if self.watchdog_running:
            return
        self.watchdog_running = True
        def loop():
            while True:
                try:
                    time.sleep(20)
                    now = time.time()
                    ok, _ = self.has_token()
                    today = now_ist().strftime("%Y-%m-%d")
                    s = load_settings()
                    tdate = str(s.get("mstockTokenDate", ""))[:10]
                    stale_day = bool(tdate) and tdate != today
                    need_login = (not ok) or self.token_invalid or stale_day
                    if need_login and self.auto_login_possible():
                        gap = 90 if self.auto_attempts.get(today, 0) < 3 else 600
                        if now - self.last_auto_try > gap:
                            self.auto_login()
                        continue
                    if ok and not self.token_invalid:
                        if (not self.connected and now - self.last_boot_try > 60) or \
                           (self.connected and self.boot_date and self.boot_date != today and now - self.last_boot_try > 60):
                            threading.Thread(target=self.bootstrap, daemon=True).start()
                except Exception as e:
                    logger.warning(f"watchdog err: {e}")
        threading.Thread(target=loop, daemon=True).start()

    def get_diag(self) -> Dict[str, Any]:
        with self.lock:
            nb = len(self.bars_5m.get("NIFTY", []))
            nt = self.live_ticks.get("NIFTY", {}).get("ts", 0)
            tk = len(self.tokens)
        return {
            "wsConnected": self.ws_connected, "wsTicks": self.stats["wsTicks"],
            "restOk": self.stats["restOk"], "restFail": self.stats["restFail"],
            "histOk": self.stats["histOk"], "histFail": self.stats["histFail"],
            "niftyBars5m": nb, "instruments": tk,
            "niftyTickAgeSec": round(time.time() - nt, 1) if nt else None,
            "autoLoginReady": self.auto_login_possible(), "autoLoginBlocked": self.auto_login_blocked,
            "autoLogins": self.stats["autoLogins"], "tokenInvalid": self.token_invalid,
            "lotSize": self.lot_size, "autoFiiOk": fii_cache.auto_ok
        }

    def _wanted_equities(self) -> List[str]:
        settings = load_settings()
        wanted = [s.strip().upper().replace(".NS", "") for s in settings["intradayTickers"].split(",") if s.strip()][:10]
        for must in list(HEAVYWEIGHT_WEIGHTS.keys()) + ["NIFTYBEES"]:
            if must not in wanted:
                wanted.append(must)
        return wanted

    def _load_scrip_master(self, token: str, wanted_eq: List[str]) -> List[Dict[str, Any]]:
        today = now_ist().strftime("%Y-%m-%d")
        sig = ",".join(sorted(wanted_eq))
        if os.path.exists(SCRIP_CACHE_FILE):
            try:
                with open(SCRIP_CACHE_FILE, "r", encoding="utf-8") as f:
                    c = json.load(f)
                if isinstance(c, dict) and c.get("date") == today and c.get("sig") == sig and c.get("rows"):
                    return c["rows"]
            except Exception:
                pass
        r = requests.get(f"{MSTOCK_BASE}/openapi/typeb/instruments/OpenAPIScripMaster",
                         headers=self._headers(token), timeout=90)
        if r.status_code != 200:
            self._set_diag(f"ScripMaster HTTP {r.status_code}: {(r.text or '')[:160]}")
            r.raise_for_status()
        raw_rows: List[Dict[str, Any]] = []
        try:
            j = r.json()
            raw_rows = j if isinstance(j, list) else (j.get("data") if isinstance(j, dict) and isinstance(j.get("data"), list) else [])
        except Exception:
            raw_rows = list(csv.DictReader(io.StringIO(r.text)))
        if not raw_rows:
            raise RuntimeError("ScripMaster empty")
        today_d = now_ist().date()
        keep: List[Dict[str, Any]] = []
        for row in raw_rows:
            n = norm_scrip(row)
            if not n:
                continue
            ex, inst = n["exch"], n["inst"]
            if ex == "NSE" and "IDX" in inst:
                keep.append(n)
            elif ex == "NSE" and inst in ("EQ", "") and n["tsym"].upper().endswith("-EQ"):
                if n["tsym"].upper()[:-3] in wanted_eq:
                    keep.append(n)
            elif ex == "NFO" and (inst.startswith("OPTIDX") or inst.startswith("FUTIDX")) and (n["a"] == "NIFTY" or n["b"] == "NIFTY"):
                exp = self._parse_expiry(n["expiry"])
                if exp and exp >= today_d:
                    keep.append(n)
        del raw_rows
        try:
            with open(SCRIP_CACHE_FILE, "w", encoding="utf-8") as f:
                json.dump({"date": today, "sig": sig, "rows": keep}, f)
        except Exception:
            pass
        return keep

    @staticmethod
    def _parse_expiry(s: str):
        s = (s or "").strip()
        for fmt in ("%d%b%Y", "%Y-%m-%d", "%d-%b-%Y", "%d%b%y", "%d-%m-%Y"):
            try:
                return datetime.strptime(s, fmt).date()
            except Exception:
                pass
        return None

    def _resolve_all_tokens(self, token: str):
        wanted_eq = self._wanted_equities()
        rows = self._load_scrip_master(token, wanted_eq)
        tokens: Dict[str, Dict[str, Any]] = {
            "NIFTY": {"token": "99926000", "exch": "NSE", "exchType": 1, "symbol": "Nifty 50", "name": "Nifty 50 Spot"},
            "BANKNIFTY": {"token": "99926009", "exch": "NSE", "exchType": 1, "symbol": "Nifty Bank", "name": "Bank Nifty"},
            "INDIAVIX": {"token": "99919000", "exch": "NSE", "exchType": 1, "symbol": "India VIX", "name": "India VIX"},
        }
        idx_names = {"NIFTY": ("NIFTY 50", "NIFTY"), "BANKNIFTY": ("NIFTY BANK", "BANKNIFTY"), "INDIAVIX": ("INDIA VIX",)}
        futs, opts, lots = [], [], []
        for n in rows:
            ex, inst = n["exch"], n["inst"]
            if ex == "NSE" and "IDX" in inst:
                for key, names in idx_names.items():
                    if n["a"] in names or n["b"] in names:
                        tokens[key] = {"token": n["token"], "exch": "NSE", "exchType": 1, "symbol": n["tsym"], "name": tokens[key]["name"]}
            elif ex == "NSE" and n["tsym"].upper().endswith("-EQ"):
                base = n["tsym"].upper()[:-3]
                if base in wanted_eq:
                    tokens[base] = {"token": n["token"], "exch": "NSE", "exchType": 1, "symbol": n["tsym"], "name": STOCK_NAMES.get(base, base)}
            elif ex == "NFO":
                exp = self._parse_expiry(n["expiry"])
                if not exp:
                    continue
                if inst.startswith("FUT"):
                    futs.append((exp, n["token"], n["tsym"]))
                elif inst.startswith("OPT"):
                    try:
                        raw = float(n["strike"] or 0)
                    except Exception:
                        raw = 0
                    strike = int(round(raw / 100.0)) if raw >= 100000 else int(round(raw))
                    ot = "CE" if n["tsym"].upper().endswith("CE") else ("PE" if n["tsym"].upper().endswith("PE") else "")
                    if ot and strike > 0:
                        opts.append((exp, strike, ot, n["token"], n["tsym"]))
                        try:
                            lots.append(int(float(n["lot"])))
                        except Exception:
                            pass
        if futs:
            futs.sort(key=lambda x: x[0])
            tokens["NIFTY_FUT"] = {"token": futs[0][1], "exch": "NFO", "exchType": 2, "symbol": futs[0][2], "name": "Nifty Futures"}
        if lots:
            self.lot_size = max(set(lots), key=lots.count)
        with self.lock:
            self.tokens = tokens
            self.opt_pool = sorted(opts, key=lambda x: (x[0], x[1]))
            self.option_chain_meta = {}
            self._rebuild_token_map()
        q = self._fetch_rest_quotes(token, {"NSE": [tokens["NIFTY"]["token"]]})
        if tokens["NIFTY"]["token"] not in q:
            for alt in ("26000", "99926000"):
                q = self._fetch_rest_quotes(token, {"NSE": [alt]})
                if alt in q:
                    with self.lock:
                        self.tokens["NIFTY"]["token"] = alt
                        self._rebuild_token_map()
                    break
        spot = q.get(self.tokens["NIFTY"]["token"], {}).get("ltp", 0.0)
        if spot > 0:
            self._assign_option_tokens(spot, token)

    def _rebuild_token_map(self):
        self.token_to_key = {v["token"]: k for k, v in self.tokens.items()}

    def _assign_option_tokens(self, spot: float, token: str = ""):
        if spot <= 0 or not self.opt_pool:
            return
        atm = int(round(spot / 50.0) * 50)
        with self.lock:
            if self.option_chain_meta.get("atm") == atm:
                return
            nearest = self.opt_pool[0][0]
            want = {"CE_ITM": (atm - 50, "CE"), "CE_ATM": (atm, "CE"), "PE_ITM": (atm + 50, "PE"), "PE_ATM": (atm, "PE")}
            for k in list(want.keys()):
                self.tokens.pop(k, None)
                self.live_ticks.pop(k, None)
            new_tokens = []
            for exp, st, ot, tk, sym in self.opt_pool:
                if exp != nearest:
                    continue
                for okey, (tst, tot) in want.items():
                    if st == tst and ot == tot:
                        self.tokens[okey] = {"token": tk, "exch": "NFO", "exchType": 2, "symbol": sym,
                                             "strike": st, "optType": ot, "expiry": exp.strftime("%d %b")}
                        new_tokens.append(tk)
            self.option_chain_meta = {"atm": atm, "expiry": nearest.strftime("%d %b")}
            self.expiry_date = nearest
            self._rebuild_token_map()
        if new_tokens:
            self._ws_subscribe(2, new_tokens)
            if token:
                qm = self._fetch_rest_quotes(token, {"NFO": new_tokens})
                now_ts = time.time()
                with self.lock:
                    for t_str, qv in qm.items():
                        k = self.token_to_key.get(t_str)
                        if k:
                            self.live_ticks[k] = {"ltp": qv["ltp"], "vol": qv.get("vol", 0), "oi": qv.get("oi", 0), "ts": now_ts}

    def _fetch_rest_quotes(self, token: str, exch_tokens: Dict[str, List[str]]) -> Dict[str, Dict[str, Any]]:
        out: Dict[str, Dict[str, Any]] = {}
        jobs = []
        for ex, toks in exch_tokens.items():
            for i in range(0, len(toks), 25):
                jobs.append({ex: toks[i:i + 25]})
        for chunk in jobs:
            try:
                url = f"{MSTOCK_BASE}/openapi/typeb/instruments/quote"
                r = self._data_call(url, token, {"mode": "OHLC", "exchangeTokens": chunk}, timeout=7)
                if r.status_code == 429:
                    time.sleep(1.5); self.stats["restFail"] += 1; continue
                j = self._safe_json(r)
                if r.status_code != 200:
                    self.stats["restFail"] += 1; continue
                d = j.get("data")
                fetched = d.get("fetched") if isinstance(d, dict) else (d if isinstance(d, list) else [])
                if not fetched:
                    self.stats["restFail"] += 1; continue
                self.stats["restOk"] += 1
                for item in fetched:
                    if not isinstance(item, dict):
                        continue
                    tok = str(item.get("symbolToken") or item.get("token") or "")
                    def f(*ks):
                        for k in ks:
                            try:
                                v = float(item.get(k))
                                if v:
                                    return v
                            except Exception:
                                pass
                        return 0.0
                    ltp = f("ltp", "lastTradedPrice", "last_price")
                    if tok and ltp > 0:
                        out[tok] = {
                            "ltp": round2(ltp), "open": round2(f("open") or ltp), "high": round2(f("high") or ltp),
                            "low": round2(f("low") or ltp), "close": round2(f("close", "closedPrice")),
                            "vol": f("tradeVolume", "volume"), "oi": f("opnInterest", "openInterest")
                        }
            except Exception as e:
                self.stats["restFail"] += 1
                self._set_diag(f"Quote err: {e}")
        return out

    def _seed_historical_candles(self, token: str):
        end_dt = now_ist()
        start_5m = end_dt - timedelta(days=5)
        start_1m = end_dt - timedelta(days=2)
        url = f"{MSTOCK_BASE}/openapi/typeb/instruments/historical"
        with self.lock:
            token_items = [(k, dict(v)) for k, v in self.tokens.items()]
        def fetch(info, interval, frm):
            payload = {"exchange": info["exch"], "symboltoken": info["token"], "interval": interval,
                       "fromdate": frm.strftime("%Y-%m-%d 09:15"), "todate": end_dt.strftime("%Y-%m-%d %H:%M")}
            r = self._data_call(url, token, payload, timeout=12)
            if r.status_code == 429:
                time.sleep(2)
                r = self._data_call(url, token, payload, timeout=12)
            j = self._safe_json(r)
            if r.status_code != 200:
                self.stats["histFail"] += 1; return []
            bars = self._parse_candles(self._extract_candle_rows(j))
            bars.sort(key=lambda b: b["t"])
            if bars:
                self.stats["histOk"] += 1
            else:
                self.stats["histFail"] += 1
            return bars
        for key, info in token_items:
            if key.startswith(("CE_", "PE_")) or key == "INDIAVIX":
                continue
            try:
                bars = fetch(info, "FIVE_MINUTE", start_5m)
                if bars:
                    with self.lock:
                        self.bars_5m[key] = bars[-260:]
                        self._derive_prev_close(key, bars[-260:])
                time.sleep(0.28)
            except Exception:
                pass
        try:
            bars1 = fetch(self.tokens["NIFTY"], "ONE_MINUTE", start_1m)
            if bars1:
                with self.lock:
                    self.bars_1m["NIFTY"] = bars1[-200:]
        except Exception:
            pass
        with self.lock:
            req2: Dict[str, List[str]] = {}
            for k, v in self.tokens.items():
                req2.setdefault(v["exch"], []).append(v["token"])
        q2 = self._fetch_rest_quotes(token, req2)
        now_ts = time.time()
        with self.lock:
            for t_str, qv in q2.items():
                k = self.token_to_key.get(t_str)
                if not k:
                    continue
                if qv.get("close", 0) > 0:
                    self.prev_close[k] = qv["close"]
                self.live_ticks[k] = {"ltp": qv["ltp"], "vol": qv.get("vol", 0), "oi": qv.get("oi", 0), "ts": now_ts}

    def _stop_websocket(self):
        self.ws_gen += 1
        try:
            if self.ws_app:
                self.ws_app.close()
        except Exception:
            pass
        self.ws_connected = False

    def _ws_subscribe(self, exch_type: int, toks: List[str]):
        try:
            app = self.ws_app
            if app and self.ws_connected and toks:
                app.send(json.dumps({"correlationID": "np_dyn", "action": 1,
                                     "params": {"mode": 3, "tokenList": [{"exchangeType": exch_type, "tokens": toks}]}}))
        except Exception:
            pass

    def _start_websocket(self, token: str):
        if not WS_LIB_OK:
            return
        self._stop_websocket()
        gen = self.ws_gen
        api_key = get_api_key()
        def run_ws():
            self.ws_running = True
            attempt = 0
            try:
                while gen == self.ws_gen:
                    ok, cur_tok = self.has_token()
                    if not ok:
                        break
                    base = MSTOCK_WS_URLS[attempt % len(MSTOCK_WS_URLS)]
                    started = time.time()
                    try:
                        ws_url = f"{base}?API_KEY={api_key}&ACCESS_TOKEN={cur_tok}"
                        def on_open(ws):
                            self.ws_connected = True
                            ws.send(f"LOGIN:{cur_tok}")
                            with self.lock:
                                nse = [v["token"] for v in self.tokens.values() if v["exchType"] == 1]
                                nfo = [v["token"] for v in self.tokens.values() if v["exchType"] == 2]
                            tl = []
                            if nse: tl.append({"exchangeType": 1, "tokens": nse})
                            if nfo: tl.append({"exchangeType": 2, "tokens": nfo})
                            ws.send(json.dumps({"correlationID": "np_v110", "action": 1, "params": {"mode": 3, "tokenList": tl}}))
                        def on_message(ws, message):
                            if isinstance(message, (bytes, bytearray)):
                                self._parse_mstock_binary(bytes(message))
                        def on_error(ws, err):
                            self._set_diag(f"WS err: {err}")
                        def on_close(ws, code, msg):
                            self.ws_connected = False
                        self.ws_app = websocket_client.WebSocketApp(ws_url, on_open=on_open, on_message=on_message,
                                                                    on_error=on_error, on_close=on_close)
                        self.ws_app.run_forever(ping_interval=25, ping_timeout=10)
                    except Exception as e:
                        self._set_diag(f"WS thread err: {e}")
                    self.ws_connected = False
                    if time.time() - started < 8:
                        attempt += 1
                    for _ in range(10):
                        if gen != self.ws_gen:
                            break
                        time.sleep(0.5)
            finally:
                self.ws_running = False
        threading.Thread(target=run_ws, daemon=True).start()

    @staticmethod
    def _split_packets(buf: bytes) -> List[bytes]:
        n = len(buf)
        if n < 51:
            return []
        for end in ("<", ">"):
            try:
                cnt = struct.unpack(end + "H", buf[0:2])[0]
                size = struct.unpack(end + "H", buf[2:4])[0]
            except Exception:
                continue
            if 0 < cnt <= 600 and size >= 51 and 4 + size <= n:
                if 4 + cnt * size == n:
                    return [buf[4 + i * size: 4 + (i + 1) * size] for i in range(cnt)]
                if cnt == 1:
                    return [buf[4:4 + size]]
        if buf[0] in (1, 2, 3) and buf[1] in (1, 2, 3, 4, 13):
            return [buf]
        return [buf[4:]] if n > 55 else []

    def _parse_mstock_binary(self, buf: bytes):
        try:
            for pkt in self._split_packets(buf):
                self._handle_packet(pkt)
        except Exception:
            pass

    def _handle_packet(self, p: bytes):
        if len(p) < 51:
            return
        tok_raw = p[2:27].split(b"\x00")[0].decode("ascii", errors="ignore").strip()
        with self.lock:
            key = self.token_to_key.get(tok_raw)
            if not key:
                return
            raw = struct.unpack("<q", p[43:51])[0]
            if raw <= 0:
                return
            div = self.ws_div.get(key)
            if div is None:
                ref = self.live_ticks.get(key, {}).get("ltp", 0.0) or (self.bars_5m.get(key) or [{}])[-1].get("c", 0.0)
                div = 100.0
                if ref and ref > 0:
                    div = min((1.0, 10.0, 100.0, 1000.0), key=lambda d: abs(math.log((raw / d) / ref)))
                    self.ws_div[key] = div
            ltp = round2(raw / div)
            vol = struct.unpack("<q", p[67:75])[0] if len(p) >= 75 else 0
            close_p = round2(struct.unpack("<q", p[115:123])[0] / div) if len(p) >= 123 else 0.0
            oi = float(struct.unpack("<q", p[131:139])[0]) if len(p) >= 139 else 0.0
            now_ts = time.time()
            self.last_ws_tick_ts = now_ts
            self.stats["wsTicks"] += 1
            if close_p > 0:
                self.prev_close[key] = close_p
            self.live_ticks[key] = {"ltp": ltp, "vol": vol, "oi": oi, "ts": now_ts}
            self._update_live_candles(key, ltp, float(vol))

    def _poll_index_history(self, key: str, token: str):
        """If an index is not served by quote API, read its latest 1-minute candle instead."""
        info = self.tokens.get(key)
        if not info:
            return
        last = self.index_hist_poll.get(key, 0)
        if time.time() - last < (4 if key == "NIFTY" else 15):
            return
        self.index_hist_poll[key] = time.time()
        end_dt = now_ist()
        payload = {"exchange": info["exch"], "symboltoken": info["token"], "interval": "ONE_MINUTE",
                   "fromdate": (end_dt - timedelta(minutes=12)).strftime("%Y-%m-%d %H:%M"),
                   "todate": end_dt.strftime("%Y-%m-%d %H:%M")}
        r = self._data_call(f"{MSTOCK_BASE}/openapi/typeb/instruments/historical", token, payload, timeout=8)
        if r.status_code != 200:
            return
        bars = self._parse_candles(self._extract_candle_rows(self._safe_json(r)))
        if bars:
            bars.sort(key=lambda b: b["t"])
            with self.lock:
                ltp = bars[-1]["c"]
                self.live_ticks[key] = {"ltp": ltp, "vol": 0, "oi": 0, "ts": time.time()}
                self._update_live_candles(key, ltp, None)

    def _start_rest_quote_poller(self):
        if self.rest_poller_running:
            return
        self.rest_poller_running = True
        def poll_loop():
            idx_keys = ("NIFTY", "BANKNIFTY", "INDIAVIX")
            while True:
                sleep_s = 1.2
                try:
                    ok, tok = self.has_token()
                    if not ok or not self.connected or self.token_invalid:
                        time.sleep(3); continue
                    dt = now_ist()
                    mins = dt.hour * 60 + dt.minute
                    live_window = dt.weekday() < 5 and (9 * 60) <= mins <= (15 * 60 + 40)
                    sleep_s = 1.2 if live_window else 20.0
                    now_ts = time.time()
                    with self.lock:
                        items = list(self.tokens.items())
                        ticks = {k: v.get("ts", 0) for k, v in self.live_ticks.items()}
                    stale = [(k, v) for k, v in items if now_ts - ticks.get(k, 0) > (2.5 if live_window else 60)]
                    if stale:
                        req: Dict[str, List[str]] = {}
                        for k, v in stale:
                            req.setdefault(v["exch"], []).append(v["token"])
                        q_map = self._fetch_rest_quotes(tok, req)
                        with self.lock:
                            for t_str, qv in q_map.items():
                                k = self.token_to_key.get(t_str)
                                if not k: continue
                                if qv.get("close", 0) > 0: self.prev_close[k] = qv["close"]
                                self.live_ticks[k] = {"ltp": qv["ltp"], "vol": qv.get("vol", 0), "oi": qv.get("oi", 0), "ts": time.time()}
                                if live_window:
                                    self._update_live_candles(k, qv["ltp"], None)
                        if live_window:
                            got = set(q_map.keys())
                            for k, v in stale:
                                if k in idx_keys and v["token"] not in got:
                                    self._poll_index_history(k, tok)
                    spot = self.live_ticks.get("NIFTY", {}).get("ltp", 0.0)
                    cur_atm = self.option_chain_meta.get("atm", 0)
                    if spot > 0 and self.opt_pool and (not cur_atm or abs(spot - cur_atm) > 35):
                        self._assign_option_tokens(spot, tok)
                except Exception as e:
                    self._set_diag(f"Poller err: {e}")
                time.sleep(sleep_s)
        threading.Thread(target=poll_loop, daemon=True).start()

    def _update_live_candles(self, key: str, ltp: float, cum_vol: Optional[float] = None):
        dt = now_ist()
        mins = dt.hour * 60 + dt.minute
        if dt.weekday() >= 5 or mins < 9 * 60 + 15 or mins > 15 * 60 + 31:
            return
        day_str = dt.strftime("%Y-%m-%d")
        dvol = 0.0
        if cum_vol is not None:
            prev = self.cum_vol.get(key)
            if prev is not None and cum_vol >= prev:
                dvol = cum_vol - prev
            self.cum_vol[key] = cum_vol
        slot5 = dt.replace(minute=(dt.minute // 5) * 5, second=0, microsecond=0)
        hhmm5 = slot5.strftime("%H:%M")
        b5 = self.bars_5m.setdefault(key, [])
        if b5 and b5[-1]["day"] == day_str and b5[-1]["hhmm"] == hhmm5:
            b5[-1]["c"] = ltp
            b5[-1]["h"] = max(b5[-1]["h"], ltp)
            b5[-1]["l"] = min(b5[-1]["l"], ltp)
            b5[-1]["v"] = float(b5[-1].get("v", 0) or 0) + dvol
        else:
            b5.append({"t": int(slot5.timestamp() * 1000), "day": day_str, "hhmm": hhmm5,
                       "o": ltp, "h": ltp, "l": ltp, "c": ltp, "v": dvol})
            if len(b5) > 260: del b5[0]
        if key == "NIFTY":
            slot1 = dt.replace(second=0, microsecond=0)
            hhmm1 = slot1.strftime("%H:%M")
            b1 = self.bars_1m.setdefault("NIFTY", [])
            if b1 and b1[-1]["day"] == day_str and b1[-1]["hhmm"] == hhmm1:
                b1[-1]["c"] = ltp; b1[-1]["h"] = max(b1[-1]["h"], ltp); b1[-1]["l"] = min(b1[-1]["l"], ltp)
            else:
                b1.append({"t": int(slot1.timestamp() * 1000), "day": day_str, "hhmm": hhmm1,
                           "o": ltp, "h": ltp, "l": ltp, "c": ltp, "v": 0})
                if len(b1) > 220: del b1[0]

    def _set_diag(self, msg: str):
        if msg:
            self.last_error = str(msg)[:400]

    def has_token(self) -> Tuple[bool, str]:
        s = load_settings()
        tok = sanitize_token(s.get("mstockAccessToken") or ENV_MSTOCK_TOKEN)
        return (bool(get_api_key() and tok), tok)

    @staticmethod
    def _safe_json(resp: requests.Response) -> Dict[str, Any]:
        try:
            j = resp.json()
            return j if isinstance(j, dict) else {"raw": str(j)}
        except Exception:
            return {"raw": (resp.text or "").strip()[:300]}

    def _extract_candle_rows(self, j: Any) -> List[Any]:
        if isinstance(j, list): return j
        if isinstance(j, dict):
            d = j.get("data")
            if isinstance(d, list): return d
            if isinstance(d, dict):
                for k in ("candles", "rows", "history", "data"):
                    if isinstance(d.get(k), list): return d[k]
        return []

    def _parse_candles(self, rows: Any) -> List[Dict[str, Any]]:
        out = []
        if not isinstance(rows, list): return out
        for r in rows:
            try:
                if isinstance(r, dict):
                    dt = parse_dt_ist(r.get("timestamp") or r.get("time") or r.get("date") or r.get("datetime"))
                    o, h, l, c, v = [float(r.get(k, 0) or 0) for k in ("open", "high", "low", "close", "volume")]
                elif isinstance(r, (list, tuple)) and len(r) >= 5:
                    dt = parse_dt_ist(r[0])
                    o, h, l, c = float(r[1] or 0), float(r[2] or 0), float(r[3] or 0), float(r[4] or 0)
                    v = float(r[5] or 0) if len(r) > 5 else 0.0
                else:
                    continue
                if not dt or c <= 0: continue
                o = o or c; h = max(h, o, c); l = min(l, o, c) if l > 0 else min(o, c)
                out.append({"t": int(dt.timestamp() * 1000), "day": dt.strftime("%Y-%m-%d"),
                            "hhmm": dt.strftime("%H:%M"), "o": o, "h": h, "l": l, "c": c, "v": v})
            except Exception:
                continue
        return out

    def _derive_prev_close(self, key: str, bars: List[Dict[str, Any]]):
        if not bars: return
        last_day = bars[-1]["day"]
        prev_bars = [b for b in bars if b["day"] != last_day]
        if prev_bars:
            pday = prev_bars[-1]["day"]
            self.prev_close[key] = [b for b in prev_bars if b["day"] == pday][-1]["c"]
        else:
            self.prev_close[key] = bars[0]["o"]

    def _seed_demo_fallback(self):
        if not DEMO_FALLBACK_ENABLED: return
        dt = now_ist()
        day_str, prev_day = dt.strftime("%Y-%m-%d"), (dt - timedelta(days=1)).strftime("%Y-%m-%d")
        base_n = 25950.0
        b5, b1 = [], []
        for i in range(60):
            ts5 = dt - timedelta(minutes=(60 - i) * 5)
            d_k = prev_day if i < 25 else day_str
            p = base_n + ((i - 30) * 1.1)
            b5.append({"t": int(ts5.timestamp() * 1000), "day": d_k, "hhmm": ts5.strftime("%H:%M"),
                       "o": round2(p - 5), "h": round2(p + 8), "l": round2(p - 8), "c": round2(p), "v": 145000})
        for j in range(40):
            ts1 = dt - timedelta(minutes=(40 - j))
            p = b5[-1]["c"] + ((j - 20) * 0.35)
            b1.append({"t": int(ts1.timestamp() * 1000), "day": day_str, "hhmm": ts1.strftime("%H:%M"),
                       "o": round2(p - 2), "h": round2(p + 4), "l": round2(p - 4), "c": round2(p), "v": 32000})
        with self.lock:
            self.prev_close["NIFTY"] = 25890.0
            self.bars_5m["NIFTY"] = b5
            self.bars_1m["NIFTY"] = b1

    def _pub(self, settings: Dict[str, Any]) -> Dict[str, Any]:
        d = public_settings(settings)
        if self.lot_size > 0:
            d["niftyLotSize"] = self.lot_size
        return d

    def build_snapshot(self) -> Dict[str, Any]:
        settings = load_settings()
        tok_ok, _ = self.has_token()
        cur_dt = now_ist()
        mkt_open = is_market_open_ist(cur_dt)
        macro = macro_cache.get()
        fii_data = fii_cache.get(settings)

        with self.lock:
            n_bars_5m = [dict(b) for b in self.bars_5m.get("NIFTY", [])]
            n_bars_1m = [dict(b) for b in self.bars_1m.get("NIFTY", [])]
            fut_bars = [dict(b) for b in self.bars_5m.get("NIFTY_FUT", [])]
            bees_bars = [dict(b) for b in self.bars_5m.get("NIFTYBEES", [])]
            bank_bars = [dict(b) for b in self.bars_5m.get("BANKNIFTY", [])]
            ticks_copy = {k: dict(v) for k, v in self.live_ticks.items()}
            prev_close_copy = dict(self.prev_close)
            bars_5m_copy = {k: [dict(b) for b in v] for k, v in self.bars_5m.items()}

        if not n_bars_5m:
            return {
                "ok": True, "version": "11.2", "brokerSource": "m.Stock Trading API (Type B)",
                "engineMode": "STANDBY (SET MSTOCK TOKEN)" if not tok_ok else self.mode_label,
                "brokerConnected": False, "tokenActive": tok_ok, "marketOpen": mkt_open,
                "lastError": self.last_error or "Waiting for NIFTY 5m bars...",
                "diag": self.get_diag(), "serverTime": ist_str(), "settings": self._pub(settings),
                "nifty": {"price": 0.0, "chg": 0.0, "pct": 0.0, "ema9_5m": 0.0, "rsi5m": 50.0, "dir1m": "FLAT", "dir5m": "FLAT", "dir15m": "FLAT", "tripleSync": "NONE"},
                "sr": {"nearestSup": 0.0, "distToSup": 0.0, "nearestRes": 0.0, "distToRes": 0.0, "cprType": "STANDBY"},
                "consolidation": {"state": "FORMING", "boxHigh": 0.0, "boxLow": 0.0, "boxRange": 0.0, "tight": False, "label": "Waiting for live feed..."},
                "bees": {"price": 0.0, "vwap": 0.0, "above": False, "volRatio": 0.0, "volSurge": False},
                "futures": {"vwap": 0.0, "above": False, "volRatio": 0.0, "basis": 0.0},
                "bankNifty": {"price": 0.0, "pct": 0.0, "dir": "FLAT"},
                "vix": {"price": 0.0}, "pcr": 1.0,
                "fiiDii": dict(fii_data, bias="NEUTRAL"),
                "macro": macro, "macroScore": {"bull": 0, "bear": 0, "bias": "NEUTRAL"},
                "signal": {"side": "WAIT", "action": "STANDBY — ACTIVATE m.STOCK TOKEN", "biasColor": "AMBER",
                           "locked": True, "lockReason": "STANDBY",
                           "callProb": 0, "putProb": 0, "activeProb": 0, "isBullDom": True,
                           "zoneStatus": "WAITING FOR LIVE FEED", "advanceTrigger": 0.0, "entryZone": "--",
                           "spotSl": 0.0, "slPts": 0.0, "trailSl": 0.0, "spotT1": 0.0, "spotT2": 0.0,
                           "strikeName": "--", "optLtp": 0.0, "optOi": 0, "optSl": 0.0, "optSlPts": 0.0, "optT1": 0.0, "optT2": 0.0},
                "heavyweights": {"bullCount": 0, "bearCount": 0, "list": []},
                "stocks": []
            }

        spot = n_bars_5m[-1]["c"]
        _nt = ticks_copy.get("NIFTY")
        if _nt and _nt.get("ltp", 0) > 0 and (not mkt_open or time.time() - _nt.get("ts", 0) < 30):
            spot = round2(_nt["ltp"])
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
        st_15m = calc_supertrend(bars_15m, 10, 3.0)

        if n_bars_1m:
            c1 = [b["c"] for b in n_bars_1m]
            ema5_1m = round2(ema_series(c1, 5)[-1])
            ema13_1m = round2(ema_series(c1, 13)[-1])
            last1 = n_bars_1m[-1]
            dcr_1m = round(((last1["c"] - last1["l"]) / max(0.01, last1["h"] - last1["l"])) * 100)
            dir_1m = "BULL" if (spot > ema5_1m and ema5_1m >= ema13_1m and dcr_1m >= 52) else (
                "BEAR" if (spot < ema5_1m and ema5_1m <= ema13_1m and dcr_1m <= 48) else "FLAT"
            )
        else:
            ema5_1m, dir_1m = ema9_5m, "FLAT"

        dir_5m = "BULL" if (spot > ema9_5m and ema9_5m >= ema21_5m) else ("BEAR" if (spot < ema9_5m and ema9_5m <= ema21_5m) else "FLAT")
        dir_15m = "BULL" if (spot > ema21_15m and st_15m == "BULL") else ("BEAR" if (spot < ema21_15m and st_15m == "BEAR") else "FLAT")
        triple_sync = "BULL" if (dir_1m == "BULL" and dir_5m == "BULL" and dir_15m == "BULL") else (
            "BEAR" if (dir_1m == "BEAR" and dir_5m == "BEAR" and dir_15m == "BEAR") else "MIXED"
        )

        sr = detect_sr_zones(n_bars_5m, bars_15m, prev_c)
        zone_pts = float(settings.get("srZonePts", 24))
        consol = detect_consolidation_breakout(n_bars_5m, spot, atr_5m, sr, zone_pts, settings)
        at_support = sr["distToSup"] <= zone_pts
        at_resistance = sr["distToRes"] <= zone_pts

        fut_vwap = calc_session_vwap(fut_bars if fut_bars else n_bars_5m)
        fut_ltp = ticks_copy.get("NIFTY_FUT", {}).get("ltp", 0.0) or (fut_bars[-1]["c"] if fut_bars else spot)
        fut_basis = round2(fut_ltp - spot)
        bees_vwap = calc_session_vwap(bees_bars)
        bees_price = bees_bars[-1]["c"] if bees_bars else 0.0

        bank_price = bank_bars[-1]["c"] if bank_bars else 0.0
        bank_pc = prev_close_copy.get("BANKNIFTY", bank_price)
        bank_pct = round2(((bank_price - bank_pc) / bank_pc) * 100.0) if bank_pc else 0.0
        bank_dir = "BULL" if bank_pct >= 0.15 else ("BEAR" if bank_pct <= -0.15 else "FLAT")

        # Live Option PCR from ATM+ITM OI
        ce_oi = (ticks_copy.get("CE_ATM", {}).get("oi", 0) or 0) + (ticks_copy.get("CE_ITM", {}).get("oi", 0) or 0)
        pe_oi = (ticks_copy.get("PE_ATM", {}).get("oi", 0) or 0) + (ticks_copy.get("PE_ITM", {}).get("oi", 0) or 0)
        pcr = round2(pe_oi / ce_oi) if ce_oi > 0 else 1.0

        hw_list, bull_wt, bear_wt, tot_wt, b_cnt, s_cnt = [], 0.0, 0.0, 0.0, 0, 0
        for hsym, hwt in HEAVYWEIGHT_WEIGHTS.items():
            hb = bars_5m_copy.get(hsym, [])
            if not hb: continue
            hp = hb[-1]["c"]
            hpc = prev_close_copy.get(hsym, hp)
            hpct = round2(((hp - hpc) / hpc) * 100.0) if hpc else 0.0
            hst = "BULL" if hpct >= 0.15 else ("BEAR" if hpct <= -0.15 else "FLAT")
            tot_wt += hwt
            if hst == "BULL": bull_wt += hwt; b_cnt += 1
            elif hst == "BEAR": bear_wt += hwt; s_cnt += 1
            hw_list.append({"sym": hsym, "name": STOCK_NAMES.get(hsym, hsym), "wt": hwt, "price": hp, "pct": hpct, "status": hst})
        hw_ratio = ((bull_wt - bear_wt) / tot_wt) if tot_wt > 0 else 0.0

        fii_unset = (fii_data.get("source") == "MANUAL_ADMIN" and not any(
            float(fii_data.get(k, 0) or 0) for k in ("fiiCashCr", "diiCashCr", "fiiIndexFutCr")))
        fii_net = float(fii_data["fiiCashCr"]) + float(fii_data["fiiIndexFutCr"])
        dii_net = float(fii_data["diiCashCr"])
        inst_net = fii_net + (dii_net * 0.5)
        vix_p = ticks_copy.get("INDIAVIX", {}).get("ltp", 0.0)
        macro_an = macro_analysis(macro, settings)

        # ==================== v11.2 SCORING ENGINE ====================
        bull_pts, bear_pts = 0.0, 0.0

        # A. 1m + 5m + 15m TRIPLE-TREND SYNC (Max 24 pts)
        if triple_sync == "BULL":
            bull_pts += 24
        elif triple_sync == "BEAR":
            bear_pts += 24
        else:
            if dir_15m == "BULL": bull_pts += 8
            elif dir_15m == "BEAR": bear_pts += 8
            if dir_5m == "BULL": bull_pts += 8
            elif dir_5m == "BEAR": bear_pts += 8
            if dir_1m == "BULL": bull_pts += 4
            elif dir_1m == "BEAR": bear_pts += 4

        # B. 5-MIN CONSOLIDATION BREAKOUT / RETEST (Max 18 pts) - candle-close confirmed
        if consol["state"] == "BREAKOUT_UP":
            bull_pts += 18 if consol["nearSR"] else 14
        elif consol["state"] == "BREAKDOWN_DN":
            bear_pts += 18 if consol["nearSR"] else 14
        elif at_support and (dir_1m == "BULL" or dcr_5m >= 58):
            bull_pts += 6
        elif at_resistance and (dir_1m == "BEAR" or dcr_5m <= 42):
            bear_pts += 6

        # C. VWAP + VOLUME + HEAVYWEIGHTS + BANKNIFTY (+ PCR only when real OI present)
        if fut_vwap["above"] and bees_vwap["above"]:
            bull_pts += 8 + (4 if (bees_vwap["volSurge"] or fut_vwap["volSurge"]) else 0)
        elif (not fut_vwap["above"]) and (not bees_vwap["above"]):
            bear_pts += 8 + (4 if (bees_vwap["volSurge"] or fut_vwap["volSurge"]) else 0)
        if hw_ratio > 0.15: bull_pts += 4
        elif hw_ratio < -0.15: bear_pts += 4
        if bank_dir == "BULL": bull_pts += 3
        elif bank_dir == "BEAR": bear_pts += 3
        pcr_real = ce_oi > 0 and pe_oi > 0
        if pcr_real:
            if pcr >= 1.2: bull_pts += 2
            elif pcr <= 0.8: bear_pts += 2

        # D. FII / DII (Max 12 pts) - skipped (neutral) when no real data is available
        if not fii_unset:
            if inst_net >= 700: bull_pts += 12
            elif inst_net >= 150: bull_pts += 7
            elif inst_net <= -700: bear_pts += 12
            elif inst_net <= -150: bear_pts += 7
            else:
                bull_pts += 3; bear_pts += 3

        # E. GLOBAL MACRO (Gold, DXY, INR, Crude, US10Y, US/Asia/Europe) - only LIVE-fetched data counts
        m_net = macro_an["net"]
        m_bull = max(0.0, m_net)
        m_bear = max(0.0, -m_net)
        bull_pts += m_bull
        bear_pts += m_bear
        macro_bias = macro_an["bias"]

        call_prob = int(clamp(round(bull_pts), 0, 100))
        put_prob = int(clamp(round(bear_pts), 0, 100))
        is_bull_dom = call_prob >= put_prob
        active_prob = call_prob if is_bull_dom else put_prob
        prob_spread = abs(call_prob - put_prob)
        min_pct = int(settings.get("entryMinPct", 62))
        strong_pct = int(settings.get("strongMinPct", 75))

        # ---------------- PLANNER: modes, time/expiry/VIX context ----------------
        entry_mode = str(settings.get("entryMode", "BREAKOUT")).upper()
        mins_now = cur_dt.hour * 60 + cur_dt.minute
        expiry_day = bool(self.expiry_date and self.expiry_date == cur_dt.date())
        vix_hi = vix_p > 0 and vix_p >= float(settings.get("vixMax", 22))
        eff_min_pct = min_pct + (4 if vix_hi else 0) + (4 if expiry_day else 0)
        try:
            _h, _m = str(settings.get("expiryCutoff", "14:30")).split(":")
            expiry_cut_min = int(_h) * 60 + int(_m)
        except Exception:
            expiry_cut_min = 14 * 60 + 30
        guard = journal.today_guard()
        open_trade = next((t for t in journal.trades if t["status"] == "OPEN"), None)
        mtf_mode = str(settings.get("mtfAlign", "ALL")).upper()

        def mtf_ok(side):
            want = "BULL" if side == "CALL" else "BEAR"
            opp = "BEAR" if side == "CALL" else "BULL"
            if mtf_mode == "ALL":
                return dir_1m == want and dir_5m == want and dir_15m == want
            if mtf_mode == "BALANCED":
                return dir_5m == want and dir_15m == want and dir_1m != opp
            return True

        def run_gates(side):
            """returns first blocking message ('' = all clear) for a NEW entry on `side`."""
            if mins_now < 9 * 60 + 15 + int(settings.get("noTradeOpenMin", 15)):
                return "WAIT — OPENING VOLATILITY (first %d min)" % int(settings.get("noTradeOpenMin", 15))
            if mins_now >= 15 * 60 + 30 - int(settings.get("noTradeCloseMin", 20)):
                return "NO NEW ENTRY — MARKET CLOSING"
            if expiry_day and mins_now >= expiry_cut_min:
                return "EXPIRY DAY — NO NEW ENTRY AFTER " + str(settings.get("expiryCutoff", "14:30"))
            same_open = bool(open_trade and open_trade["side"] == side)
            if not same_open:
                if guard["consecLoss"] >= int(settings.get("maxConsecLoss", 3)):
                    return "STOP — %d LOSSES IN A ROW TODAY" % guard["consecLoss"]
                if guard["signalsToday"] >= int(settings.get("maxSignalsPerDay", 4)):
                    return "DAILY LIMIT — %d SIGNALS DONE, STOP" % guard["signalsToday"]
            if not mtf_ok(side):
                return "WAIT — 1m/5m/15m SAME TREND NOY (%s/%s/%s)" % (dir_1m, dir_5m, dir_15m)
            if side == "CALL" and rsi_5m >= float(settings.get("rsiOverbought", 72)):
                return "WAIT — RSI %.0f OVERBOUGHT (chase risk)" % rsi_5m
            if side == "PUT" and rsi_5m <= float(settings.get("rsiOversold", 28)):
                return "WAIT — RSI %.0f OVERSOLD (bounce risk)" % rsi_5m
            # only STRUCTURAL levels ahead of price (prev-day high/low, CPR, ORB) - the day's own swing high/low
            # is just the breakout candle itself and must not block a fresh breakout
            if side == "CALL":
                ahead = [x for x in (sr["pdh"], sr["cprTc"], sr["orbHigh"]) if x > spot]
                if ahead and min(ahead) - spot <= zone_pts * 0.5:
                    return "WAIT — CALL INTO RESISTANCE %s (%.0f pts)" % (min(ahead), min(ahead) - spot)
            if side == "PUT":
                ahead = [x for x in (sr["pdl"], sr["cprBc"], sr["orbLow"]) if x < spot]
                if ahead and spot - max(ahead) <= zone_pts * 0.5:
                    return "WAIT — PUT INTO SUPPORT %s (%.0f pts)" % (max(ahead), spot - max(ahead))
            if settings.get("macroConflictBlock", True) and macro_an["strong"]:
                if (side == "CALL" and macro_an["bias"] == "BEARISH") or (side == "PUT" and macro_an["bias"] == "BULLISH"):
                    return "WAIT — GLOBAL BIAS %s, %s-er ulto" % (macro_an["bias"], side)
            li = self.last_issue
            if li.get("side") and li["side"] != side and (time.time() - li.get("ts", 0)) < 60 * int(settings.get("flipCooldownMin", 10)):
                return "WAIT — SIGNAL FLIP COOLDOWN"
            return ""

        # ---------------- candidate selection ----------------
        cand = None
        if entry_mode == "BREAKOUT":
            if consol["state"] == "BREAKOUT_UP": cand = "CALL"
            elif consol["state"] == "BREAKDOWN_DN": cand = "PUT"
        else:
            if active_prob >= eff_min_pct and prob_spread >= 12:
                cand = "CALL" if is_bull_dom else "PUT"
        cand_prob = call_prob if cand == "CALL" else put_prob

        sig_side, bias_color, locked, lock_reason, gate_msg = "WAIT", "AMBER", False, "", ""
        if entry_mode == "BREAKOUT" and cand is None:
            action_txt = "WAIT — " + (consol.get("waitMsg") or "NO CLEAN 5M RANGE YET")
        else:
            action_txt = f"WAIT — EDGE {active_prob}% (NEED {eff_min_pct}%+)"

        ov = settings.get("marketOverride")
        if not self.connected or not tok_ok:
            locked, lock_reason, action_txt = True, "STANDBY", "STANDBY — ACTIVATE m.STOCK TOKEN"
        elif ov == "WAIT_LOCK":
            locked, lock_reason, action_txt = True, "ADMIN_LOCK", "WAIT — ADMIN LOCKED"
        elif cand:
            if (cand == "CALL" and ov == "BEARISH_ONLY") or (cand == "PUT" and ov == "BULLISH_ONLY"):
                action_txt = "WAIT — ADMIN: SHUDHU %s SIDE ALLOWED" % ("PUT" if cand == "CALL" else "CALL")
            elif cand_prob < eff_min_pct:
                action_txt = f"WAIT — {consol['state'].replace('_', ' ')} {cand}, kintu score {cand_prob}% < {eff_min_pct}%"
            elif (call_prob - put_prob if cand == "CALL" else put_prob - call_prob) < 12:
                action_txt = f"WAIT — MIXED CUE (CALL {call_prob}% vs PUT {put_prob}%)"
            else:
                gate_msg = run_gates(cand)
                if gate_msg:
                    action_txt = gate_msg
                else:
                    sig_side = cand
                    bias_color = "GREEN" if cand == "CALL" else "RED"
                    tag = "BREAKOUT" if consol["rawState"].startswith("BREAKOUT") else "RETEST"
                    if entry_mode != "BREAKOUT":
                        tag = "5M SETUP"
                    if cand == "CALL":
                        action_txt = ("STRONG CALL (CE) — " if cand_prob >= strong_pct else "BUY CALL (CE) — ") + tag
                    else:
                        action_txt = ("STRONG PUT (PE) — " if cand_prob >= strong_pct else "BUY PUT (PE) — ") + tag

        tick_age = time.time() - ticks_copy.get("NIFTY", {}).get("ts", 0)
        if self.connected and tok_ok:
            if not mkt_open and not ALLOW_CLOSED_SIGNALS:
                locked, lock_reason, sig_side, bias_color = True, "MARKET_CLOSED", "WAIT", "AMBER"
                action_txt = "MARKET CLOSED — LIVE SIGNALS 9:15 AM-E"
            elif mkt_open and tick_age > 20:
                locked, lock_reason, sig_side, bias_color = True, "FEED_DELAYED", "WAIT", "AMBER"
                action_txt = "WAIT — LIVE FEED DELAYED"

        # ---------------- Anti-flicker HOLD (2 min) - never beyond SL / closing / fake-break ----------------
        now_t = time.time()
        held = False
        if locked:
            self.nifty_sig_lock = {}
        elif sig_side == "WAIT" and self.nifty_sig_lock.get("side") in ("CALL", "PUT"):
            lk = self.nifty_sig_lock
            l_side = lk["side"]
            l_prob = call_prob if l_side == "CALL" else put_prob
            opp_prob = put_prob if l_side == "CALL" else call_prob
            hit_sl = lk.get("sl") and ((l_side == "CALL" and spot <= lk["sl"]) or (l_side == "PUT" and spot >= lk["sl"]))
            allowed = not ((l_side == "CALL" and ov == "BEARISH_ONLY") or (l_side == "PUT" and ov == "BULLISH_ONLY"))
            closing = mins_now >= 15 * 60 + 30 - int(settings.get("noTradeCloseMin", 20))
            fake = consol.get("rawState") == "FAKE"
            still_valid = allowed and not hit_sl and not closing and not fake and (opp_prob < eff_min_pct + 4) and (
                (now_t < lk.get("until", 0) and l_prob >= eff_min_pct - 7) or
                (l_prob >= eff_min_pct - 5 and l_prob > opp_prob + 5))
            if still_valid:
                held = True
                sig_side = l_side
                bias_color = lk["biasColor"]
                rem = max(0, int(lk.get("until", 0) - now_t))
                action_txt = lk["action"] + (f" [LOCKED {rem}s]" if rem > 0 else " [HOLD]")
                is_bull_dom = (l_side == "CALL")
                active_prob = l_prob
            else:
                self.nifty_sig_lock = {}

        # ---------------- TRADE PLAN (computed AFTER final side => never mismatched) ----------------
        plan_bull = (sig_side == "CALL") if sig_side in ("CALL", "PUT") else ((cand == "CALL") if cand else is_bull_dom)
        if sig_side == "WAIT":
            active_prob = call_prob if plan_bull else put_prob
        elif not held:
            active_prob = cand_prob
        max_sl = float(settings.get("maxSlPts", 45))
        min_sl = float(settings.get("minSlPts", 16))
        rr1, rr2 = float(settings.get("rrTarget1", 1.5)), float(settings.get("rrTarget2", 2.5))
        bo_dir_ok = consol.get("confirmed") and consol.get("dir") == ("UP" if plan_bull else "DOWN")
        sl_pts = round2(clamp(atr_5m * float(settings.get("slAtrMult", 1.35)), min_sl, max_sl))
        if plan_bull:
            if bo_dir_ok:
                sl_d = clamp(spot - (consol["boxHigh"] - 0.5 * atr_5m), min_sl, max_sl)
                spot_sl = round2(spot - sl_d)
                adv_trigger = round2(consol["boxHigh"] + 2.0)
                zone_status = consol["text"]
            else:
                spot_sl = round2(min(spot - sl_pts, consol["boxLow"] - 4)) if consol["state"] == "CONSOLIDATING" else round2(spot - sl_pts)
                spot_sl = round2(max(spot - max_sl, spot_sl))
                adv_trigger = round2(consol["boxHigh"] + 2.0) if consol["state"] == "CONSOLIDATING" else round2(spot + 5)
                zone_status = consol["label"] if consol["state"] != "EXPANSION" else f"1m/5m/15m: {triple_sync} | Sup {sr['nearestSup']}"
            actual_sl = round2(spot - spot_sl)
            spot_t1, spot_t2 = round2(spot + actual_sl * rr1), round2(spot + actual_sl * rr2)
        else:
            if bo_dir_ok:
                sl_d = clamp((consol["boxLow"] + 0.5 * atr_5m) - spot, min_sl, max_sl)
                spot_sl = round2(spot + sl_d)
                adv_trigger = round2(consol["boxLow"] - 2.0)
                zone_status = consol["text"]
            else:
                spot_sl = round2(max(spot + sl_pts, consol["boxHigh"] + 4)) if consol["state"] == "CONSOLIDATING" else round2(spot + sl_pts)
                spot_sl = round2(min(spot + max_sl, spot_sl))
                adv_trigger = round2(consol["boxLow"] - 2.0) if consol["state"] == "CONSOLIDATING" else round2(spot - 5)
                zone_status = consol["label"] if consol["state"] != "EXPANSION" else f"1m/5m/15m: {triple_sync} | Res {sr['nearestRes']}"
            actual_sl = round2(spot_sl - spot)
            spot_t1, spot_t2 = round2(spot - actual_sl * rr1), round2(spot - actual_sl * rr2)

        atm = int(round(spot / 50.0) * 50)
        if plan_bull:
            opt_key = "CE_ITM" if "CE_ITM" in ticks_copy else "CE_ATM"
            strike_name = (f"{self.tokens[opt_key]['strike']} CE (1-ITM)" if opt_key in self.tokens else f"{atm - 50} CE (1-ITM)")
        else:
            opt_key = "PE_ITM" if "PE_ITM" in ticks_copy else "PE_ATM"
            strike_name = (f"{self.tokens[opt_key]['strike']} PE (1-ITM)" if opt_key in self.tokens else f"{atm + 50} PE (1-ITM)")
        opt_ltp = ticks_copy.get(opt_key, {}).get("ltp", 0.0)
        opt_oi = ticks_copy.get(opt_key, {}).get("oi", 0)
        opt_sl_pts = max(8.0, round2(actual_sl * 0.56))
        opt_sl = round2(max(5.0, opt_ltp - opt_sl_pts)) if opt_ltp > 0 else 0.0
        opt_t1 = round2(opt_ltp + opt_sl_pts * rr1) if opt_ltp > 0 else 0.0
        opt_t2 = round2(opt_ltp + opt_sl_pts * rr2) if opt_ltp > 0 else 0.0

        # ---------------- WHY / AGAINST (plain-language reasons) ----------------
        pro, con = [], []

        def add(bull_c, bear_c, tb, tr):
            if bull_c:
                (pro if plan_bull else con).append(tb)
            elif bear_c:
                (con if plan_bull else pro).append(tr)
        add(consol["state"] == "BREAKOUT_UP", consol["state"] == "BREAKDOWN_DN", "5m box breakout UP (" + consol.get("text", "") + ")", "5m box breakdown (" + consol.get("text", "") + ")")
        add(dir_1m == "BULL", dir_1m == "BEAR", "1m trend BULL", "1m trend BEAR")
        add(dir_5m == "BULL", dir_5m == "BEAR", "5m trend BULL", "5m trend BEAR")
        add(dir_15m == "BULL", dir_15m == "BEAR", "15m trend BULL", "15m trend BEAR")
        add(fut_vwap["above"] and bees_vwap["above"], (not fut_vwap["above"]) and (not bees_vwap["above"]), "Futures+BEES VWAP-er upore", "Futures+BEES VWAP-er niche")
        add(bees_vwap["volSurge"] or fut_vwap["volSurge"], False, "Volume surge", "")
        add(bank_dir == "BULL", bank_dir == "BEAR", "Bank Nifty shokto", "Bank Nifty durbol")
        add(hw_ratio > 0.15, hw_ratio < -0.15, "Heavyweight stock gulo shokto", "Heavyweight stock gulo durbol")
        if not fii_unset:
            add(inst_net >= 150, inst_net <= -150, f"FII/DII net +{int(inst_net)} Cr", f"FII/DII net {int(inst_net)} Cr")
        if macro_an["live"] > 0:
            add(macro_an["net"] >= 0.25 * macro_an["max"], macro_an["net"] <= -0.25 * macro_an["max"],
                f"Global bias BULLISH ({macro_an['net']:+.1f})", f"Global bias BEARISH ({macro_an['net']:+.1f})")
            for fct in macro_an["factors"]:
                if fct["stance"] in ("BULL", "BEAR"):
                    add(fct["stance"] == "BULL", fct["stance"] == "BEAR", fct["text"], fct["text"])
        if vix_hi:
            con.append(f"India VIX {vix_p:.1f} uchu - swing boro, qty komao")
        if expiry_day:
            con.append("Aaj EXPIRY - option tez uthe/pore, strict thakun")
        if fii_unset:
            con.append("FII/DII data nei (Admin-e dilei score-e dhorbe)")
        mtf_txt = {"1m": dir_1m, "5m": dir_5m, "15m": dir_15m, "aligned": triple_sync != "MIXED", "mode": mtf_mode}

        # day plan
        top = sorted([f for f in macro_an["factors"] if f["stance"] in ("BULL", "BEAR")], key=lambda f: -abs(f["effect"]))[:2]
        tone = ("Positive / gap-up tone" if macro_an["net"] >= 0.25 * macro_an["max"] else
                ("Negative / gap-down tone" if macro_an["net"] <= -0.25 * macro_an["max"] else "Flat / mixed tone")) if macro_an["live"] else "Global data ashe ni"
        day_plan = {"title": "Aajker Plan", "lines": [
            f"Global bias: {macro_an['bias']} ({macro_an['net']:+.1f}/{macro_an['max']:.0f}) — {tone}",
            ("Main karon: " + "; ".join(f["text"] for f in top)) if top else "Kono boro global driver nei",
            f"Prev close {prev_c} | Support {sr['nearestSup']} | Resistance {sr['nearestRes']}",
            (f"FII {fii_data['fiiCashCr']:+.0f} Cr, DII {fii_data['diiCashCr']:+.0f} Cr ({fii_data.get('dateLabel','')})" if not fii_unset else "FII/DII data nei (Admin-e din)"),
            "Entry niyom: 5m range bhenge close hole + 1m/5m/15m ek dik-e + global bias ulto na hole",
            "First %d min ar shesh %d min new entry nai" % (int(settings.get("noTradeOpenMin", 15)), int(settings.get("noTradeCloseMin", 20))),
        ] + ([f"VIX {vix_p:.1f} uchu — SL/qty satorko" ] if vix_hi else []) + (["Aaj expiry — %s-er por new entry nai" % settings.get("expiryCutoff", "14:30")] if expiry_day else [])}

        # ---------------- bookkeeping: issue time, hold lock, journal ----------------
        lot_now = int(self.lot_size or settings.get("niftyLotSize", 65))
        if sig_side in ("CALL", "PUT") and not locked:
            if sig_side != self._prev_side:
                self.last_issue = {"side": sig_side, "ts": now_t}
            if not held and self.nifty_sig_lock.get("side") != sig_side:
                self.nifty_sig_lock = {"side": sig_side, "biasColor": bias_color, "action": action_txt, "until": now_t + 120.0, "sl": spot_sl}
            elif not held:
                self.nifty_sig_lock["action"] = action_txt
        self._prev_side = sig_side
        journal.update(sig_side, spot, {
            "sl": spot_sl, "t1": spot_t1, "t2": spot_t2, "prob": active_prob, "strike": strike_name,
            "optRisk": opt_sl_pts, "lot": lot_now, "why": "; ".join(pro[:3])}, mkt_open)

        stock_locked = locked or bool(gate_msg)
        stocks_out = self._evaluate_stocks(settings, is_bull_dom if sig_side == "WAIT" else plan_bull, active_prob, bars_5m_copy, prev_close_copy, stock_locked, action_txt)

        return {
            "ok": True, "version": "11.2", "brokerSource": "m.Stock Trading API (Type B)",
            "engineMode": self.mode_label if tok_ok else "STANDBY (SET MSTOCK TOKEN)",
            "brokerConnected": bool(self.connected and tok_ok), "tokenActive": tok_ok,
            "marketOpen": mkt_open, "lastError": self.last_error, "diag": self.get_diag(),
            "serverTime": ist_str(), "settings": self._pub(settings),
            "nifty": {
                "price": spot, "chg": chg, "pct": pct, "ema9_5m": ema9_5m, "ema21_5m": ema21_5m,
                "rsi5m": rsi_5m, "atr5m": atr_5m, "dcr5m": dcr_5m, "ema21_15m": ema21_15m,
                "st15m": st_15m, "ema5_1m": ema5_1m, "dir1m": dir_1m, "dir5m": dir_5m,
                "dir15m": dir_15m, "tripleSync": triple_sync
            },
            "sr": sr, "consolidation": consol,
            "bees": {"price": bees_price, "vwap": bees_vwap["vwap"], "above": bees_vwap["above"], "volRatio": bees_vwap["volRatio"], "volSurge": bees_vwap["volSurge"]},
            "futures": {"vwap": fut_vwap["vwap"], "above": fut_vwap["above"], "volRatio": fut_vwap["volRatio"], "basis": fut_basis},
            "bankNifty": {"price": bank_price, "pct": bank_pct, "dir": bank_dir},
            "vix": {"price": vix_p}, "pcr": pcr, "pcrReal": pcr_real,
            "fiiDii": dict(fii_data, bias=("NOT SET" if fii_unset else ("BULLISH" if inst_net >= 150 else ("BEARISH" if inst_net <= -150 else "NEUTRAL")))),
            "macro": macro, "macroScore": {"bull": int(m_bull), "bear": int(m_bear), "bias": macro_bias},
            "macroAnalysis": macro_an, "dayPlan": day_plan,
            "signal": {
                "side": sig_side, "action": action_txt, "biasColor": bias_color,
                "locked": locked, "lockReason": lock_reason, "gate": gate_msg, "held": held,
                "callProb": call_prob, "putProb": put_prob, "activeProb": active_prob,
                "isBullDom": plan_bull, "zoneStatus": zone_status, "advanceTrigger": adv_trigger,
                "entryZone": f"{round2(spot - 5)} - {round2(spot + 5)}",
                "spotSl": spot_sl, "slPts": actual_sl, "trailSl": ema9_5m,
                "spotT1": spot_t1, "spotT2": spot_t2,
                "strikeName": strike_name, "optLtp": opt_ltp, "optOi": opt_oi,
                "optSl": opt_sl, "optSlPts": opt_sl_pts, "optT1": opt_t1, "optT2": opt_t2,
                "entryMode": entry_mode, "why": pro[:8], "against": con[:8], "mtf": mtf_txt,
                "guard": guard, "expiryDay": expiry_day
            },
            "journal": {k: v for k, v in journal.stats().items() if k in ("all", "today", "guard")},
            "heavyweights": {"bullCount": b_cnt, "bearCount": s_cnt, "list": hw_list},
            "stocks": stocks_out
        }

    def _evaluate_stocks(self, settings, nifty_bull, nifty_prob, bars_5m_map, prev_close_map, locked, lock_msg):
        wanted = [s.strip().upper().replace(".NS", "") for s in settings["intradayTickers"].split(",") if s.strip()][:10]
        min_pct = int(settings.get("stockMinPct", 62))
        max_sl_pct = float(settings.get("stockMaxSlPct", 1.15))
        rr1, rr2 = float(settings.get("rrTarget1", 1.5)), float(settings.get("rrTarget2", 2.5))
        out = []
        for sym in wanted:
            sb = bars_5m_map.get(sym, [])
            if len(sb) < 15: continue
            lp = sb[-1]["c"]
            pc = prev_close_map.get(sym, lp)
            pct = round2(((lp - pc) / pc) * 100.0) if pc else 0.0
            closes = [b["c"] for b in sb]
            e9, e21 = round2(ema_series(closes, 9)[-1]), round2(ema_series(closes, 21)[-1])
            rsi = calc_rsi(closes, 14)
            atr = max(round2(lp * 0.002), calc_atr(sb, 14))
            vw = calc_session_vwap(sb)
            b15 = resample_bars(sb, 3)
            c15_s = [b["c"] for b in b15]
            e21_15 = round2(ema_series(c15_s, 21)[-1]) if c15_s else e21
            st15_s = calc_supertrend(b15, 10, 3.0) if len(b15) >= 14 else "NEUTRAL"
            sr = detect_sr_zones(sb, b15, pc)
            dcr = round(((sb[-1]["c"] - sb[-1]["l"]) / max(0.01, sb[-1]["h"] - sb[-1]["l"])) * 100)
            b_pts, s_pts = 0.0, 0.0
            if lp > e9 and e9 >= e21: b_pts += 22
            elif lp < e9 and e9 <= e21: s_pts += 22
            if lp > e21_15 and st15_s != "BEAR": b_pts += 10
            elif lp < e21_15 and st15_s != "BULL": s_pts += 10
            if vw["above"]: b_pts += 16 + (10 if vw["volSurge"] else 0)
            else: s_pts += 16 + (10 if vw["volSurge"] else 0)
            if dcr >= 60: b_pts += 10
            elif dcr <= 40: s_pts += 10
            if 55 <= rsi <= 76: b_pts += 10
            elif 24 <= rsi <= 45: s_pts += 10
            if sr["distToSup"] <= lp * 0.004: b_pts += 10
            elif sr["distToRes"] <= lp * 0.004: s_pts += 10
            if nifty_prob >= 58:
                if nifty_bull: b_pts += 12
                else: s_pts += 12
            c_prob, p_prob = int(clamp(round(b_pts), 0, 100)), int(clamp(round(s_pts), 0, 100))
            is_buy = c_prob >= p_prob
            prob = c_prob if is_buy else p_prob
            s_spread = abs(c_prob - p_prob)
            side, act = "WAIT", f"WAIT ({prob}%)"
            now_st = time.time()
            if locked:
                act = lock_msg
                self.stock_sig_locks.pop(sym, None)
            elif prob >= min_pct and s_spread >= 14:
                if is_buy and settings.get("marketOverride") != "BEARISH_ONLY":
                    side, act = "BUY", "STRONG BUY" if prob >= 75 else "BUY (LONG)"
                elif (not is_buy) and settings.get("marketOverride") != "BULLISH_ONLY":
                    side, act = "SELL", "STRONG SELL" if prob >= 75 else "SELL (SHORT)"

            # Anti-Flicker 2-Min Signal Lock + 5% Hysteresis per Stock
            if not locked:
                if side in ("BUY", "SELL"):
                    pl = self.stock_sig_locks.get(sym, {})
                    if pl.get("side") != side:
                        self.stock_sig_locks[sym] = {"side": side, "act": act, "until": now_st + 120.0}
                    else:
                        pl["act"] = act
                else:
                    pl = self.stock_sig_locks.get(sym)
                    if pl and pl.get("side") in ("BUY", "SELL"):
                        ls = pl["side"]
                        lp_prob = c_prob if ls == "BUY" else p_prob
                        op_prob = p_prob if ls == "BUY" else c_prob
                        ov_ok = (ls == "BUY" and settings.get("marketOverride") != "BEARISH_ONLY") or (
                            ls == "SELL" and settings.get("marketOverride") != "BULLISH_ONLY"
                        )
                        if ov_ok and (op_prob < min_pct + 4) and (
                            (now_st < pl.get("until", 0) and lp_prob >= min_pct - 7) or
                            (lp_prob >= min_pct - 5 and lp_prob > op_prob + 6)
                        ):
                            side = ls
                            rem = max(0, int(pl.get("until", 0) - now_st))
                            act = pl["act"] + (f" [LOCKED {rem}s]" if rem > 0 else " [HOLD]")
                            is_buy = (ls == "BUY")
                            prob = lp_prob
                        else:
                            self.stock_sig_locks.pop(sym, None)
            sl_dist = round2(clamp(atr * 1.35, lp * 0.003, lp * (max_sl_pct / 100.0)))
            if is_buy:
                adv_trig = round2(lp * 1.001); sl = round2(lp - sl_dist); t1 = round2(lp + sl_dist * rr1); t2 = round2(lp + sl_dist * rr2)
            else:
                adv_trig = round2(lp * 0.999); sl = round2(lp + sl_dist); t1 = round2(lp - sl_dist * rr1); t2 = round2(lp - sl_dist * rr2)
            out.append({
                "sym": sym, "name": STOCK_NAMES.get(sym, sym), "price": lp, "pct": pct,
                "side": side, "action": act, "isBuy": is_buy, "prob": prob, "locked": locked,
                "advanceTrigger": adv_trig, "entryZone": f"{round2(lp * 0.999)} - {round2(lp * 1.001)}",
                "stopLoss": sl, "slPct": round2((sl_dist / lp) * 100.0), "riskPerShare": max(0.5, sl_dist),
                "target1": t1, "target2": t2, "vwap": vw["vwap"], "aboveVwap": vw["above"],
                "volRatio": vw["volRatio"], "nearestSup": sr["nearestSup"], "nearestRes": sr["nearestRes"],
                "niftySynced": (side == "BUY" and nifty_bull) or (side == "SELL" and not nifty_bull)
            })
        out.sort(key=lambda x: (1 if x["side"] != "WAIT" else 0, x["prob"]), reverse=True)
        return out


engine = MStockLiveEngine()
app = FastAPI(title="NiftyPulse AI Pro v11.2 m.Stock Trading API Backend")
app.add_middleware(CORSMiddleware, allow_origins=["*"], allow_credentials=False, allow_methods=["*"], allow_headers=["*"])


class ConnectionManager:
    def __init__(self): self.active: List[WebSocket] = []
    async def connect(self, ws: WebSocket): await ws.accept(); self.active.append(ws)
    def disconnect(self, ws: WebSocket):
        if ws in self.active: self.active.remove(ws)
    async def broadcast(self, payload: str):
        dead = []
        for ws in list(self.active):
            try: await ws.send_text(payload)
            except Exception: dead.append(ws)
        for d in dead: self.disconnect(d)


ws_manager = ConnectionManager()


async def live_broadcast_loop():
    while True:
        try:
            if ws_manager.active:
                snap = await asyncio.to_thread(engine.build_snapshot)
                await ws_manager.broadcast(json.dumps(snap))
        except Exception as e:
            logger.error(f"Broadcast error: {e}")
        await asyncio.sleep(1.0)


@app.on_event("startup")
async def on_startup():
    macro_cache.get()
    threading.Thread(target=engine.bootstrap, daemon=True).start()
    engine.start_watchdog()
    asyncio.create_task(live_broadcast_loop())


_pin_fail: Dict[str, List[float]] = {}


def pin_ok(pin: str, request: Request) -> bool:
    ip = (request.headers.get("x-forwarded-for", "").split(",")[0].strip() or (request.client.host if request.client else "?"))
    now = time.time()
    fails = [t for t in _pin_fail.get(ip, []) if now - t < 600]
    _pin_fail[ip] = fails
    if len(fails) >= 10: return False
    if str(pin or "").strip() == str(load_settings().get("adminPin", "")).strip(): return True
    fails.append(now)
    return False


def deny() -> JSONResponse:
    return JSONResponse(status_code=403, content={"ok": False, "error": "Invalid Admin PIN"})


@app.get("/")
@app.get("/health")
def health():
    tok_ok, _ = engine.has_token()
    return {
        "ok": True, "version": "11.2", "broker": "m.Stock Trading API",
        "mode": engine.mode_label if tok_ok else "STANDBY (SET MSTOCK TOKEN)",
        "brokerConnected": bool(engine.connected and tok_ok), "tokenActive": tok_ok,
        "lastError": engine.last_error, "diag": engine.get_diag(), "serverTime": ist_str()
    }


@app.get("/api/verify_code")
def verify_code(code: str = ""):
    s = load_settings()
    valid = [c.strip().upper() for c in str(s.get("activationCodes", "")).split(",") if c.strip()]
    ok = code.strip().upper() in valid
    return {"ok": ok, "message": "NiftyPulse v11.0 Activated" if ok else "Invalid Activation Code", "settings": engine._pub(s) if ok else None}


@app.get("/api/live")
def api_live():
    s = load_settings()
    if s.get("maintenanceMode"):
        return {"ok": True, "maintenance": True, "maintenanceMsg": s.get("maintenanceMsg"), "settings": public_settings(s)}
    return engine.build_snapshot()


@app.get("/api/admin_get")
def admin_get(request: Request, pin: str = ""):
    if not pin_ok(pin, request): return deny()
    s = load_settings()
    raw_tok = sanitize_token(s.get("mstockAccessToken", "")) or ENV_MSTOCK_TOKEN
    tok_ok = bool(get_api_key() and raw_tok)
    s_out = {k: v for k, v in s.items() if k != "mstockAccessToken"}
    return {
        "ok": True, "serverTime": ist_str(), "mode": engine.mode_label if tok_ok else "STANDBY (SET MSTOCK TOKEN)",
        "brokerConnected": bool(engine.connected and tok_ok), "tokenActive": tok_ok, "lastError": engine.last_error,
        "hasApiKey": bool(get_api_key()), "maskedToken": (raw_tok[:10] + "...") if len(raw_tok) > 10 else raw_tok,
        "tokenDate": s.get("mstockTokenDate", ""), "autoLoginReady": engine.auto_login_possible(),
        "autoLoginBlocked": engine.auto_login_blocked, "diag": engine.get_diag(), "settings": s_out
    }


@app.post("/api/admin_save")
async def admin_save(request: Request):
    body = await request.json()
    if not pin_ok(str(body.get("pin", "")), request): return deny()
    incoming = dict(body.get("settings", {}) or {})
    incoming.pop("mstockAccessToken", None); incoming.pop("mstockTokenDate", None)
    old = load_settings()
    updated = save_settings(incoming)
    if old.get("intradayTickers") != updated.get("intradayTickers") and engine.has_token()[0]:
        threading.Thread(target=engine.bootstrap, daemon=True).start()
    return {"ok": True, "message": "v11.0 Settings Saved!", "settings": {k: v for k, v in updated.items() if k != "mstockAccessToken"}}


@app.post("/api/admin_mstock_login")
async def admin_mstock_login(request: Request):
    body = await request.json()
    if not pin_ok(str(body.get("pin", "")), request): return deny()
    return await asyncio.to_thread(engine.login_step1, body.get("clientCode") or MSTOCK_CLIENT_CODE, body.get("password") or MSTOCK_PASSWORD)


@app.post("/api/admin_mstock_otp")
async def admin_mstock_otp(request: Request):
    body = await request.json()
    if not pin_ok(str(body.get("pin", "")), request): return deny()
    return await asyncio.to_thread(engine.verify_otp_step2, body.get("otp", ""), body.get("refreshToken", ""))


@app.post("/api/admin_mstock_autologin")
async def admin_mstock_autologin(request: Request):
    body = await request.json()
    if not pin_ok(str(body.get("pin", "")), request): return deny()
    return await asyncio.to_thread(engine.auto_login, True)


@app.post("/api/admin_mstock_token")
async def admin_mstock_token(request: Request):
    body = await request.json()
    if not pin_ok(str(body.get("pin", "")), request): return deny()
    tok = sanitize_token(body.get("accessToken", ""))
    if not tok: return JSONResponse(status_code=400, content={"ok": False, "error": "Access Token cannot be empty"})
    res = await asyncio.to_thread(engine.activate_token, tok)
    return res if res.get("ok") else JSONResponse(status_code=400, content=res)


@app.get("/api/journal")
def api_journal():
    return {"ok": True, "serverTime": ist_str(), **journal.stats()}


@app.post("/api/admin_journal_reset")
async def admin_journal_reset(request: Request):
    body = await request.json()
    if not pin_ok(str(body.get("pin", "")), request):
        return deny()
    journal.reset()
    return {"ok": True, "message": "Journal reset hoyeche"}


@app.websocket("/ws")
async def websocket_endpoint(ws: WebSocket):
    await ws_manager.connect(ws)
    try:
        while True: await ws.receive_text()
    except (WebSocketDisconnect, Exception):
        ws_manager.disconnect(ws)
