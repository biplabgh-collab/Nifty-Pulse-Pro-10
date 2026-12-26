"""
================================================================================
EquityPulse Auto Pro v3.6 Pro — NIFTY-Only + 15 Intraday Stocks + Dynamic Top-2 Stock ATM Options
================================================================================
Merged Best-of-All Release (v11.2 + v2.4 + v2.5 + Price-Action Math Engine):
  1. SECURITY & REAL-MONEY ORDER SAFETY:
     - ENV-only ADMIN_PIN, TRADE_PIN (>=6), ACTIVATION_CODES (>=8); constant-time compare.
     - Brute-force IP lockout (5 fails / 15m), header auth (X-App-Code, X-Admin-Pin).
     - LIVE_TRADING_ENABLED master ENV switch (default false), HARD_MAX_LOTS/CAPITAL.
     - Marketable LIMIT entry/exit, partial-fill detection, SL retry + auto-flatten,
       SL re-sync, exit-failure keeps trade OPEN (no fake close), broker reconciliation,
       persistent PostgreSQL settings + kill-switch, consecutive-loss circuit breaker.
  2. MULTI-INDEX DATA & LOW-MEMORY FIXES:
     - 4-Index Alt-Token probe (NIFTY, SENSEX, BANKNIFTY, MIDCPNIFTY), HTTP 429 retry,
       dict+list candle parser, historical fallback poller, 30s missing-index re-seed,
       low-RAM ScripMaster filter + daily disk cache + gc.collect() (Render Free safe).
     - Full Chrome headers for NSE Auto FII/DII + live 5m candle builder + trendDots.
  3. 6 MATHEMATICAL PRICE-ACTION LOGICS (Toggleable via usePriceActionMath):
     - Market Structure (5-bar Fractal Swings: BOS / CHoCH, HH/HL vs LH/LL).
     - Candle Anatomy, Wick Rejection & CLV Displacement Math.
     - Liquidity Sweep / Stop-Hunt Trap Veto (PDH/PDL/ORB/Swings).
     - Volatility Squeeze (NR compression) + 3-Candle FVG Zone Math.
     - Effort vs Result (VSA Volume Absorption Veto).
     - Room-to-Target Structural Space Math (CPR / PDH-PDL / ORB / Swing S&R).
  4. ANTI-FAKE-SIGNAL & 2026 m.STOCK REALISM:
     - Equity FAKE/LATE/CHOP & macroConflictBlock, 10m flip cooldown, 15s signal hold,
       1-minute resampled Option EMA9 Theta filter, Index Session TWAP fix, India VIX gate.
     - Accurate 2026 charges: default flat Rs 10/executed order (configurable), 0.15%
       Options STT, NSE Equity/Option Txn, Stamp, SEBI, 18% GST, optional T1 partial split.
================================================================================
"""

import os
import re
import io
import gc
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
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from typing import Dict, List, Optional, Any, Tuple

import requests
from fastapi import FastAPI, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import JSONResponse, PlainTextResponse

try:
    import psycopg2
    PG_LIB_OK = True
except Exception:
    psycopg2 = None
    PG_LIB_OK = False

DATABASE_URL = (os.getenv("DATABASE_URL") or "").strip()
if DATABASE_URL and not DATABASE_URL.lower().startswith(("postgres://", "postgresql://")):
    DATABASE_URL = ""  # Ignore invalid non-Postgres DATABASE_URL safely; use LOCAL_JSON

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger("EquityPulseV30")

IST = timezone(timedelta(hours=5, minutes=30))
SIM_FEED = os.getenv("SIM_FEED", "false").strip().lower() in ("1", "true", "yes")   # fake-price simulator (no broker needed)
SIM_SPEED = float(os.getenv("SIM_SPEED", "12") or 12)                                  # sim seconds per real second
if SIM_FEED:
    import tempfile
    DATABASE_URL = ""                                   # simulation never touches the real DB / real trade history
    os.environ["EP_DATA_DIR"] = tempfile.mkdtemp(prefix="ep_sim_")
DATA_DIR = os.getenv("EP_DATA_DIR", ".").strip() or "."
os.makedirs(DATA_DIR, exist_ok=True)

SETTINGS_FILE = os.path.join(DATA_DIR, "ep_v30_settings.json")
TRADES_FILE = os.path.join(DATA_DIR, "ep_v30_trades.json")
SCRIP_CACHE_FILE = os.path.join(DATA_DIR, "ep_scripmaster_cache.json")

MSTOCK_BASE = "https://api.mstock.trade"
PLANNER_VIEW_ONLY = os.getenv("PLANNER_VIEW_ONLY", "true").strip().lower() in ("1", "true", "yes")
LIVE_TRADING_ENABLED = os.getenv("LIVE_TRADING_ENABLED", "false").strip().lower() in ("1", "true", "yes")
HARD_MAX_LOTS = int(os.getenv("HARD_MAX_LOTS", "5") or 5)
HARD_MAX_CAPITAL = float(os.getenv("HARD_MAX_CAPITAL", "200000") or 200000)
if SIM_FEED or PLANNER_VIEW_ONLY:
    LIVE_TRADING_ENABLED = False                # View-Only Planner / simulation can NEVER place real broker orders
ALLOWED_ORIGINS = [o.strip() for o in os.getenv("ALLOWED_ORIGINS", "*").split(",") if o.strip()] or ["*"]
_CLOCK: List[Optional[datetime]] = [None]  # Backtest clock injection (None = live IST)
ALLOW_CLOSED_SIGNALS = os.getenv("ALLOW_CLOSED_SIGNALS", "false").strip().lower() in ("1", "true", "yes")
ENABLE_OPTION_MTF_ENV = os.getenv("ENABLE_OPTION_MTF", "").strip().lower()   # ""=use setting(True), "false"=force OFF
OPTION_OPEN_WAIT_MIN_ENV = os.getenv("OPTION_OPEN_WAIT_MIN", "").strip()     # ""=default 15 (9:30 AM), "10"=9:25 AM strict early mode
ENABLE_STOCK_OPTIONS_ENV = os.getenv("ENABLE_STOCK_OPTIONS", "").strip().lower()  # ""=setting(True), "false"=force OFF


def get_api_key() -> str:
    return (os.getenv("MSTOCK_API_KEY") or "").strip()


MSTOCK_CLIENT_CODE = os.getenv("MSTOCK_CLIENT_CODE", "").strip()
MSTOCK_PASSWORD = os.getenv("MSTOCK_PASSWORD", "").strip()
ENV_MSTOCK_TOKEN = os.getenv("MSTOCK_ACCESS_TOKEN", "").strip()
MSTOCK_TOTP_SECRET = re.sub(r"\s+", "", os.getenv("MSTOCK_TOTP_SECRET", "")).upper()

INDEX_SPECS = {
    "NIFTY": {
        "label": "Nifty 50", "spotExch": "NSE", "optExch": "NFO", "step": 50,
        "defaultLot": 65, "defaultSpotTok": "99926000", "altSpotToks": ("99926000", "26000"),
        "names": ("NIFTY 50", "NIFTY"), "optUnder": ("NIFTY",), "expType": "WEEKLY_TUE"
    }
}

DEFAULT_SETTINGS = {
    "appTitle": "NiftyPulse Planner Pro v3.7",
    "adminPin": os.getenv("ADMIN_PIN", ""),
    "tradePin": os.getenv("TRADE_PIN", ""),
    "activationCodes": os.getenv("ACTIVATION_CODES", ""),
    "killSwitched": False,
    "mstockAccessToken": ENV_MSTOCK_TOKEN,
    "mstockTokenDate": "",
    # Equity Intraday Settings
    "intradayTickers": os.getenv("INTRADAY_TICKERS", "").strip() or "RELIANCE,HDFCBANK,BAJFINANCE,INFY,MARUTI,JINDALSTEL,LT,ADANIENERGYSOL,CGPOWER,MCX,BEL,POLYCAB,RVNL,DLF,SUNPHARMA",
    "stockMinPct": 62,
    "autoMinPct": 72,
    "stockMaxSlPct": 1.15,
    "tradeCapital": 25000.0,
    "leverage": 5,
    "marginBufferPct": 0.88,
    "riskPerTradePct": 1.5,
    # Multi-Index Option Scalper Settings
    "optionCapital": 25000.0,
    "optionRiskPct": 2.0,
    "optionMaxLots": 2,
    "optMinPct": 65,
    "optAutoMinPct": 72,
    "optQuickBeMult": 0.80,
    "optFastT1Mult": 1.25,
    "optPeakTrailMult": 0.60,
    "optQuickBePts": 12.0,
    "optFastT1Pts": 20.0,
    "optPeakTrailPts": 9.0,
    "optThetaStopMin": 20,
    "primeTimeOnly": True,
    "skipZeroDte": True,
    "enableSensex": False,
    "optionTradeIndices": "NIFTY",
    "indexPaGroupCap": 30,
    "optSlCooldownMin": 45,
    "optionDailyMaxLossRs": 1500.0,
    "oiWallBufferPct": 0.30,
    "useOiOverlay": True,
    "enableEquityProfitLock": False,   # v3.4: default OFF - A/B test showed PF 1.82 -> 1.05 (wins capped ~0.1-0.18% vs full SL losses)
    "lowVixNeedsFut": True,            # v3.4: VIX<14 => option needs matching futures buildup (set False if it blocks everything)
    "oiMinChgPct": 1.5,                # v3.4: CE/PE OI-change veto only if change >= this % of total OI
    "enableOptionMtfTrigger": True,    # v3.5: Smart Futures-Aligned Option MTF (Opp Breakdown + 1m VWAP + FUT-aligned Low-Vol Pullback)
    "optionMtfPullbackBoost": 8,       # v3.5: +8 pts ONLY when 1m low-vol pullback AND Futures buildup align
    "optionOpenWaitMin": 15,           # v3.5: Default 15 (9:30 AM); set 10 for strict 9:25 AM option window
    # v3.6 Dynamic Stock ATM Option Engine (Admin 15 F&O Stocks, Fixed 1 Lot, Separate Book)
    "enableStockOptions": True,
    "demoAutoStockOption": True,
    "stockOptMinPct": 65,
    "stockOptAutoMinPct": 72,
    "stockOptFixedLots": 1,
    "stockOptCapital": 100000.0,
    "maxOpenStockOption": 2,
    "maxStockOptionTradesPerDay": 5,
    "stockOptSlCooldownMin": 45,
    "stockOptDailyMaxLossRs": 3500.0,
    "stockOptMaxSlPerDay": 2,
    "stockOptMaxSpreadPct": 1.5,
    "stockOptRollDte": 3,
    "onePerSector": True,
    # Price-Action Math & Anti-Fake-Signal Controls
    "usePriceActionMath": True,
    "chopFilter": False,          # v3.2 OPTIONAL: block entries in choppy markets (ER filter). Default OFF: it hurt on trending test data - A/B it on REAL data first
    "erBars": 20,
    "minEfficiencyRatio": 0.25,
    "paGroupCap": 38,             # v3.2 Pro: caps correlated PA points while allowing 0-vol Nifty (22+12+38=72) to trigger cleanly
    "liveProofGate": True,        # v3.2: LIVE AUTO stays blocked until DEMO shows a real track record
    "proofMinTrades": 30, "proofMinDays": 10, "proofMinPF": 1.2,
    "minRoomRatio": 1.20,
    "maxWickReject": 0.45,
    "signalHoldSec": 15,
    "flipCooldownMin": 10,
    "enablePartialT1": True,
    # Shared Technical & Risk Settings
    "slAtrMult": 1.35,
    "rrTarget1": 1.5,
    "rrTarget2": 2.5,
    "consolBars": 8,
    "consolMaxAtr": 2.8,
    "breakFreshBars": 4,
    "macroMaxPts": 14,
    "macroConflictBlock": True,
    "noTradeOpenMin": 15,
    "noTradeCloseMin": 20,
    "squareOffTime": "15:15",
    "vixMax": 22.0,
    "rsiOversold": 28.0,
    "rsiOverbought": 72.0,
    # Daily Safety Guards
    "dailyMaxLossRs": 1500.0,
    "maxEquityTradesPerDay": 4,
    "maxOptionTradesPerDay": 3,
    "maxOpenEquity": 2,
    "maxOpenOption": 1,
    "demoAutoEquity": True,
    "demoAutoOption": True,
    "allowBuy": True,
    "allowSell": True,
    # FII / DII
    "fiiCashCr": 0.0,
    "diiCashCr": 0.0,
    "fiiIndexFutCr": 0.0,
    "fiiDateLabel": "Not set",
    "autoFiiEnabled": True,
    "marketOverride": "AUTO",
    "eventBannerText": "",
    # Execution, Charges (m.Stock 2026 flat Rs 10/executed order) & Slippage
    "entryBufferEqPct": 0.15,
    "entryBufferOptPct": 1.5,
    "slLimitBufEqPct": 0.30,
    "slLimitBufOptPct": 3.0,
    "brokeragePerOrder": 10.0,
    "demoSlipEqPct": 0.03,
    "demoSlipOptPts": 1.0,
    "maxConsecLosses": 3,
    "staleTickSec": 25,
    # v3.7: 2-slot rule, realistic demo fills, Next-4 watchlist
    "niftyMaxOpen": 2,                 # 2nd NIFTY trade only same side + 1st already breakeven-safe
    "demoUseBidAsk": True,             # DEMO buy @ ask, sell @ bid (fallback: old slippage)
    "demoLastEntryTime": "14:45",      # no fresh AUTO entry after this
    "watchlistSize": 4,
    "maintenanceMode": False,
    "maintenanceMsg": "NiftyPulse Planner Pro v3.7 updating."
}

STOCK_NAMES = {
    "HDFCBANK": "HDFC Bank", "RELIANCE": "Reliance Ind", "ICICIBANK": "ICICI Bank",
    "SBIN": "SBI", "INFY": "Infosys", "TCS": "TCS", "TATAMOTORS": "Tata Motors",
    "AXISBANK": "Axis Bank", "BHARTIARTL": "Bharti Airtel", "BAJFINANCE": "Bajaj Finance",
    "LT": "L&T", "M&M": "M&M", "SUNPHARMA": "Sun Pharma", "KOTAKBANK": "Kotak Bank",
    "TATASTEEL": "Tata Steel", "HINDALCO": "Hindalco", "MARUTI": "Maruti Suzuki",
    "HAL": "HAL", "BEL": "Bharat Elec", "TRENT": "Trent Ltd",
    "COFORGE": "Coforge", "JINDALSTEL": "Jindal Steel", "ADANIPOWER": "Adani Power",
    "CGPOWER": "CG Power", "MCX": "MCX India", "POLYCAB": "Polycab",
    "ULTRACEMCO": "UltraTech Cement", "DLF": "DLF", "DIXON": "Dixon Tech",
    "KAYNES": "Kaynes Tech", "NATIONALUM": "NALCO",
    "ADANIENERGYSOL": "Adani Energy Sol", "RVNL": "RVNL"
}

SECTOR_MAP = {
    "INFY": "IT", "TCS": "IT", "COFORGE": "IT", "HCLTECH": "IT", "WIPRO": "IT", "TECHM": "IT",
    "HDFCBANK": "BANK", "ICICIBANK": "BANK", "SBIN": "BANK", "AXISBANK": "BANK", "KOTAKBANK": "BANK",
    "BAJFINANCE": "NBFC", "BAJAJFINSV": "NBFC", "JIOFIN": "NBFC",
    "RELIANCE": "ENERGY", "ONGC": "ENERGY", "BPCL": "ENERGY",
    "ADANIPOWER": "POWER", "ADANIENERGYSOL": "POWER", "TATAPOWER": "POWER", "NTPC": "POWER", "POWERGRID": "POWER",
    "JINDALSTEL": "METAL", "TATASTEEL": "METAL", "HINDALCO": "METAL", "NATIONALUM": "METAL", "VEDL": "METAL",
    "MARUTI": "AUTO", "TATAMOTORS": "AUTO", "M&M": "AUTO", "BAJAJ-AUTO": "AUTO",
    "HAL": "DEFENCE", "BEL": "DEFENCE", "BDL": "DEFENCE",
    "LT": "INFRA", "RVNL": "INFRA", "CGPOWER": "CAPGOODS", "POLYCAB": "CABLES", "ULTRACEMCO": "CEMENT",
    "MCX": "EXCHANGE", "SUNPHARMA": "PHARMA", "CIPLA": "PHARMA", "DRREDDY": "PHARMA",
    "DLF": "REALTY", "GODREJPROP": "REALTY", "TRENT": "RETAIL", "DIXON": "EMS", "KAYNES": "EMS"
}

STATE_LOCK = threading.RLock()
_SETTINGS_CACHE: Optional[Dict[str, Any]] = None
_SECRET_KEYS = ("adminPin", "tradePin", "activationCodes")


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
    low = {str(k).strip().lower(): v for k, v in row.items() if k is not None}

    def g(*ks):
        for k in ks:
            v = low.get(k)
            if v not in (None, ""):
                return str(v).strip()
        return ""

    tok = g("token", "instrument_token", "symboltoken", "scripcode")
    exch = g("exch_seg", "exchange", "exch").upper()
    inst = g("instrumenttype", "instrument_type", "inst").upper()
    a, b = g("symbol", "tradingsymbol", "tsym"), g("name", "scripname")
    if not tok or not exch:
        return None
    if inst.startswith("OPT"):
        tsym = a if a.upper().endswith(("CE", "PE")) else (b if b.upper().endswith(("CE", "PE")) else a)
    elif inst in ("EQ", "EQUITY", ""):
        tsym = a if a.upper().endswith("-EQ") else (b if b.upper().endswith("-EQ") else a)
    else:
        tsym = a
    return {"token": tok, "exch": exch, "inst": inst, "tsym": tsym,
            "a": a.upper(), "b": b.upper(), "expiry": g("expiry"),
            "strike": g("strike"), "lot": g("lotsize", "lot_size")}


def _eq_base_match(n: Dict[str, Any], wanted_set: set) -> Tuple[str, bool]:
    """Matches NSE cash equity rows whether ScripMaster uses RELIANCE-EQ or plain RELIANCE."""
    if n.get("exch") != "NSE" or n.get("inst", "") not in ("EQ", "EQUITY", ""):
        return "", False
    tu = n.get("tsym", "").upper()
    if tu.endswith("-EQ"):
        base = tu[:-3]
        return (base, True) if base in wanted_set else ("", False)
    if "-" not in tu:
        if tu in wanted_set:
            return tu, False
        if n.get("b", "") in wanted_set and (not tu or tu == n["b"]):
            return n["b"], False
    return "", False


def _pg_connect():
    url = DATABASE_URL + (("&" if "?" in DATABASE_URL else "?") + "sslmode=require" if "sslmode=" not in DATABASE_URL else "")
    return psycopg2.connect(url, connect_timeout=6)


def _read_saved_settings() -> Dict[str, Any]:
    if DATABASE_URL and PG_LIB_OK:
        try:
            with _pg_connect() as conn:
                with conn.cursor() as cur:
                    cur.execute("CREATE TABLE IF NOT EXISTS ep_kv (k TEXT PRIMARY KEY, v JSONB NOT NULL, updated_at TIMESTAMPTZ DEFAULT NOW())")
                    cur.execute("SELECT v FROM ep_kv WHERE k='settings'")
                    row = cur.fetchone()
                conn.commit()
            if row:
                v = row[0] if isinstance(row[0], dict) else json.loads(row[0])
                if isinstance(v, dict):
                    return v
        except Exception as e:
            logger.warning("settings DB read failed: %s", str(e)[:150])
    if os.path.exists(SETTINGS_FILE):
        try:
            with open(SETTINGS_FILE, "r", encoding="utf-8") as f:
                v = json.load(f)
            if isinstance(v, dict):
                return v
        except Exception:
            pass
    return {}


def _write_saved_settings(cur: Dict[str, Any]):
    safe = {k: v for k, v in cur.items() if k not in _SECRET_KEYS}
    if DATABASE_URL and PG_LIB_OK:
        try:
            with _pg_connect() as conn:
                with conn.cursor() as c:
                    c.execute("CREATE TABLE IF NOT EXISTS ep_kv (k TEXT PRIMARY KEY, v JSONB NOT NULL, updated_at TIMESTAMPTZ DEFAULT NOW())")
                    c.execute(
                        "INSERT INTO ep_kv (k, v, updated_at) VALUES ('settings', %s::jsonb, NOW()) "
                        "ON CONFLICT (k) DO UPDATE SET v=EXCLUDED.v, updated_at=NOW()",
                        (json.dumps(safe),)
                    )
                conn.commit()
        except Exception as e:
            logger.warning("settings DB write failed: %s", str(e)[:150])
    try:
        with open(SETTINGS_FILE, "w", encoding="utf-8") as f:
            json.dump(safe, f, indent=2)
        try:
            os.chmod(SETTINGS_FILE, 0o600)
        except Exception:
            pass
    except Exception:
        pass


def _apply_env_secrets(data: Dict[str, Any]):
    data["adminPin"] = os.getenv("ADMIN_PIN", "").strip()
    data["tradePin"] = os.getenv("TRADE_PIN", "").strip()
    data["activationCodes"] = os.getenv("ACTIVATION_CODES", "").strip()


def load_settings() -> Dict[str, Any]:
    global _SETTINGS_CACHE
    with STATE_LOCK:
        if _SETTINGS_CACHE is None:
            data = dict(DEFAULT_SETTINGS)
            saved = _read_saved_settings()
            data.update({k: v for k, v in saved.items() if k in DEFAULT_SETTINGS and k not in _SECRET_KEYS})
            _SETTINGS_CACHE = data
        out = dict(_SETTINGS_CACHE)
        _apply_env_secrets(out)
        out["mstockAccessToken"] = sanitize_token(out.get("mstockAccessToken") or ENV_MSTOCK_TOKEN)
        return out


def save_settings(new_data: Dict[str, Any]) -> Dict[str, Any]:
    global _SETTINGS_CACHE
    with STATE_LOCK:
        cur = load_settings()
        for k in DEFAULT_SETTINGS:
            if k in new_data and k not in _SECRET_KEYS:
                cur[k] = new_data[k]
        cur["mstockAccessToken"] = sanitize_token(cur.get("mstockAccessToken"))
        num_keys = (
            "stockMinPct", "autoMinPct", "stockMaxSlPct", "tradeCapital", "leverage",
            "marginBufferPct", "riskPerTradePct", "optionCapital", "optionRiskPct",
            "optionMaxLots", "optMinPct", "optAutoMinPct", "optQuickBeMult", "optFastT1Mult",
            "optPeakTrailMult", "optQuickBePts", "optFastT1Pts", "optPeakTrailPts",
            "optThetaStopMin", "minRoomRatio", "erBars", "minEfficiencyRatio", "paGroupCap", "proofMinTrades", "proofMinDays", "proofMinPF", "maxWickReject", "signalHoldSec", "flipCooldownMin",
            "entryBufferEqPct", "entryBufferOptPct", "slLimitBufEqPct", "slLimitBufOptPct",
            "brokeragePerOrder", "demoSlipEqPct", "demoSlipOptPts", "maxConsecLosses",
            "staleTickSec", "oiMinChgPct", "dailyMaxLossRs", "optionDailyMaxLossRs", "maxEquityTradesPerDay", "maxOptionTradesPerDay",
            "maxOpenEquity", "maxOpenOption", "fiiCashCr", "diiCashCr", "fiiIndexFutCr", "vixMax",
            "indexPaGroupCap", "optSlCooldownMin", "oiWallBufferPct",
            "optionMtfPullbackBoost", "optionOpenWaitMin",
            "stockOptMinPct", "stockOptAutoMinPct", "stockOptFixedLots", "stockOptCapital",
            "maxOpenStockOption", "maxStockOptionTradesPerDay", "stockOptSlCooldownMin",
            "stockOptDailyMaxLossRs", "stockOptMaxSlPerDay", "stockOptMaxSpreadPct", "stockOptRollDte", "niftyMaxOpen", "watchlistSize"
        )
        for nk in num_keys:
            try:
                cur[nk] = float(cur[nk])
            except Exception:
                cur[nk] = float(DEFAULT_SETTINGS[nk])
        cur["leverage"] = int(cur["leverage"]) if int(cur["leverage"]) in (1, 3, 5) else 5
        if 1.5 < cur["marginBufferPct"] <= 100.0:
            cur["marginBufferPct"] = round(cur["marginBufferPct"] / 100.0, 2)
        cur["marginBufferPct"] = max(0.50, min(1.0, float(cur["marginBufferPct"])))
        cur["optThetaStopMin"] = int(max(5, min(60, cur["optThetaStopMin"])))
        cur["signalHoldSec"] = int(max(0, min(60, cur["signalHoldSec"])))
        cur["flipCooldownMin"] = int(max(0, min(60, cur["flipCooldownMin"])))
        cur["minRoomRatio"] = max(0.5, min(3.0, float(cur["minRoomRatio"])))
        cur["maxWickReject"] = max(0.25, min(0.80, float(cur["maxWickReject"])))
        cur["erBars"] = int(max(5, min(60, cur["erBars"])))
        cur["minEfficiencyRatio"] = max(0.05, min(0.80, float(cur["minEfficiencyRatio"])))
        cur["paGroupCap"] = max(20.0, min(45.0, float(cur["paGroupCap"])))
        cur["proofMinTrades"] = int(max(1, min(200, cur["proofMinTrades"])))
        cur["proofMinDays"] = int(max(1, min(90, cur["proofMinDays"])))
        cur["proofMinPF"] = max(0.5, min(5.0, float(cur["proofMinPF"])))
        cur["brokeragePerOrder"] = max(0.0, min(100.0, float(cur["brokeragePerOrder"])))
        cur["maxEquityTradesPerDay"] = int(max(1, min(15, cur["maxEquityTradesPerDay"])))
        cur["maxOptionTradesPerDay"] = int(max(1, min(10, cur["maxOptionTradesPerDay"])))
        cur["maxOpenEquity"] = int(max(1, min(5, cur["maxOpenEquity"])))
        cur["maxOpenOption"] = int(max(1, min(3, cur["maxOpenOption"])))
        cur["maxConsecLosses"] = int(max(1, min(10, cur["maxConsecLosses"])))
        cur["optionMaxLots"] = int(max(1, min(HARD_MAX_LOTS, cur["optionMaxLots"])))
        cur["tradeCapital"] = float(max(1000.0, min(HARD_MAX_CAPITAL, cur["tradeCapital"])))
        cur["optionCapital"] = float(max(1000.0, min(HARD_MAX_CAPITAL, cur["optionCapital"])))
        cur["dailyMaxLossRs"] = float(max(100.0, cur["dailyMaxLossRs"]))
        cur["optionDailyMaxLossRs"] = float(max(200.0, cur["optionDailyMaxLossRs"]))
        cur["indexPaGroupCap"] = max(20.0, min(45.0, float(cur["indexPaGroupCap"])))
        cur["optSlCooldownMin"] = int(max(0, min(180, cur["optSlCooldownMin"])))
        cur["oiWallBufferPct"] = max(0.05, min(2.0, float(cur["oiWallBufferPct"])))
        cur["optionMtfPullbackBoost"] = int(max(0, min(15, cur["optionMtfPullbackBoost"])))
        cur["optionOpenWaitMin"] = int(max(10, min(30, cur["optionOpenWaitMin"])))
        cur["niftyMaxOpen"] = int(max(1, min(2, cur["niftyMaxOpen"])))
        cur["watchlistSize"] = int(max(2, min(8, cur["watchlistSize"])))
        cur["stockOptFixedLots"] = 1  # Fixed 1 Lot enforced for Stock Options
        cur["maxOpenStockOption"] = int(max(1, min(3, cur["maxOpenStockOption"])))
        cur["maxStockOptionTradesPerDay"] = int(max(1, min(8, cur["maxStockOptionTradesPerDay"])))
        cur["stockOptSlCooldownMin"] = int(max(0, min(180, cur["stockOptSlCooldownMin"])))
        cur["stockOptDailyMaxLossRs"] = float(max(500.0, cur["stockOptDailyMaxLossRs"]))
        cur["stockOptMaxSlPerDay"] = int(max(1, min(5, cur["stockOptMaxSlPerDay"])))
        cur["stockOptMaxSpreadPct"] = max(0.3, min(5.0, float(cur["stockOptMaxSpreadPct"])))
        cur["stockOptRollDte"] = int(max(0, min(7, cur["stockOptRollDte"])))
        for bk in (
            "maintenanceMode", "autoFiiEnabled", "macroConflictBlock", "demoAutoEquity",
            "demoAutoOption", "allowBuy", "allowSell", "primeTimeOnly", "skipZeroDte",
            "enableSensex", "killSwitched", "lowVixNeedsFut", "usePriceActionMath", "enablePartialT1", "chopFilter", "liveProofGate",
            "useOiOverlay", "enableEquityProfitLock", "onePerSector", "enableOptionMtfTrigger", "enableStockOptions", "demoAutoStockOption", "demoUseBidAsk"
        ):
            cur[bk] = bool(cur.get(bk) in [True, "true", "True", 1])
        _SETTINGS_CACHE = {k: v for k, v in cur.items() if k not in _SECRET_KEYS}
        _SETTINGS_CACHE.update({k: DEFAULT_SETTINGS[k] for k in _SECRET_KEYS})
        _write_saved_settings(cur)
        return load_settings()


def public_settings(s: Dict[str, Any]) -> Dict[str, Any]:
    return {k: v for k, v in s.items() if k not in {"adminPin", "tradePin", "activationCodes", "mstockAccessToken"}}


def now_ist() -> datetime:
    return _CLOCK[0] or datetime.now(IST)


def ist_str() -> str:
    return now_ist().strftime("%I:%M:%S %p IST")


def round2(x: float) -> float:
    return round(float(x or 0.0), 2)


def tick_round(x: float) -> float:
    return round(round(float(x or 0.0) / 0.05) * 0.05, 2)


def clamp(v: float, lo: float, hi: float) -> float:
    return max(lo, min(hi, v))


def is_market_open_ist(dt: Optional[datetime] = None) -> bool:
    cur = dt or now_ist()
    if cur.weekday() >= 5:
        return False
    mins = cur.hour * 60 + cur.minute
    return (9 * 60 + 15) <= mins <= (15 * 60 + 30)


def is_option_mtf_enabled(settings: Dict[str, Any]) -> bool:
    if ENABLE_OPTION_MTF_ENV in ("0", "false", "no", "off"):
        return False
    if ENABLE_OPTION_MTF_ENV in ("1", "true", "yes", "on"):
        return True
    return bool(settings.get("enableOptionMtfTrigger", True))


def get_option_open_wait_min(settings: Dict[str, Any]) -> int:
    if OPTION_OPEN_WAIT_MIN_ENV:
        try:
            return int(max(10, min(30, int(OPTION_OPEN_WAIT_MIN_ENV))))
        except Exception:
            pass
    return int(max(10, min(30, int(settings.get("optionOpenWaitMin", 15)))))


def is_option_prime_window(dt: Optional[datetime] = None, open_wait_min: int = 15) -> Tuple[bool, str]:
    cur = dt or now_ist()
    mins = cur.hour * 60 + cur.minute
    start_m = 9 * 60 + 15 + int(max(10, min(30, open_wait_min)))
    sh, sm = divmod(start_m, 60)
    if start_m <= mins <= (11 * 60 + 30):
        return True, f"MORNING PRIME ({sh}:{sm:02d}-11:30)"
    if (13 * 60 + 30) <= mins <= (14 * 60 + 45):
        return True, "AFTERNOON PRIME (1:30-2:45)"
    if (11 * 60 + 30) < mins < (13 * 60 + 30):
        return False, "LUNCH THETA TRAP (11:30-1:30 BLOCKED)"
    return False, "OUTSIDE OPTION PRIME WINDOW"


def is_stock_options_enabled(settings: Dict[str, Any]) -> bool:
    if ENABLE_STOCK_OPTIONS_ENV in ("0", "false", "no", "off"):
        return False
    if ENABLE_STOCK_OPTIONS_ENV in ("1", "true", "yes", "on"):
        return True
    return bool(settings.get("enableStockOptions", True))


def select_best_expiry(expiries: List[Any], today_d: Any, skip_zero_dte: bool = True) -> Tuple[Optional[Any], str]:
    valid = sorted({e for e in expiries if e and e >= today_d})
    if not valid:
        return None, "NO EXPIRY"
    nearest = valid[0]
    dte = (nearest - today_d).days
    if dte == 0 and skip_zero_dte and len(valid) >= 2:
        nxt = valid[1]
        return nxt, f"NEXT EXPIRY ({nxt.strftime('%d %b')}, 0-DTE SAFE)"
    return nearest, f"{nearest.strftime('%d %b')} ({dte} DTE)"


def select_stock_opt_expiry(expiries: List[Any], today_d: Any, roll_dte: int = 3) -> Tuple[Optional[Any], str]:
    """Picks nearest monthly expiry with DTE > roll_dte; auto-rolls to next month in last 3 days (physical settlement guard)."""
    valid = sorted({e for e in expiries if e and e >= today_d})
    if not valid:
        return None, "NO EXPIRY"
    nearest = valid[0]
    dte = (nearest - today_d).days
    if dte <= roll_dte and len(valid) >= 2:
        nxt = valid[1]
        ndte = (nxt - today_d).days
        return nxt, f"{nxt.strftime('%d %b')} ({ndte} DTE · ROLLED)"
    return nearest, f"{nearest.strftime('%d %b')} ({dte} DTE)"


def parse_dt_ist(val: Any) -> Optional[datetime]:
    if val is None:
        return None
    if isinstance(val, (int, float)):
        ts = float(val) / (1000.0 if val > 1e12 else 1.0)
        try:
            return datetime.fromtimestamp(ts, tz=IST)
        except Exception:
            return None
    s = str(val).strip()
    if not s or len(s) < 6:
        return None
    if s.isdigit():
        try:
            ts = float(s) / (1000.0 if float(s) > 1e12 else 1.0)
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


# ==============================================================================
# TECHNICAL INDICATORS + 6 MATHEMATICAL PRICE-ACTION MODULES
# ==============================================================================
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
    g = sum(max(0.0, closes[i] - closes[i - 1]) for i in range(n - period, n))
    l = sum(max(0.0, closes[i - 1] - closes[i]) for i in range(n - period, n))
    return 100.0 if l == 0 else round2(100.0 - (100.0 / (1.0 + g / l)))


def calc_atr(bars: List[Dict[str, float]], period: int = 14) -> float:
    n = len(bars)
    if n < period + 2:
        return round2(bars[-1]["c"] * 0.002) if bars else 12.0
    trs = [
        max(bars[i]["h"] - bars[i]["l"], abs(bars[i]["h"] - bars[i - 1]["c"]), abs(bars[i]["l"] - bars[i - 1]["c"]))
        for i in range(1, n)
    ]
    return round2(sum(trs[-period:]) / len(trs[-period:]))


def calc_trend_dots(bars: List[Dict[str, Any]], count: int = 6) -> List[str]:
    out = []
    for b in bars[-count:]:
        o, c = float(b.get("o", 0)), float(b.get("c", 0))
        out.append("G" if c > o else ("R" if c < o else "F"))
    return out


def resample_15m_clock_aligned(bars_5m: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    buckets, order = {}, []
    for b in bars_5m:
        try:
            hh, mm = map(int, str(b.get("hhmm", "09:15")).split(":")[:2])
        except Exception:
            hh, mm = 9, 15
        k = (b.get("day", ""), f"{hh:02d}:{(mm // 15) * 15:02d}")
        if k not in buckets:
            buckets[k] = []
            order.append(k)
        buckets[k].append(b)
    return [
        {
            "t": buckets[k][-1]["t"], "day": k[0], "hhmm": k[1], "o": buckets[k][0]["o"],
            "h": max(x["h"] for x in buckets[k]), "l": min(x["l"] for x in buckets[k]),
            "c": buckets[k][-1]["c"], "v": sum(float(x.get("v", 0) or 0) for x in buckets[k])
        }
        for k in order
    ]


def calc_supertrend(bars: List[Dict[str, float]], period: int = 10, mult: float = 3.0) -> str:
    n = len(bars)
    if n < period + 3:
        return "NEUTRAL"
    tr = [bars[0]["h"] - bars[0]["l"]] + [
        max(bars[i]["h"] - bars[i]["l"], abs(bars[i]["h"] - bars[i - 1]["c"]), abs(bars[i]["l"] - bars[i - 1]["c"]))
        for i in range(1, n)
    ]
    atr = ema_series(tr, period)
    upper, lower, direction = [], [], []
    for k in range(n):
        hl2 = (bars[k]["h"] + bars[k]["l"]) / 2.0
        bu, bl = hl2 + mult * atr[k], hl2 - mult * atr[k]
        if k == 0:
            upper.append(bu)
            lower.append(bl)
            direction.append(1)
        else:
            fu = bu if (bu < upper[k - 1] or bars[k - 1]["c"] > upper[k - 1]) else upper[k - 1]
            fl = bl if (bl > lower[k - 1] or bars[k - 1]["c"] < lower[k - 1]) else lower[k - 1]
            upper.append(fu)
            lower.append(fl)
            direction.append((-1 if bars[k]["c"] < fl else 1) if direction[k - 1] == 1 else (1 if bars[k]["c"] > fu else -1))
    return "BULL" if direction[-1] == 1 else "BEAR"


def calc_session_vwap(bars: List[Dict[str, Any]]) -> Dict[str, Any]:
    if not bars:
        return {"vwap": 0.0, "above": False, "volRatio": 1.0, "volSurge": False, "hasVol": False}
    today = [b for b in bars if b["day"] == bars[-1]["day"]] or bars[-25:]
    cum_pv = sum(((b["h"] + b["l"] + b["c"]) / 3.0) * float(b.get("v", 0) or 0) for b in today)
    cum_v = sum(float(b.get("v", 0) or 0) for b in today)
    price = bars[-1]["c"]
    has_vol = cum_v > 0
    if has_vol:
        vwap = round2(cum_pv / cum_v)
    else:
        vwap = round2(sum((b["h"] + b["l"] + b["c"]) / 3.0 for b in today) / max(1, len(today)))
    prev_vols = [float(b.get("v", 0) or 0) for b in bars[-16:-1] if float(b.get("v", 0) or 0) > 0]
    avg_v = (sum(prev_vols) / len(prev_vols)) if prev_vols else 0.0
    ref_bar = today[-2] if len(today) >= 2 else today[-1]
    ref_v = float(ref_bar.get("v", 0) or 0)
    vol_ratio = round2(ref_v / avg_v) if (avg_v > 0 and ref_v > 0) else 1.0
    return {"vwap": vwap, "above": price >= vwap, "volRatio": vol_ratio, "volSurge": vol_ratio >= 1.25, "hasVol": has_vol}


def detect_box_breakout(bars: List[Dict[str, Any]], atr: float, spot: float,
                        w_cfg: int = 8, max_atr: float = 2.8, fresh: int = 4) -> Dict[str, Any]:
    out = {"state": "NONE", "confirmed": False, "dir": "", "boxHigh": 0.0, "boxLow": 0.0, "text": "Range forming"}
    if not bars or atr <= 0:
        return out
    db = [b for b in bars if b["day"] == bars[-1]["day"]]
    n = len(db)
    if n < 7:
        return out
    W = max(5, min(w_cfg, n - 2))
    buf = max(0.15, 0.08 * atr)
    for k in range(0, min(fresh + 1, n - W)):
        end = n - 1 - k
        start = end - W
        if start < 0:
            break
        box = db[start:end]
        bh, bl = max(b["h"] for b in box), min(b["l"] for b in box)
        rng = bh - bl
        if rng > max_atr * atr or rng < 0.35 * atr:
            continue
        done = db[end:-1]
        out.update({"boxHigh": round2(bh), "boxLow": round2(bl)})
        # Require completed candle close beyond box OR strong spot expansion
        up_c = any(b["c"] > bh + buf for b in done) or (spot > bh + buf + 0.25 * atr)
        dn_c = any(b["c"] < bl - buf for b in done) or (spot < bl - buf - 0.25 * atr)
        if up_c or dn_c:
            if up_c and not dn_c:
                d = "UP"
            elif dn_c and not up_c:
                d = "DOWN"
            else:
                out.update({"state": "CHOP", "text": "Choppy break"})
                return out
            edge = bh if d == "UP" else bl
            ext = (spot - edge) if d == "UP" else (edge - spot)
            if (spot < bh) if d == "UP" else (spot > bl):
                out.update({"state": "FAKE", "dir": d, "text": f"Fake break {d}"})
                return out
            if ext > 2.2 * atr:
                out.update({"state": "LATE_" + d, "dir": d, "text": f"Extended {d}"})
                return out
            retest = ext <= 0.6 * atr and k >= 1
            out.update({
                "state": ("RETEST_" if retest else "BREAKOUT_") + d, "confirmed": True, "dir": d,
                "text": f"5m Box {round2(bl)}-{round2(bh)} {'Retest' if retest else 'Breakout'} {d}"
            })
            return out
        if k == 0:
            out.update({"state": "CONSOLIDATING", "text": f"5m Box {round2(bl)}-{round2(bh)} ready"})
            return out
    return out


def analyze_price_action(bars: List[Dict[str, Any]], spot: float, atr: float,
                         vol_ratio: float = 1.0, has_vol: bool = False) -> Dict[str, Any]:
    """
    6 Mathematical Price-Action Modules computed directly from raw OHLCV candles:
      1. Fractal Market Structure (BOS / CHoCH, HH-HL vs LH-LL)
      2. Candle Anatomy, Wick Rejection & CLV Displacement
      3. Liquidity Sweep / Stop-Hunt Trap (against PDH/PDL/ORB/Swings)
      4. Volatility Squeeze (NR5 compression) + 3-Candle FVG Zone
      5. Effort vs Result (VSA Volume Absorption)
      6. Structural Key Levels (PDH/PDL, CPR Narrow/Wide, ORB, Swings) for Room-to-Target
    """
    res = {
        "struct": "NEUTRAL", "bos": "", "choch": "",
        "bodyRatio": 0.5, "upperWick": 0.0, "lowerWick": 0.0, "clv": 0.5,
        "dispDir": "", "sweep": "", "squeeze": False, "squeezeBreak": "",
        "fvgDir": "", "absorption": False, "cprType": "NORMAL",
        "levels": [], "pdh": 0.0, "pdl": 0.0, "orbH": 0.0, "orbL": 0.0,
        "pivot": 0.0, "swingHigh": 0.0, "swingLow": 0.0, "paTag": "Neutral PA"
    }
    if len(bars) < 12 or atr <= 0:
        return res

    cur_day = bars[-1]["day"]
    today_bars = [b for b in bars if b["day"] == cur_day]
    prev_bars = [b for b in bars if b["day"] != cur_day]
    # Use last COMPLETED candle for anatomy/sweep/absorption (avoids live wick flicker)
    ref = bars[-2] if (len(bars) >= 3 and bars[-1].get("live")) else bars[-1]

    # --- 6. Structural Key Levels (PDH, PDL, CPR, ORB) ---
    levels: List[Tuple[str, float]] = []
    if prev_bars:
        pday = prev_bars[-1]["day"]
        pd_rows = [b for b in prev_bars if b["day"] == pday]
        if pd_rows:
            pdh = max(b["h"] for b in pd_rows)
            pdl = min(b["l"] for b in pd_rows)
            pdc = pd_rows[-1]["c"]
            piv = (pdh + pdl + pdc) / 3.0
            bc = (pdh + pdl) / 2.0
            tc = 2.0 * piv - bc
            cpr_w = abs(tc - bc) / max(1.0, pdc) * 100.0
            res["pdh"], res["pdl"], res["pivot"] = round2(pdh), round2(pdl), round2(piv)
            res["cprType"] = "NARROW" if cpr_w <= 0.25 else ("WIDE" if cpr_w >= 0.70 else "NORMAL")
            levels.extend([("PDH", pdh), ("PDL", pdl), ("PIVOT", piv)])
    if len(today_bars) >= 3:
        orb = today_bars[:3]
        orb_h, orb_l = max(b["h"] for b in orb), min(b["l"] for b in orb)
        res["orbH"], res["orbL"] = round2(orb_h), round2(orb_l)
        levels.extend([("ORBH", orb_h), ("ORBL", orb_l)])

    # --- 1. 5-Bar Fractal Swing Structure (BOS / CHoCH) ---
    win = bars[-70:]
    sh_list, sl_list = [], []
    for i in range(2, len(win) - 2):
        h0 = win[i]["h"]
        l0 = win[i]["l"]
        if h0 > max(win[i - 2]["h"], win[i - 1]["h"], win[i + 1]["h"], win[i + 2]["h"]):
            sh_list.append((i, h0))
        if l0 < min(win[i - 2]["l"], win[i - 1]["l"], win[i + 1]["l"], win[i + 2]["l"]):
            sl_list.append((i, l0))
    if sh_list:
        res["swingHigh"] = round2(sh_list[-1][1])
        levels.append(("SWING_H", sh_list[-1][1]))
    if sl_list:
        res["swingLow"] = round2(sl_list[-1][1])
        levels.append(("SWING_L", sl_list[-1][1]))

    prev_struct = "NEUTRAL"
    if len(sh_list) >= 2 and len(sl_list) >= 2:
        hh = sh_list[-1][1] > sh_list[-2][1]
        hl = sl_list[-1][1] > sl_list[-2][1]
        lh = sh_list[-1][1] < sh_list[-2][1]
        ll = sl_list[-1][1] < sl_list[-2][1]
        if hh and hl:
            prev_struct = "BULL"
        elif lh and ll:
            prev_struct = "BEAR"
    res["struct"] = prev_struct

    buf = 0.08 * atr
    if sh_list and ref["c"] > sh_list[-1][1] + buf:
        if prev_struct == "BEAR":
            res["choch"] = "BULL"
        else:
            res["bos"] = "BULL"
    elif sl_list and ref["c"] < sl_list[-1][1] - buf:
        if prev_struct == "BULL":
            res["choch"] = "BEAR"
        else:
            res["bos"] = "BEAR"

    # --- 2. Candle Anatomy, Wick Rejection & CLV Displacement ---
    rng = max(1e-6, ref["h"] - ref["l"])
    body = abs(ref["c"] - ref["o"])
    b_ratio = body / rng
    u_wick = (ref["h"] - max(ref["o"], ref["c"])) / rng
    l_wick = (min(ref["o"], ref["c"]) - ref["l"]) / rng
    clv = (ref["c"] - ref["l"]) / rng
    res["bodyRatio"] = round2(b_ratio)
    res["upperWick"] = round2(u_wick)
    res["lowerWick"] = round2(l_wick)
    res["clv"] = round2(clv)

    if b_ratio >= 0.60 and rng >= 1.15 * atr:
        if ref["c"] > ref["o"] and clv >= 0.72:
            res["dispDir"] = "BULL"
        elif ref["c"] < ref["o"] and clv <= 0.28:
            res["dispDir"] = "BEAR"

    # --- 3. Liquidity Sweep / Stop-Hunt Trap Math ---
    for _, lv in levels:
        if lv <= 0:
            continue
        if ref["h"] > lv + 0.03 * atr and ref["c"] < lv and u_wick >= 0.40:
            res["sweep"] = "BEAR_SWEEP"  # Swept upside liquidity & closed back below -> traps BUYers
            break
        if ref["l"] < lv - 0.03 * atr and ref["c"] > lv and l_wick >= 0.40:
            res["sweep"] = "BULL_SWEEP"  # Swept downside liquidity & closed back above -> traps SELLers
            break

    # --- 4. Volatility Squeeze (NR5) + 3-Candle FVG ---
    if len(bars) >= 8:
        prev5 = bars[-7:-2]
        avg_r5 = sum((b["h"] - b["l"]) for b in prev5) / len(prev5)
        if avg_r5 <= 0.68 * atr:
            res["squeeze"] = True
            if res["dispDir"]:
                res["squeezeBreak"] = res["dispDir"]

    # Scan last 6 bars for an unmitigated recent 3-candle FVG near current spot
    fvg_win = bars[-8:]
    for i in range(2, len(fvg_win)):
        b0, b2 = fvg_win[i - 2], fvg_win[i]
        if b2["l"] > b0["h"] + 0.15 * atr:
            if b0["h"] - 0.3 * atr <= spot <= b2["l"] + 1.0 * atr:
                res["fvgDir"] = "BULL"
        elif b2["h"] < b0["l"] - 0.15 * atr:
            if b2["h"] - 1.0 * atr <= spot <= b0["l"] + 0.3 * atr:
                res["fvgDir"] = "BEAR"

    # --- 5. Effort vs Result (VSA Volume Absorption Veto) ---
    if has_vol and vol_ratio >= 1.50 and b_ratio <= 0.30:
        res["absorption"] = True

    res["levels"] = levels
    tags = []
    if res["choch"]:
        tags.append(f"CHoCH {res['choch']}")
    elif res["bos"]:
        tags.append(f"BOS {res['bos']}")
    elif res["struct"] != "NEUTRAL":
        tags.append(f"Struct {res['struct']}")
    if res["dispDir"]:
        tags.append(f"Disp {res['dispDir']}")
    if res["squeezeBreak"]:
        tags.append("SqueezeBreak")
    elif res["squeeze"]:
        tags.append("Squeeze")
    if res["fvgDir"]:
        tags.append(f"FVG {res['fvgDir']}")
    if res["cprType"] != "NORMAL":
        tags.append(f"{res['cprType']} CPR")
    res["paTag"] = " · ".join(tags[:3]) if tags else "Clean PA"
    return res


def efficiency_ratio(bars: List[Dict[str, Any]], n: int = 20) -> float:
    """Kaufman ER: |net move| / total path. ~0.18 for a random walk, ->1.0 for a clean trend."""
    if len(bars) < n + 1: return 1.0           # not enough data -> do not block
    c = [b["c"] for b in bars[-(n + 1):]]
    path = sum(abs(c[i] - c[i - 1]) for i in range(1, len(c)))
    return round(abs(c[-1] - c[0]) / path, 3) if path > 0 else 0.0


def chop_veto(bars: List[Dict[str, Any]], settings: Dict[str, Any]) -> Tuple[float, bool, str]:
    er = efficiency_ratio(bars, int(settings.get("erBars", 20)))
    lim = float(settings.get("minEfficiencyRatio", 0.25))
    if bool(settings.get("chopFilter", False)) and er < lim:
        return er, True, f"WAIT — CHOPPY MARKET (trend efficiency {er:.2f} < {lim:.2f})"
    return er, False, ""


def check_pa_veto(pa: Dict[str, Any], is_bull: bool, spot: float, sl_dist: float,
                  settings: Dict[str, Any]) -> Tuple[bool, str]:
    """Returns (is_vetoed, reason) for the 4 hard mathematical Price-Action traps."""
    if not settings.get("usePriceActionMath", True):
        return False, ""
    max_w = float(settings.get("maxWickReject", 0.45))
    min_rr = float(settings.get("minRoomRatio", 1.20))

    # 1. Opposing Wick Rejection Veto
    if is_bull and pa["upperWick"] >= max_w:
        return True, f"PA VETO: UPPER WICK REJECT ({int(pa['upperWick']*100)}%)"
    if (not is_bull) and pa["lowerWick"] >= max_w:
        return True, f"PA VETO: LOWER WICK REJECT ({int(pa['lowerWick']*100)}%)"

    # 2. Liquidity Sweep / Stop-Hunt Trap Veto
    if is_bull and pa["sweep"] == "BEAR_SWEEP":
        return True, "PA VETO: UPSIDE LIQUIDITY SWEEP TRAP"
    if (not is_bull) and pa["sweep"] == "BULL_SWEEP":
        return True, "PA VETO: DOWNSIDE LIQUIDITY SWEEP TRAP"

    # 3. VSA Volume Absorption Veto
    if pa["absorption"]:
        return True, "PA VETO: HIGH-VOL ABSORPTION (STALL)"

    # 4. Room-to-Target Structural Space Veto
    if sl_dist > 0 and pa.get("levels"):
        opposing = []
        for nm, lv in pa["levels"]:
            if lv <= 0:
                continue
            if is_bull and lv > spot + 0.15 * sl_dist:
                opposing.append((lv - spot, nm))
            elif (not is_bull) and lv < spot - 0.15 * sl_dist:
                opposing.append((spot - lv, nm))
        if opposing:
            nearest_d, nearest_nm = min(opposing, key=lambda x: x[0])
            rr = nearest_d / sl_dist
            if rr < min_rr:
                return True, f"PA VETO: {nearest_nm} TOO CLOSE ({rr:.1f}R < {min_rr}R)"

    return False, ""


def calc_equity_qty(capital: float, leverage: int, price: float, risk_per_share: float,
                    risk_pct: float = 1.5, margin_buf: float = 0.88) -> Dict[str, Any]:
    if price <= 0 or capital <= 0:
        return {"qty": 0, "buyingPower": 0.0, "estRiskRs": 0.0}
    lev = leverage if leverage in (1, 3, 5) else 5
    mb = max(0.50, min(1.0, float(margin_buf or 0.88)))
    bp = round2(capital * lev * mb)
    qm = int(bp // price)
    qr = int(max(50.0, capital * (risk_pct / 100.0)) // max(0.5, risk_per_share))
    qty = max(0, min(qm, max(1, qr) if qm >= 1 else 0))
    return {"qty": qty, "buyingPower": bp, "estRiskRs": round2(qty * max(0.5, risk_per_share))}


def calc_option_lots(capital: float, opt_ltp: float, opt_sl_pts: float, lot_size: int,
                     risk_pct: float = 2.0, max_lots: int = 2) -> Dict[str, Any]:
    if opt_ltp <= 0 or capital <= 0 or lot_size <= 0:
        return {"lots": 0, "qty": 0, "estCost": 0.0, "estRiskRs": 0.0}
    cpl = opt_ltp * lot_size
    l_cap = int((capital * 0.92) // cpl)
    rpl = max(5.0, opt_sl_pts) * lot_size
    l_rsk = int(max(200.0, capital * (risk_pct / 100.0)) // rpl)
    lots = max(0, min(max_lots, l_cap, max(1, l_rsk) if l_cap >= 1 else 0))
    return {"lots": lots, "qty": lots * lot_size, "estCost": round2(lots * cpl), "estRiskRs": round2(lots * rpl)}


def est_charges(segment: str, buy_val: float, sell_val: float, orders: int = 2, brokerage: float = 10.0) -> float:
    """Accurate 2026 Indian Intraday & Options statutory + brokerage estimate (default m.Stock Rs 10/order)."""
    turnover = buy_val + sell_val
    if segment in ("OPTION", "STOCK_OPTION"):
        stt = sell_val * 0.0015          # 0.15% Options STT (Apr 2026 rate)
        exch = turnover * 0.0003503      # NSE Option Txn
        sebi = turnover * 0.000001
        stamp = buy_val * 0.00003
        brk = brokerage * orders
    else:
        stt = sell_val * 0.00025         # 0.025% Equity Intraday STT
        exch = turnover * 0.0000297      # NSE Equity Txn
        sebi = turnover * 0.000001
        stamp = buy_val * 0.00003
        brk = min(brokerage, 0.003 * max(buy_val, sell_val)) * orders  # 0.3% or flat brokerage cap
    return round2(stt + exch + sebi + stamp + brk + (exch + sebi + brk) * 0.18)


def score_index(nb5: List[Dict[str, Any]], spot: float, settings: Dict[str, Any],
                fii_net: float = 0.0, macro_net: float = 0.0) -> Dict[str, Any]:
    """Pure Index scoring (used by live engine AND backtest). Supports A/B toggle usePriceActionMath."""
    c5 = [b["c"] for b in nb5]
    e9, e21 = ema_series(c5, 9)[-1], ema_series(c5, 21)[-1]
    atr = max(10.0, calc_atr(nb5, 14))
    b15 = resample_15m_clock_aligned(nb5)
    e21_15 = ema_series([b["c"] for b in b15], 21)[-1] if b15 else e21
    st15 = calc_supertrend(b15, 10, 3.0)
    d5 = "BULL" if (spot > e9 >= e21) else ("BEAR" if (spot < e9 <= e21) else "FLAT")
    d15 = "BULL" if (spot > e21_15 and st15 == "BULL") else ("BEAR" if (spot < e21_15 and st15 == "BEAR") else "FLAT")
    box = detect_box_breakout(nb5, atr, spot, int(settings.get("consolBars", 8)),
                              float(settings.get("consolMaxAtr", 2.8)), int(settings.get("breakFreshBars", 4)))
    vw = calc_session_vwap(nb5)
    pa = analyze_price_action(nb5, spot, atr, vw["volRatio"], vw["hasVol"])
    use_pa = bool(settings.get("usePriceActionMath", True))

    bp = sp_s = 0.0
    if use_pa:
        # Hybrid 100-pt Scale: Indicators+Context (~55%) + Price-Action Math (~45%)
        if d5 == "BULL" and d15 == "BULL":
            bp += 22
        elif d5 == "BEAR" and d15 == "BEAR":
            sp_s += 22
        elif d5 == "BULL" and d15 != "BEAR":
            bp += 10
        elif d5 == "BEAR" and d15 != "BULL":
            sp_s += 10
        if vw["above"]:
            bp += 12 + (4 if vw["volSurge"] else 0)
        else:
            sp_s += 12 + (4 if vw["volSurge"] else 0)
        if fii_net >= 300:
            bp += 8
        elif fii_net <= -300:
            sp_s += 8
        bp += clamp(max(0.0, macro_net), 0.0, 9.0)
        sp_s += clamp(max(0.0, -macro_net), 0.0, 9.0)

        # Price-Action Math (~45 pts) - correlated group is capped (v3.2)
        bp0, sp0 = bp, sp_s
        if box["confirmed"] and box["dir"] == "UP":
            bp += 14
        elif box["confirmed"] and box["dir"] == "DOWN":
            sp_s += 14
        if pa["bos"] == "BULL" or pa["choch"] == "BULL":
            bp += 12
        elif pa["bos"] == "BEAR" or pa["choch"] == "BEAR":
            sp_s += 12
        elif pa["struct"] == "BULL":
            bp += 6
        elif pa["struct"] == "BEAR":
            sp_s += 6
        if pa["dispDir"] == "BULL":
            bp += 9
        elif pa["dispDir"] == "BEAR":
            sp_s += 9
        elif pa["clv"] >= 0.70:
            bp += 4
        elif pa["clv"] <= 0.30:
            sp_s += 4
        if pa["squeezeBreak"] == "BULL":
            bp += 5
        elif pa["squeezeBreak"] == "BEAR":
            sp_s += 5
        if pa["fvgDir"] == "BULL":
            bp += 5
        elif pa["fvgDir"] == "BEAR":
            sp_s += 5
        _cap = float(settings.get("indexPaGroupCap", settings.get("paGroupCap", 30)))
        bp = bp0 + min(bp - bp0, _cap)
        sp_s = sp0 + min(sp_s - sp0, _cap)
        if pa["cprType"] == "NARROW":
            if bp > sp_s:
                bp += 3
            elif sp_s > bp:
                sp_s += 3
        elif pa["cprType"] == "WIDE":
            bp = max(0.0, bp - 4)
            sp_s = max(0.0, sp_s - 4)
    else:
        # Pure Indicator-Only Baseline (scaled cleanly so 0-vol Nifty CSV can still hit 72+ in A/B backtest)
        if d5 == "BULL" and d15 == "BULL":
            bp += 34
        elif d5 == "BEAR" and d15 == "BEAR":
            sp_s += 34
        if box["confirmed"] and box["dir"] == "UP":
            bp += 26
        elif box["confirmed"] and box["dir"] == "DOWN":
            sp_s += 26
        if vw["above"]:
            bp += 16 + (4 if vw["volSurge"] else 0)
        else:
            sp_s += 16 + (4 if vw["volSurge"] else 0)
        if fii_net >= 300:
            bp += 10
        elif fii_net <= -300:
            sp_s += 10
        bp += clamp(max(0.0, macro_net), 0.0, 10.0)
        sp_s += clamp(max(0.0, -macro_net), 0.0, 10.0)

    cp, pp = int(clamp(round(bp), 0, 100)), int(clamp(round(sp_s), 0, 100))
    is_call = cp >= pp
    sl_spot = atr * float(settings.get("slAtrMult", 1.35))
    pa_veto, pa_veto_msg = check_pa_veto(pa, is_call, spot, sl_spot, settings)
    er, chop, chop_msg = chop_veto(nb5, settings)
    if chop and not pa_veto: pa_veto, pa_veto_msg = True, chop_msg
    return {
        "cp": cp, "pp": pp, "is_call": is_call, "prob": cp if is_call else pp,
        "d5": d5, "d15": d15, "box": box, "vw": vw, "atr": atr, "e9": e9, "e21": e21,
        "pa": pa, "paVeto": pa_veto, "paVetoMsg": pa_veto_msg, "er": er
    }


def eval_option_mtf(target_1m: List[Dict[str, Any]], opp_1m: List[Dict[str, Any]],
                    target_open: float = 0.0, opp_open: float = 0.0) -> Dict[str, Any]:
    """
    v3.5 Smart Option MTF Evaluator (NIFTY & BANKNIFTY Options ONLY):
      1. Target Option Strength: LTP >= 1m EMA9 AND >= 1m Session VWAP (TWAP fallback if vol=0).
      2. Opposite Option Breakdown: opposite leg < 1m EMA9 AND weak vs session open or recent 5m low (CLV <= 0.55).
      3. Low-Volume Pullback Rejection: 1-4 weak-vol dip bars (<= 80% of prior up-bar vol) + green high reclaim.
    Returns ready=False while <6 1m bars exist (warmup after boot or ATM strike shift) so valid trades are not blocked.
    """
    out = {
        "ready": False, "bars": min(len(target_1m), len(opp_1m)),
        "targetStrong": True, "oppBreakdown": True, "lowVolPullback": False,
        "boostApplied": 0, "targetVwap": 0.0, "targetEma9": 0.0, "oppEma9": 0.0,
        "hasOptVol": False, "mtfTag": "MTF Warmup"
    }
    if len(target_1m) < 6 or len(opp_1m) < 6:
        return out

    t_day = target_1m[-1].get("day", "")
    o_day = opp_1m[-1].get("day", "")
    t_today = [b for b in target_1m if (not t_day or b.get("day", "") == t_day)] or target_1m
    o_today = [b for b in opp_1m if (not o_day or b.get("day", "") == o_day)] or opp_1m
    if len(t_today) < 6 or len(o_today) < 6:
        out["bars"] = min(len(t_today), len(o_today))
        return out

    t_closes = [float(b.get("c", 0.0)) for b in t_today]
    o_closes = [float(b.get("c", 0.0)) for b in o_today]
    t_ema9 = ema_series(t_closes, 9)[-1]
    o_ema9 = ema_series(o_closes, 9)[-1]

    cum_pv = 0.0
    cum_v = 0.0
    twap_sum = 0.0
    for b in t_today:
        c_v = float(b.get("c", 0.0))
        tp = (float(b.get("h", c_v)) + float(b.get("l", c_v)) + c_v) / 3.0
        vol = max(0.0, float(b.get("v", 0.0) or 0.0))
        twap_sum += tp
        if vol > 0:
            cum_pv += tp * vol
            cum_v += vol
    has_vol = cum_v > 0
    t_vwap = (cum_pv / cum_v) if has_vol else (twap_sum / max(1, len(t_today)))

    t_cur = t_today[-1]
    o_cur = o_today[-1]
    t_c = float(t_cur.get("c", 0.0))
    o_c = float(o_cur.get("c", 0.0))
    o_h = float(o_cur.get("h", o_c))
    o_l = float(o_cur.get("l", o_c))
    o_rng = max(0.05, o_h - o_l)
    o_clv = (o_c - o_l) / o_rng

    eff_opp_open = float(opp_open) if opp_open > 0 else float(o_today[0].get("o", o_today[0].get("c", 0.0)))
    opp_below_ema = o_c < o_ema9 * 0.998
    prev5_low = min(float(x.get("l", x.get("c", o_c))) for x in o_today[-6:-1])
    opp_weak = (eff_opp_open > 0 and o_c < eff_opp_open * 0.985) or (o_c < prev5_low + 0.25 * o_rng)
    opp_breakdown = bool(opp_below_ema and opp_weak and (o_clv <= 0.55))

    target_strong = bool((t_c >= t_ema9 * 0.998) and (t_c >= t_vwap * 0.996))

    low_vol_pb = False
    if len(t_today) >= 8:
        recent = t_today[-8:]
        t_o = float(t_cur.get("o", t_c))
        prev_h = float(recent[-2].get("h", recent[-2].get("c", t_c)))
        resuming = (t_c > t_o) and (t_c >= prev_h * 0.998)
        if resuming:
            up_v = [float(x.get("v", 0.0) or 0.0) for x in recent[:-1] if float(x.get("c", 0)) > float(x.get("o", 0))]
            dn_v = [float(x.get("v", 0.0) or 0.0) for x in recent[-5:-1] if float(x.get("c", 0)) <= float(x.get("o", 0))]
            if up_v and dn_v and sum(up_v) > 0 and sum(dn_v) > 0:
                if (sum(dn_v) / len(dn_v)) <= 0.80 * (sum(up_v) / len(up_v)):
                    low_vol_pb = True
            else:
                # Range-based fallback when broker quote volume is unavailable
                up_r = [max(0.05, float(x.get("h", x["c"])) - float(x.get("l", x["c"]))) for x in recent[:-1] if float(x.get("c", 0)) > float(x.get("o", 0))]
                dn_r = [max(0.05, float(x.get("h", x["c"])) - float(x.get("l", x["c"]))) for x in recent[-5:-1] if float(x.get("c", 0)) <= float(x.get("o", 0))]
                if up_r and dn_r and (sum(dn_r) / len(dn_r)) <= 0.78 * (sum(up_r) / len(up_r)):
                    low_vol_pb = True

    tags = []
    if target_strong:
        tags.append("Opt>1mVWAP")
    else:
        tags.append("Opt<1mVWAP")
    if opp_breakdown:
        tags.append("OppBreak")
    if low_vol_pb:
        tags.append("LowVolPB")

    out.update({
        "ready": True, "bars": min(len(t_today), len(o_today)),
        "targetStrong": target_strong, "oppBreakdown": opp_breakdown,
        "lowVolPullback": low_vol_pb, "targetVwap": round2(t_vwap),
        "targetEma9": round2(t_ema9), "oppEma9": round2(o_ema9),
        "hasOptVol": has_vol, "mtfTag": " · ".join(tags)
    })
    return out


def resample_opt_bars_n(bars_1m: List[Dict[str, Any]], step_min: int = 5) -> List[Dict[str, Any]]:
    """Resamples 1m option OHLCV bars into 5m or 10m bars for Stock Option multi-timeframe confirmation."""
    buckets, order = {}, []
    for b in bars_1m:
        slot = str(b.get("slot", ""))
        parts = slot.split()
        if len(parts) != 2 or ":" not in parts[1]:
            continue
        day = parts[0]
        try:
            hh, mm = map(int, parts[1].split(":")[:2])
        except Exception:
            continue
        bm = (mm // step_min) * step_min
        k = (day, f"{hh:02d}:{bm:02d}")
        if k not in buckets:
            buckets[k] = []
            order.append(k)
        buckets[k].append(b)
    out = []
    for k in order:
        grp = buckets[k]
        out.append({
            "slot": f"{k[0]} {k[1]}", "day": k[0],
            "o": float(grp[0].get("o", grp[0]["c"])),
            "h": max(float(x.get("h", x["c"])) for x in grp),
            "l": min(float(x.get("l", x["c"])) for x in grp),
            "c": float(grp[-1]["c"]),
            "v": sum(float(x.get("v", 0.0) or 0.0) for x in grp)
        })
    return out


def eval_stock_option_mtf(target_1m: List[Dict[str, Any]], opp_1m: List[Dict[str, Any]],
                          target_open: float, opp_open: float, is_call: bool,
                          spot_pct: float, opt_ltp: float, bid: float = 0.0, ask: float = 0.0,
                          max_spread_pct: float = 1.5) -> Dict[str, Any]:
    """
    v3.6 Stock ATM Option 1m/5m/10m MTF + Delta Sync + Spread/Trap Evaluator:
      1. Bid-Ask Spread & Freak-Wick Filter (blocks illiquid/wide-spread stock options).
      2. Spot-vs-Option Delta Sync (if cash stock moved >=0.30% in direction, ATM option must expand, not decay/lag).
      3. 1m Target > VWAP/EMA9 + Opposite ATM Breakdown + 1m Low-Vol Pullback.
      4. 5m & 10m Option Candle Alignment (trend intact on 5m & 10m resampled option bars).
    """
    base = eval_option_mtf(target_1m, opp_1m, target_open, opp_open)
    spread_pct = round2(((ask - bid) / opt_ltp) * 100.0) if (bid > 0 and ask > bid and opt_ltp > 0) else 0.0
    spread_veto = spread_pct > max_spread_pct

    freak_wick = False
    if target_1m:
        tc = target_1m[-1]
        h_v, l_v, c_v, o_v = float(tc.get("h", opt_ltp)), float(tc.get("l", opt_ltp)), float(tc.get("c", opt_ltp)), float(tc.get("o", opt_ltp))
        rng = max(0.05, h_v - l_v)
        up_wick_pct = ((h_v - max(o_v, c_v)) / max(1.0, opt_ltp)) * 100.0
        if up_wick_pct >= 4.0 and ((h_v - max(o_v, c_v)) / rng) >= 0.55:
            freak_wick = True

    aligned_spot_move = spot_pct if is_call else (-spot_pct)
    opt_pct = round2(((opt_ltp - target_open) / target_open) * 100.0) if (target_open > 0 and opt_ltp > 0) else 0.0
    delta_sync_ok = True
    if target_open > 0 and opt_ltp > 0:
        if aligned_spot_move >= 0.30 and opt_pct <= -0.50:
            delta_sync_ok = False
        elif aligned_spot_move >= 0.60 and opt_pct < 0.80:
            delta_sync_ok = False

    b5 = resample_opt_bars_n(target_1m, 5)
    b10 = resample_opt_bars_n(target_1m, 10)
    mtf_5m_ok = True
    mtf_10m_ok = True
    if len(b5) >= 2:
        c5_vals = [x["c"] for x in b5]
        e5 = ema_series(c5_vals, min(5, len(c5_vals)))[-1]
        mtf_5m_ok = (b5[-1]["c"] >= e5 * 0.992) and (b5[-1]["c"] >= b5[-2]["l"])
    if len(b10) >= 2:
        mtf_10m_ok = b10[-1]["c"] >= min(b10[-1]["o"], b10[-2]["c"]) * 0.990

    tags = [base["mtfTag"]]
    if spread_pct > 0:
        tags.append(f"Spr {spread_pct}%")
    if delta_sync_ok:
        tags.append("DeltaSync")
    else:
        tags.append("DeltaLag")
    if len(b5) >= 2:
        tags.append("5mOK" if mtf_5m_ok else "5mWeak")
    if len(b10) >= 2:
        tags.append("10mOK" if mtf_10m_ok else "10mWeak")

    base.update({
        "spreadPct": spread_pct, "spreadVeto": spread_veto, "freakWick": freak_wick,
        "optPct": opt_pct, "deltaSyncOk": delta_sync_ok,
        "mtf5mOk": mtf_5m_ok, "mtf10mOk": mtf_10m_ok,
        "bars5m": len(b5), "bars10m": len(b10),
        "mtfTag": " · ".join(t for t in tags if t)
    })
    return base


def score_equity(sb: List[Dict[str, Any]], lp: float, nifty_bull: bool, settings: Dict[str, Any]) -> Dict[str, Any]:
    """Pure Equity scoring (used by live engine AND backtest). Full 100-pt scale + PA Math toggle."""
    closes = [b["c"] for b in sb]
    e9, e21 = ema_series(closes, 9)[-1], ema_series(closes, 21)[-1]
    rsi = calc_rsi(closes, 14)
    atr = max(round2(lp * 0.002), calc_atr(sb, 14))
    vw = calc_session_vwap(sb)
    st15 = calc_supertrend(resample_15m_clock_aligned(sb), 10, 3.0)
    box = detect_box_breakout(sb, atr, lp, int(settings.get("consolBars", 8)),
                              float(settings.get("consolMaxAtr", 2.8)), int(settings.get("breakFreshBars", 4)))
    pa = analyze_price_action(sb, lp, atr, vw["volRatio"], vw["hasVol"])
    use_pa = bool(settings.get("usePriceActionMath", True))

    bp = sp_s = 0.0
    if use_pa:
        # Hybrid 100-pt Scale: Indicators (~55%) + Price-Action Math (~45%)
        if lp > e9 >= e21:
            bp += 16
        elif lp < e9 <= e21:
            sp_s += 16
        if st15 == "BULL":
            bp += 10
        elif st15 == "BEAR":
            sp_s += 10
        if vw["above"]:
            bp += 10 + (6 if vw["volSurge"] else 0)
        else:
            sp_s += 10 + (6 if vw["volSurge"] else 0)
        if 52 <= rsi <= 72:
            bp += 6
        elif 28 <= rsi <= 48:
            sp_s += 6
        if nifty_bull:
            bp += 7
        else:
            sp_s += 7

        # Price-Action Math (~45 pts) - correlated group is capped (v3.2)
        bp0, sp0 = bp, sp_s
        if box["confirmed"] and box["dir"] == "UP":
            bp += 13
        elif box["confirmed"] and box["dir"] == "DOWN":
            sp_s += 13
        if pa["bos"] == "BULL" or pa["choch"] == "BULL":
            bp += 12
        elif pa["bos"] == "BEAR" or pa["choch"] == "BEAR":
            sp_s += 12
        elif pa["struct"] == "BULL":
            bp += 6
        elif pa["struct"] == "BEAR":
            sp_s += 6
        if pa["dispDir"] == "BULL":
            bp += 9
        elif pa["dispDir"] == "BEAR":
            sp_s += 9
        elif pa["clv"] >= 0.70:
            bp += 4
        elif pa["clv"] <= 0.30:
            sp_s += 4
        if pa["squeezeBreak"] == "BULL":
            bp += 6
        elif pa["squeezeBreak"] == "BEAR":
            sp_s += 6
        if pa["fvgDir"] == "BULL":
            bp += 5
        elif pa["fvgDir"] == "BEAR":
            sp_s += 5
        _cap = float(settings.get("paGroupCap", 34))
        bp = bp0 + min(bp - bp0, _cap)
        sp_s = sp0 + min(sp_s - sp0, _cap)
        if pa["cprType"] == "NARROW":
            if bp > sp_s:
                bp += 3
            elif sp_s > bp:
                sp_s += 3
        elif pa["cprType"] == "WIDE":
            bp = max(0.0, bp - 4)
            sp_s = max(0.0, sp_s - 4)
    else:
        # Pure Indicator Baseline scaled cleanly to 100
        if lp > e9 >= e21:
            bp += 24
        elif lp < e9 <= e21:
            sp_s += 24
        if st15 == "BULL":
            bp += 14
        elif st15 == "BEAR":
            sp_s += 14
        if box["confirmed"] and box["dir"] == "UP":
            bp += 18
        elif box["confirmed"] and box["dir"] == "DOWN":
            sp_s += 18
        if vw["above"]:
            bp += 16 + (8 if vw["volSurge"] else 0)
        else:
            sp_s += 16 + (8 if vw["volSurge"] else 0)
        if 54 <= rsi <= 72:
            bp += 10
        elif 28 <= rsi <= 46:
            sp_s += 10
        if nifty_bull:
            bp += 10
        else:
            sp_s += 10

    cp, pp = int(clamp(round(bp), 0, 100)), int(clamp(round(sp_s), 0, 100))
    is_buy = cp >= pp
    rsi_block = (is_buy and rsi >= float(settings.get("rsiOverbought", 72)) + 6) or (
        (not is_buy) and rsi <= float(settings.get("rsiOversold", 28)) - 6
    )
    sl_d = round2(clamp(atr * float(settings.get("slAtrMult", 1.35)),
                        lp * 0.003, lp * (float(settings.get("stockMaxSlPct", 1.15)) / 100.0)))
    pa_veto, pa_veto_msg = check_pa_veto(pa, is_buy, lp, sl_d, settings)
    er, chop, chop_msg = chop_veto(sb, settings)
    if chop and not pa_veto: pa_veto, pa_veto_msg = True, chop_msg
    return {
        "cp": cp, "pp": pp, "is_buy": is_buy, "prob": cp if is_buy else pp,
        "rsi": rsi, "rsi_block": rsi_block, "e9": e9, "e21": e21, "atr": atr,
        "sl_d": sl_d, "vw": vw, "box": box, "st15": st15,
        "pa": pa, "paVeto": pa_veto, "paVetoMsg": pa_veto_msg, "er": er
    }


MACRO_SYMBOLS = {
    "gold": ("GC=F", "Gold"), "dxy": ("DX-Y.NYB", "DXY"), "usdinr": ("INR=X", "USD/INR"),
    "crude": ("BZ=F", "Brent Crude"), "us10y": ("^TNX", "US 10Y"), "sp500": ("^GSPC", "S&P 500"),
    "nasdaq": ("^IXIC", "Nasdaq"), "nikkei": ("^N225", "Nikkei"), "hangseng": ("^HSI", "Hang Seng"),
    "dax": ("^GDAXI", "DAX"), "giftProxy": ("INDY", "India ETF"), "vix": ("^INDIAVIX", "India VIX"),
}


class GlobalMacroCache:
    def __init__(self):
        self.last_fetch = 0.0
        self.busy = False
        self.data = {k: {"price": 0.0, "pct": 0.0, "ok": False, "name": v[1]} for k, v in MACRO_SYMBOLS.items()}

    def _fetch_one(self, key: str):
        sym, label = MACRO_SYMBOLS[key]
        try:
            r = requests.get(f"https://query1.finance.yahoo.com/v8/finance/chart/{sym}?range=5d&interval=1d",
                             headers={"User-Agent": "Mozilla/5.0"}, timeout=6)
            if r.status_code != 200:
                return
            res = r.json()["chart"]["result"][0]
            cl = [c for c in (res["indicators"]["quote"][0].get("close") or []) if c is not None]
            if not cl:
                return
            p = float(res["meta"].get("regularMarketPrice") or cl[-1])
            prev = float(cl[-2]) if len(cl) >= 2 else float(cl[-1])
            if p > 0 and prev > 0:
                self.data[key] = {"price": round2(p), "pct": round2((p - prev) / prev * 100.0), "ok": True, "name": label}
        except Exception:
            pass

    def _refresh(self):
        try:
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


def macro_analysis(m: Dict[str, Any], st: Dict[str, Any]) -> Dict[str, Any]:
    maxpts = float(st.get("macroMaxPts", 14))

    def val(k):
        d = m.get(k) or {}
        return (float(d.get("pct", 0.0)), True) if d.get("ok") else (0.0, False)

    def avg(keys):
        vs = [val(k)[0] for k in keys if val(k)[1]]
        return (sum(vs) / len(vs), True) if vs else (0.0, False)

    us, us_ok = avg(["sp500", "nasdaq"])
    asia, asia_ok = avg(["nikkei", "hangseng"])
    rows = [
        ("US", us, us_ok, 4, 0.9, False), ("Asia", asia, asia_ok, 3, 1.2, False),
        ("DAX", *val("dax"), 2, 1.0, False), ("Crude", *val("crude"), 3, 2.0, True),
        ("INR", *val("usdinr"), 3, 0.35, True), ("DXY", *val("dxy"), 2, 0.5, True),
        ("US10Y", *val("us10y"), 2, 2.5, True), ("Gold", *val("gold"), 1, 1.5, True),
        ("INDY", *val("giftProxy"), 1, 1.0, False)
    ]
    tw = sum(r[3] for r in rows)
    total, live = 0.0, 0
    for _, pct, ok, w, sc, inv in rows:
        if not ok:
            continue
        live += 1
        total += clamp(pct / sc, -1.0, 1.0) * (-1.0 if inv else 1.0) * w * (maxpts / tw)
    bias = "BULLISH" if total >= 0.25 * maxpts else ("BEARISH" if total <= -0.25 * maxpts else "NEUTRAL")
    if live == 0:
        bias, total = "NO DATA", 0.0
    return {"net": round2(total), "max": maxpts, "bias": bias, "live": live, "strong": abs(total) >= 0.5 * maxpts and live > 0}


class FiiDiiAutoCache:
    """Auto-fetches latest FII/DII Cash Net from NSE public API using full browser headers."""

    def __init__(self):
        self.last_fetch = 0.0
        self.busy = False
        self.auto_ok = False
        self.last_err = ""
        self.fii_cash = None
        self.dii_cash = None
        self.date_label = ""

    def _refresh(self):
        try:
            sess = requests.Session()
            hdr = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36",
                "Accept": "application/json, text/plain, */*",
                "Accept-Language": "en-US,en;q=0.9",
                "Referer": "https://www.nseindia.com/reports/fii-dii"
            }
            sess.get("https://www.nseindia.com", headers=hdr, timeout=6)
            r = sess.get("https://www.nseindia.com/api/fiidiiTradeReact", headers=hdr, timeout=8)
            if r.status_code == 200:
                fii_v, dii_v, dt_lbl = None, None, ""
                for row in r.json():
                    cat = str(row.get("category", "")).upper()
                    nv = float(str(row.get("netValue", "0")).replace(",", ""))
                    if "FII" in cat or "FPI" in cat:
                        fii_v, dt_lbl = round2(nv), str(row.get("date", "")).strip()
                    elif "DII" in cat:
                        dii_v = round2(nv)
                if fii_v is not None and dii_v is not None:
                    self.fii_cash, self.dii_cash = fii_v, dii_v
                    self.date_label = f"NSE Auto ({dt_lbl})" if dt_lbl else "NSE Auto Live"
                    self.auto_ok = True
                    self.last_err = ""
                else:
                    self.last_err = "NSE missing rows"
            else:
                self.last_err = f"NSE HTTP {r.status_code}"
        except Exception as e:
            self.last_err = str(e)[:120]
        finally:
            self.last_fetch = time.time()
            self.busy = False

    def get(self, settings: Dict[str, Any]) -> Dict[str, Any]:
        if settings.get("autoFiiEnabled", True) and (time.time() - self.last_fetch >= 1800) and not self.busy:
            self.busy = True
            threading.Thread(target=self._refresh, daemon=True).start()
        if settings.get("autoFiiEnabled", True) and self.auto_ok and self.fii_cash is not None:
            return {"fiiCashCr": self.fii_cash, "diiCashCr": self.dii_cash,
                    "fiiIndexFutCr": float(settings.get("fiiIndexFutCr", 0)),
                    "dateLabel": self.date_label, "source": "AUTO_NSE"}
        return {"fiiCashCr": float(settings.get("fiiCashCr", 0)), "diiCashCr": float(settings.get("diiCashCr", 0)),
                "fiiIndexFutCr": float(settings.get("fiiIndexFutCr", 0)),
                "dateLabel": settings.get("fiiDateLabel", "Manual Admin"), "source": "MANUAL_ADMIN"}


macro_cache = GlobalMacroCache()
fii_cache = FiiDiiAutoCache()


class ParticipantOiCache:
    """Auto-fetches previous-day NSE Participant-wise Futures & Options OI CSV (FII/DII/Pro/Client)."""

    def __init__(self):
        self.last_fetch = 0.0
        self.busy = False
        self.ok = False
        self.err = ""
        self.data: Dict[str, Any] = {
            "date": "", "bias": "NEUTRAL", "verdict": "WAITING NSE OI",
            "fiiFutNet": 0, "fiiFutLongPct": 50.0, "proFutLongPct": 50.0,
            "clientFutLongPct": 50.0, "diiFutNet": 0, "fiiCallNet": 0, "fiiPutNet": 0,
            "source": "NONE"
        }

    @staticmethod
    def _to_int(val: Any) -> int:
        try:
            return int(float(str(val or "0").replace(",", "").replace('"', "").strip()))
        except Exception:
            return 0

    def _refresh(self):
        try:
            hdr = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36",
                "Accept": "text/csv,text/plain,*/*",
                "Referer": "https://www.nseindia.com/"
            }
            cur = now_ist().date()
            for back in range(0, 8):
                d = cur - timedelta(days=back)
                if d.weekday() >= 5:
                    continue
                dd = d.strftime("%d%m%Y")
                url = f"https://nsearchives.nseindia.com/content/nsccl/fao_participant_oi_{dd}.csv"
                try:
                    r = requests.get(url, headers=hdr, timeout=8)
                except Exception:
                    continue
                if r.status_code != 200 or "CLIENT" not in r.text.upper():
                    continue
                rows = list(csv.reader(io.StringIO(r.text)))
                hdr_idx = next((i for i, rw in enumerate(rows) if any("FUTURE INDEX LONG" in c.upper() for c in rw)), -1)
                if hdr_idx < 0:
                    continue
                cols = [c.strip().upper() for c in rows[hdr_idx]]

                def idx_of(sub):
                    return next((i for i, c in enumerate(cols) if sub in c), -1)

                i_fl, i_fs = idx_of("FUTURE INDEX LONG"), idx_of("FUTURE INDEX SHORT")
                i_cl, i_cs = idx_of("OPTION INDEX CALL LONG"), idx_of("OPTION INDEX CALL SHORT")
                i_pl, i_ps = idx_of("OPTION INDEX PUT LONG"), idx_of("OPTION INDEX PUT SHORT")
                parsed = {}
                for rw in rows[hdr_idx + 1:]:
                    if not rw or len(rw) < 5:
                        continue
                    ct = rw[0].strip().upper()
                    if ct in ("FII", "DII", "PRO", "CLIENT"):
                        parsed[ct] = {
                            "fl": self._to_int(rw[i_fl]) if i_fl >= 0 else 0,
                            "fs": self._to_int(rw[i_fs]) if i_fs >= 0 else 0,
                            "cl": self._to_int(rw[i_cl]) if i_cl >= 0 else 0,
                            "cs": self._to_int(rw[i_cs]) if i_cs >= 0 else 0,
                            "pl": self._to_int(rw[i_pl]) if i_pl >= 0 else 0,
                            "ps": self._to_int(rw[i_ps]) if i_ps >= 0 else 0,
                        }
                if "FII" not in parsed:
                    continue
                fii = parsed["FII"]
                pro = parsed.get("PRO", {"fl": 0, "fs": 0})
                cli = parsed.get("CLIENT", {"fl": 0, "fs": 0})
                dii = parsed.get("DII", {"fl": 0, "fs": 0})

                def lpct(x):
                    tot = x["fl"] + x["fs"]
                    return round2(100.0 * x["fl"] / tot) if tot > 0 else 50.0

                f_lp = lpct(fii)
                f_cn, f_pn = fii["cl"] - fii["cs"], fii["pl"] - fii["ps"]
                if f_lp <= 35.0 and (f_cn <= 0 or f_pn >= 0):
                    bias, verd = "BEAR_LEAN", "BEARISH (FII Short / Hedge Heavy)"
                elif f_lp >= 55.0 and (f_cn >= 0 or f_pn <= 0):
                    bias, verd = "BULL_LEAN", "BULLISH (FII Long / Support Strong)"
                else:
                    bias, verd = "NEUTRAL", "MIXED / SIDEWAYS (Breakout Confirm Needed)"
                self.data = {
                    "date": d.strftime("%d %b %Y"), "bias": bias, "verdict": verd,
                    "fiiFutNet": fii["fl"] - fii["fs"], "fiiFutLongPct": f_lp,
                    "proFutLongPct": lpct(pro), "clientFutLongPct": lpct(cli),
                    "diiFutNet": dii["fl"] - dii["fs"], "fiiCallNet": f_cn, "fiiPutNet": f_pn,
                    "source": "AUTO_NSE_OI"
                }
                self.ok, self.err = True, ""
                return
            self.err = "Recent NSE participant OI CSV paoa jayni"
        except Exception as e:
            self.err = str(e)[:120]
        finally:
            self.last_fetch = time.time()
            self.busy = False

    def get(self, settings: Dict[str, Any]) -> Dict[str, Any]:
        ttl = 3600 if self.ok else 900
        if not SIM_FEED and (time.time() - self.last_fetch >= ttl) and not self.busy:
            self.busy = True
            threading.Thread(target=self._refresh, daemon=True).start()
        if self.ok:
            return dict(self.data)
        fc = float(settings.get("fiiIndexFutCr", 0.0))
        if fc != 0:
            b = "BULL_LEAN" if fc > 300 else ("BEAR_LEAN" if fc < -300 else "NEUTRAL")
            return {**self.data, "bias": b, "verdict": f"MANUAL FUT ({b})", "source": "MANUAL_ADMIN"}
        return dict(self.data)


participant_cache = ParticipantOiCache()

class FnoBanCache:
    """Auto-fetches daily NSE F&O Security Ban List in background so banned stocks are skipped for Stock Options."""

    def __init__(self):
        self.last_fetch = 0.0
        self.busy = False
        self.ok = False
        self.err = ""
        self.banned: set = set()
        self.date_label = ""

    def _refresh(self):
        try:
            hdr = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 Chrome/126.0.0.0 Safari/537.36",
                "Accept": "text/csv,text/plain,*/*",
                "Referer": "https://www.nseindia.com/"
            }
            r = requests.get("https://nsearchives.nseindia.com/content/fo/fo_secban.csv", headers=hdr, timeout=8)
            if r.status_code == 200 and r.text:
                bans = set()
                lines = [ln.strip() for ln in r.text.splitlines() if ln.strip()]
                dt_lbl = lines[0][:40] if lines else ""
                for ln in lines[1:]:
                    parts = [p.strip().upper().replace('"', "") for p in ln.split(",") if p.strip()]
                    sym = parts[-1] if parts else ""
                    if sym and sym.isalpha() and len(sym) >= 2 and sym not in ("SECURITIES", "SYMBOL"):
                        bans.add(sym)
                self.banned = bans
                self.date_label = dt_lbl or now_ist().strftime("%d %b %Y")
                self.ok = True
                self.err = ""
            else:
                self.err = f"NSE Ban HTTP {r.status_code}"
        except Exception as e:
            self.err = str(e)[:100]
        finally:
            self.last_fetch = time.time()
            self.busy = False

    def get(self) -> set:
        ttl = 7200 if self.ok else 1800
        if not SIM_FEED and (time.time() - self.last_fetch >= ttl) and not self.busy:
            self.busy = True
            threading.Thread(target=self._refresh, daemon=True).start()
        return set(self.banned)


fno_ban_cache = FnoBanCache()



# ==============================================================================
# ORDER MANAGER & TRADE ENGINE (server_3.py Real-Money Safety + v3.0 Controls)
# ==============================================================================
class MStockOrderManager:
    def __init__(self, eng):
        self.eng = eng

    def _hdr(self, tok: str) -> Dict[str, str]:
        return {"X-Mirae-Version": "1", "Authorization": f"Bearer {tok}",
                "X-PrivateKey": get_api_key(), "Content-Type": "application/json"}

    def get_open_positions(self) -> Tuple[bool, List[Dict[str, Any]]]:
        ok, tok = self.eng.has_token()
        if not ok:
            return False, []
        try:
            r = requests.get(f"{MSTOCK_BASE}/openapi/typeb/portfolio/positions", headers=self._hdr(tok), timeout=8)
            if r.status_code != 200:
                return False, []
            j = self.eng._safe_json(r)
            d = j.get("data")
            rows = d if isinstance(d, list) else (d.get("net") if isinstance(d, dict) else [])
            return True, [p for p in (rows or []) if int(float(p.get("netqty", p.get("quantity", 0)) or 0)) != 0]
        except Exception:
            return False, []

    def broker_net_qty(self, tradingsymbol: str) -> Tuple[bool, int]:
        ok, rows = self.get_open_positions()
        if not ok:
            return False, 0
        target = tradingsymbol.upper().replace("-EQ", "")
        for p in rows:
            if str(p.get("tradingsymbol", "")).upper().replace("-EQ", "") == target:
                try:
                    return True, int(float(p.get("netqty", p.get("quantity", 0)) or 0))
                except Exception:
                    return False, 0
        return True, 0

    def has_open_position_for(self, tradingsymbol: str) -> Optional[bool]:
        known, q = self.broker_net_qty(tradingsymbol)
        return None if not known else (q != 0)

    def place_order(self, exchange: str, tradingsymbol: str, symboltoken: str, side: str, qty: int,
                    order_type: str = "LIMIT", price: float = 0.0, trigger_price: float = 0.0) -> Dict[str, Any]:
        ok, tok = self.eng.has_token()
        if not ok:
            return {"ok": False, "error": "m.Stock token active noy."}
        payload = {
            "variety": "NORMAL", "tradingsymbol": tradingsymbol, "symboltoken": str(symboltoken),
            "transactiontype": "BUY" if side.upper() == "BUY" else "SELL",
            "exchange": exchange, "ordertype": order_type, "producttype": "INTRADAY", "duration": "DAY",
            "price": str(tick_round(price)) if order_type in ("LIMIT", "STOPLOSS_LIMIT") else "0",
            "triggerprice": str(tick_round(trigger_price)) if "STOPLOSS" in order_type else "0",
            "squareoff": "0", "stoploss": "0", "quantity": str(int(qty))
        }
        try:
            r = requests.post(f"{MSTOCK_BASE}/openapi/typeb/orders/regular", json=payload, headers=self._hdr(tok), timeout=10)
            j = self.eng._safe_json(r)
            flag, msg = self.eng._body_flag(j)
            oid = str((j.get("data") or {}).get("orderid") or "") if isinstance(j.get("data"), dict) else ""
            if r.status_code == 200 and (flag or oid):
                return {"ok": True, "orderId": oid, "message": msg or "Order placed"}
            return {"ok": False, "error": f"m.Stock Reject ({r.status_code}): {msg or str(j)[:140]}"}
        except Exception as e:
            return {"ok": False, "error": f"Order network error: {e}"}

    def modify_sl_order(self, order_id: str, exchange: str, tradingsymbol: str, symboltoken: str,
                        exit_side: str, qty: int, new_sl: float, buf_pct: float = 0.5) -> Dict[str, Any]:
        if not order_id:
            return {"ok": False}
        ok, tok = self.eng.has_token()
        if not ok:
            return {"ok": False}
        trig = tick_round(new_sl)
        lim = max(0.05, tick_round(trig * (1 - buf_pct / 100.0 if exit_side == "SELL" else 1 + buf_pct / 100.0)))
        payload = {
            "variety": "NORMAL", "orderid": str(order_id), "ordertype": "STOPLOSS_LIMIT",
            "producttype": "INTRADAY", "duration": "DAY", "price": str(lim), "triggerprice": str(trig),
            "quantity": str(int(qty)), "tradingsymbol": tradingsymbol, "symboltoken": str(symboltoken), "exchange": exchange
        }
        try:
            r = requests.put(f"{MSTOCK_BASE}/openapi/typeb/orders/regular/{order_id}", json=payload, headers=self._hdr(tok), timeout=10)
            return {"ok": r.status_code == 200}
        except Exception:
            return {"ok": False}

    def cancel_order(self, order_id: str) -> Dict[str, Any]:
        if not order_id:
            return {"ok": False}
        ok, tok = self.eng.has_token()
        if not ok:
            return {"ok": False}
        try:
            r = requests.delete(f"{MSTOCK_BASE}/openapi/typeb/orders/regular/{order_id}", headers=self._hdr(tok), timeout=8)
            return {"ok": r.status_code == 200}
        except Exception:
            return {"ok": False}

    def verify_order_fill(self, order_id: str, fallback_price: float, attempts: int = 3, delay_s: float = 0.6) -> Dict[str, Any]:
        if not order_id:
            return {"status": "UNKNOWN", "fillPrice": round2(fallback_price), "verified": False, "reason": ""}
        ok, tok = self.eng.has_token()
        if not ok:
            return {"status": "UNKNOWN", "fillPrice": round2(fallback_price), "verified": False, "reason": ""}
        for i in range(max(1, attempts)):
            if i > 0:
                time.sleep(delay_s)
            try:
                r = requests.get(f"{MSTOCK_BASE}/openapi/typeb/orders", headers=self._hdr(tok), timeout=8)
                if r.status_code != 200:
                    continue
                j = self.eng._safe_json(r)
                d = j.get("data")
                rows = d if isinstance(d, list) else ((d.get("orders") or d.get("data") or []) if isinstance(d, dict) else [])
                for row in (rows or []):
                    if str(row.get("orderid") or row.get("order_id") or "") != str(order_id):
                        continue
                    st = str(row.get("status") or row.get("orderstatus") or "").strip().upper()
                    avg_p = float(row.get("averageprice") or row.get("avgprice") or row.get("price") or 0)
                    rej = str(row.get("text") or row.get("message") or row.get("rejectionreason") or "").strip()
                    if any(k in st for k in ("REJECT", "CANCEL")):
                        return {"status": "REJECTED", "fillPrice": 0.0, "verified": True, "reason": rej or st}
                    if any(k in st for k in ("COMPLETE", "TRADED", "FILLED", "EXECUTED")):
                        return {"status": "FILLED", "fillPrice": round2(avg_p if avg_p > 0 else fallback_price), "verified": True, "reason": ""}
            except Exception:
                pass
        return {"status": "PENDING", "fillPrice": round2(fallback_price), "verified": False, "reason": ""}


class TradeStore:
    def __init__(self, json_path: str):
        self.json_path = json_path
        self.db_url = DATABASE_URL
        self.backend = "LOCAL_JSON"
        self.db_error = ""
        if self.db_url and PG_LIB_OK:
            self._init_pg()

    def _connect(self):
        return _pg_connect()

    def _init_pg(self):
        try:
            with self._connect() as conn:
                with conn.cursor() as cur:
                    cur.execute(
                        "CREATE TABLE IF NOT EXISTS ep_trades "
                        "(id TEXT PRIMARY KEY, trade_date TEXT NOT NULL, mode TEXT NOT NULL, "
                        "segment TEXT NOT NULL, payload JSONB NOT NULL, updated_at TIMESTAMPTZ DEFAULT NOW())"
                    )
                conn.commit()
            self.backend = "POSTGRES"
        except Exception as e:
            self.backend = "LOCAL_JSON"
            self.db_error = str(e)[:180]

    def load_all(self) -> List[Dict[str, Any]]:
        if self.backend == "POSTGRES":
            try:
                with self._connect() as conn:
                    with conn.cursor() as cur:
                        cur.execute("SELECT payload FROM ep_trades ORDER BY updated_at ASC LIMIT 1000")
                        return [r[0] if isinstance(r[0], dict) else json.loads(r[0]) for r in cur.fetchall()]
            except Exception as e:
                self.db_error = str(e)[:180]
        if os.path.exists(self.json_path):
            try:
                with open(self.json_path, "r", encoding="utf-8") as f:
                    d = json.load(f)
                if isinstance(d, list):
                    return d[-1000:]
            except Exception:
                pass
        return []

    def upsert_trade(self, trade: Dict[str, Any], all_trades: List[Dict[str, Any]]):
        if self.backend == "POSTGRES":
            try:
                with self._connect() as conn:
                    with conn.cursor() as cur:
                        cur.execute(
                            "INSERT INTO ep_trades (id, trade_date, mode, segment, payload, updated_at) "
                            "VALUES (%s,%s,%s,%s,%s::jsonb,NOW()) "
                            "ON CONFLICT (id) DO UPDATE SET payload=EXCLUDED.payload, updated_at=NOW()",
                            (trade["id"], trade.get("date", ""), trade.get("mode", ""), trade.get("segment", ""), json.dumps(trade))
                        )
                    conn.commit()
            except Exception as e:
                self.db_error = str(e)[:180]
        try:
            with open(self.json_path, "w", encoding="utf-8") as f:
                json.dump(all_trades[-1000:], f, indent=2)
        except Exception:
            pass


class UnifiedTradeEngine:
    def __init__(self, om: MStockOrderManager):
        self.om = om
        self.lock = threading.RLock()
        self.store = TradeStore(TRADES_FILE)
        self.live_auto_equity = False
        self.live_auto_option = False
        self.kill_switched = bool(load_settings().get("killSwitched", False))
        self.reject_cooldowns: Dict[str, float] = {}
        self.opt_sl_cooldowns: Dict[str, float] = {}  # indexKey -> unblock_ts
        self.stk_opt_sl_cooldowns: Dict[str, float] = {}  # underlying sym -> unblock_ts
        self.signal_hold: Dict[str, Tuple[str, float]] = {}  # sym -> (side, first_seen_ts)
        self.last_flip: Dict[str, Tuple[str, float]] = {}    # sym -> (last_side, ts)
        self.alerts: List[Dict[str, str]] = []
        self.trades: List[Dict[str, Any]] = self.store.load_all()

    def _alert(self, msg: str):
        logger.error("ALERT: %s", msg)
        self.alerts.append({"ts": ist_str(), "msg": msg})
        self.alerts = self.alerts[-15:]

    def _set_kill(self, on: bool):
        self.kill_switched = on
        try:
            save_settings({"killSwitched": on})
        except Exception:
            pass

    def _set_cooldown(self, key: str, seconds: int = 300):
        self.reject_cooldowns[key.upper()] = time.time() + seconds

    def _in_cooldown(self, key: str) -> Tuple[bool, int]:
        rem = int(self.reject_cooldowns.get(key.upper(), 0.0) - time.time())
        return (rem > 0, max(0, rem))

    def _signal_confirmed_hold(self, key: str, side: str, settings: Dict[str, Any]) -> bool:
        """Requires signal to persist for signalHoldSec in live mode to filter 2s tick spikes."""
        if _CLOCK[0] is not None:
            return True  # Bypass real-time wait in backtest
        hold_s = int(settings.get("signalHoldSec", 15))
        if hold_s <= 0:
            return True
        now = time.time()
        prev = self.signal_hold.get(key)
        if not prev or prev[0] != side:
            self.signal_hold[key] = (side, now)
            return False
        return (now - prev[1]) >= hold_s

    def _check_flip_cooldown(self, key: str, side: str, settings: Dict[str, Any]) -> bool:
        """Blocks rapid BUY<->SELL whipsaw flips on the same symbol."""
        cd_min = int(settings.get("flipCooldownMin", 10))
        if cd_min <= 0:
            return True
        now_ts = now_ist().timestamp()
        prev = self.last_flip.get(key)
        if prev and prev[0] != side and (now_ts - prev[1]) < cd_min * 60:
            return False
        return True

    def _save(self, changed: Optional[Dict[str, Any]] = None):
        if changed:
            self.store.upsert_trade(changed, self.trades)

    @staticmethod
    def _levels(price: float, rps: float, side: str, rr1: float = 1.5, rr2: float = 2.5) -> Tuple[float, float, float]:
        d = 1.0 if side == "BUY" else -1.0
        return tick_round(price - d * rps), tick_round(price + d * rps * rr1), tick_round(price + d * rps * rr2)

    def _today(self, mode: str, segment: Optional[str] = None) -> List[Dict[str, Any]]:
        today = now_ist().strftime("%Y-%m-%d")
        return [t for t in self.trades if t.get("date") == today and t.get("mode") == mode and (not segment or t.get("segment") == segment)]

    def _today_pnl(self, mode: str, live_prices: Optional[Dict[str, float]] = None,
                   segment: Optional[str] = None, exclude_segment: Optional[str] = None) -> float:
        tot = 0.0
        for t in self._today(mode, segment):
            if exclude_segment and t.get("segment") == exclude_segment:
                continue
            if t["status"] == "CLOSED":
                tot += float(t.get("netPnl", 0.0))
            elif live_prices and t["priceKey"] in live_prices:
                lp = live_prices[t["priceKey"]]
                diff = (lp - t["entryPrice"]) if t["side"] == "BUY" else (t["entryPrice"] - lp)
                tot += float(t.get("realizedPnl", 0.0)) + diff * t["remQty"]
        return round2(tot)

    def _consec_losses(self, mode: str, segment: Optional[str] = None, exclude_segment: Optional[str] = None) -> int:
        closed = sorted(
            [t for t in self._today(mode, segment)
             if t["status"] == "CLOSED" and (not exclude_segment or t.get("segment") != exclude_segment)],
            key=lambda x: x.get("exitTime", "")
        )
        n = 0
        for t in reversed(closed):
            if float(t.get("netPnl", 0.0)) < 0:
                n += 1
            else:
                break
        return n

    def _tick(self, key: str) -> Dict[str, Any]:
        try:
            return dict(self.om.eng.live_ticks.get(key) or {})
        except Exception:
            return {}

    def _is_stale(self, key: str, settings: Dict[str, Any]) -> bool:
        ts = float(self._tick(key).get("ts", 0.0) or 0.0)
        return ts > 0 and (time.time() - ts) > float(settings.get("staleTickSec", 25))

    def _book_price(self, key: str, side: str, ref: float, settings: Dict[str, Any]) -> float:
        """Ask (BUY) / bid (SELL) from live depth. 0.0 = depth missing or implausible."""
        if not settings.get("demoUseBidAsk", True) or ref <= 0:
            return 0.0
        tk = self._tick(key)
        bid, ask = float(tk.get("bid", 0.0) or 0.0), float(tk.get("ask", 0.0) or 0.0)
        if bid <= 0 or ask < bid:
            return 0.0
        px = ask if side == "BUY" else bid
        return px if abs(px - ref) / ref <= 0.05 else 0.0

    def can_open(self, segment: str, sym: str, mode: str, settings: Dict[str, Any],
                 live_prices: Dict[str, float], under_sym: str = "") -> Tuple[bool, str]:
        if mode == "LIVE":
            if not LIVE_TRADING_ENABLED:
                return False, "LIVE disabled: server env LIVE_TRADING_ENABLED=true set korun."
            if self.kill_switched:
                return False, "Kill Switch active."
            if not is_market_open_ist():
                return False, "Market closed - LIVE order blocked."
            cd_on, cd_rem = self._in_cooldown(sym)
            if cd_on:
                return False, f"{sym} reject cooldown active ({cd_rem}s baki)."
        seg_today = self._today(mode, segment)
        open_seg = [t for t in seg_today if t["status"] == "OPEN"]
        u_key = (under_sym or sym).upper()
        if any(t["sym"] == sym or t.get("tradingsymbol") == sym or (segment == "STOCK_OPTION" and str(t.get("underSym", "")).upper() == u_key) for t in open_seg):
            return False, f"{u_key} agei open achhe."
        if segment in ("EQUITY", "STOCK_OPTION") and bool(settings.get("onePerSector", True)):
            my_sec = SECTOR_MAP.get(u_key, u_key)
            if any(SECTOR_MAP.get(str(t.get("underSym") or t["sym"]).upper(), str(t.get("underSym") or t["sym"]).upper()) == my_sec for t in open_seg):
                return False, f"Sector {my_sec}-e agei ekta position open achhe."
        if segment == "STOCK_OPTION":
            max_open = min(2, int(settings.get("maxOpenStockOption", 2)))
            max_day = int(settings.get("maxStockOptionTradesPerDay", 5))
        elif segment == "OPTION":
            max_open = min(2, int(settings.get("niftyMaxOpen", 2)))
            max_day = int(settings.get("maxOptionTradesPerDay", 3))
        else:
            max_open = min(2, int(settings.get("maxOpenEquity", 2)))
            max_day = int(settings.get("maxEquityTradesPerDay", 4))
        if len(open_seg) >= max_open:
            return False, f"Max open {segment} ({max_open}) full."
        if len(seg_today) >= max_day:
            return False, f"Daily max {segment} trades ({max_day}) sesh."
        if segment == "STOCK_OPTION":
            so_closed = [t for t in seg_today if t["status"] == "CLOSED"]
            so_pnl = round2(sum(float(t.get("netPnl", 0.0)) for t in so_closed))
            so_cap = abs(float(settings.get("stockOptDailyMaxLossRs", 3500.0)))
            if so_pnl <= -so_cap:
                return False, f"Stock Opt Daily Loss Lock hit (Rs {so_pnl})."
            so_losses = sum(1 for t in so_closed if float(t.get("netPnl", 0.0)) < 0)
            if so_losses >= int(settings.get("stockOptMaxSlPerDay", 2)):
                return False, f"Stock Opt Max Daily SL ({so_losses}) hit."
        else:
            if segment == "OPTION":
                opt_closed_pnl = round2(sum(float(t.get("netPnl", 0.0)) for t in seg_today if t["status"] == "CLOSED"))
                opt_cap = abs(float(settings.get("optionDailyMaxLossRs", 1500.0)))
                if opt_closed_pnl <= -opt_cap:
                    return False, f"Option Daily Loss Lock hit (Rs {opt_closed_pnl})."
            day_pnl = self._today_pnl(mode, live_prices, exclude_segment="STOCK_OPTION")
            if day_pnl <= -abs(float(settings.get("dailyMaxLossRs", 1500.0))):
                return False, f"Daily Max Loss Lock hit (Rs {day_pnl})."
            cl = self._consec_losses(mode, exclude_segment="STOCK_OPTION")
            if cl >= int(settings.get("maxConsecLosses", 3)):
                return False, f"{cl} consecutive losses - aaj r new entry nei."
        if mode == "LIVE":
            hp = self.om.has_open_position_for(sym)
            if hp is None:
                return False, "Broker position check failed - safety block."
            if hp:
                return False, f"m.Stock broker-e {sym} agei open achhe."
        return True, ""

    def _enter_live(self, exch: str, tsym: str, tok: str, side: str, qty: int, ref_px: float, segment: str) -> Dict[str, Any]:
        st = load_settings()
        buf = float(st.get("entryBufferOptPct" if segment in ("OPTION", "STOCK_OPTION") else "entryBufferEqPct", 0.5)) / 100.0
        lim = tick_round(ref_px * (1 + buf) if side == "BUY" else ref_px * (1 - buf))
        res = self.om.place_order(exch, tsym, tok, side, qty, "LIMIT", price=lim)
        if not res.get("ok"):
            return res
        oid = res.get("orderId", "")
        fv = self.om.verify_order_fill(oid, ref_px, attempts=6, delay_s=0.5)
        if fv["status"] == "FILLED":
            return {"ok": True, "orderId": oid, "fillPrice": fv["fillPrice"], "qty": qty, "verified": True}
        if fv["status"] == "REJECTED":
            return {"ok": False, "error": f"m.Stock Rejected: {fv['reason']}", "rejected": True}
        self.om.cancel_order(oid)
        time.sleep(0.4)
        fv2 = self.om.verify_order_fill(oid, ref_px, attempts=2, delay_s=0.4)
        if fv2["status"] == "FILLED":
            return {"ok": True, "orderId": oid, "fillPrice": fv2["fillPrice"], "qty": qty, "verified": True}
        known, bq = self.om.broker_net_qty(tsym)
        if known and bq != 0 and (bq > 0) == (side == "BUY"):
            return {"ok": True, "orderId": oid, "fillPrice": fv2["fillPrice"] or ref_px, "qty": abs(bq), "verified": False, "partial": True}
        if not known:
            self._alert(f"Entry {tsym}: fill status UNKNOWN - m.Stock app-e position check korun!")
            self._set_kill(True)
            return {"ok": False, "error": "Entry status unknown (broker check failed). Kill-switch ON.", "unknown": True}
        return {"ok": False, "error": "Entry limit ~4s-e fill hoyni; cancel kora hoyeche.", "notfilled": True}

    def _exit_live(self, t: Dict[str, Any], qty: int, ref_px: float) -> Dict[str, Any]:
        exit_s = "SELL" if t["side"] == "BUY" else "BUY"
        st = load_settings()
        base = float(st.get("entryBufferOptPct" if t["segment"] in ("OPTION", "STOCK_OPTION") else "entryBufferEqPct", 0.5)) / 100.0
        for attempt in range(4):
            if attempt < 3:
                buf = base * (1 + attempt * 1.5)
                lim = max(0.05, tick_round(ref_px * (1 - buf) if exit_s == "SELL" else ref_px * (1 + buf)))
                res = self.om.place_order(t["exchange"], t["tradingsymbol"], t["symboltoken"], exit_s, qty, "LIMIT", price=lim)
            else:
                res = self.om.place_order(t["exchange"], t["tradingsymbol"], t["symboltoken"], exit_s, qty, "MARKET")
            if not res.get("ok"):
                time.sleep(0.3)
                continue
            oid = res.get("orderId", "")
            fv = self.om.verify_order_fill(oid, ref_px, attempts=4, delay_s=0.4)
            if fv["status"] == "FILLED":
                return {"ok": True, "fillPrice": fv["fillPrice"]}
            self.om.cancel_order(oid)
            time.sleep(0.3)
            fv2 = self.om.verify_order_fill(oid, ref_px, attempts=1)
            if fv2["status"] == "FILLED":
                return {"ok": True, "fillPrice": fv2["fillPrice"]}
        known, bq = self.om.broker_net_qty(t["tradingsymbol"])
        if known and bq == 0:
            return {"ok": True, "fillPrice": ref_px, "reconciled": True}
        return {"ok": False}

    def _place_protective_sl(self, t: Dict[str, Any]) -> bool:
        st = load_settings()
        exit_s = "SELL" if t["side"] == "BUY" else "BUY"
        buf = float(st.get("slLimitBufOptPct" if t["segment"] in ("OPTION", "STOCK_OPTION") else "slLimitBufEqPct", 1.0)) / 100.0
        trig = tick_round(t["currSl"])
        lim = max(0.05, tick_round(trig * (1 - buf) if exit_s == "SELL" else trig * (1 + buf)))
        for _ in range(3):
            res = self.om.place_order(t["exchange"], t["tradingsymbol"], t["symboltoken"], exit_s,
                                      int(t["remQty"]), "STOPLOSS_LIMIT", price=lim, trigger_price=trig)
            if res.get("ok") and res.get("orderId"):
                t["slOrderId"] = res["orderId"]
                return True
            time.sleep(0.4)
        t["slOrderId"] = ""
        return False

    def _resync_sl(self, t: Dict[str, Any]) -> bool:
        st = load_settings()
        exit_s = "SELL" if t["side"] == "BUY" else "BUY"
        buf = float(st.get("slLimitBufOptPct" if t["segment"] in ("OPTION", "STOCK_OPTION") else "slLimitBufEqPct", 1.0))
        if t.get("slOrderId"):
            r = self.om.modify_sl_order(t["slOrderId"], t["exchange"], t["tradingsymbol"],
                                        t["symboltoken"], exit_s, int(t["remQty"]), t["currSl"], buf)
            if r.get("ok"):
                return True
            self.om.cancel_order(t["slOrderId"])
        ok = self._place_protective_sl(t)
        if not ok:
            self._alert(f"{t['sym']}: broker SL re-place FAILED - app-side SL monitoring only!")
        return ok

    def _reconcile_live(self, t: Dict[str, Any], now_ts: float):
        t["lastRecon"] = now_ts
        if not t.get("slOrderId"):
            return
        fv = self.om.verify_order_fill(t["slOrderId"], 0.0, attempts=1)
        if fv["status"] == "FILLED" and fv["fillPrice"] > 0:
            self._finalize(t, fv["fillPrice"], "BROKER SL HIT")

    def _gate_custom(self, cap, settings, key):
        try:
            c = float(cap or settings.get(key, 25000.0))
        except Exception:
            c = float(settings.get(key, 25000.0))
        return float(max(1000.0, min(c, HARD_MAX_CAPITAL)))

    def open_equity_trade(self, st: Dict[str, Any], mode: str, settings: Dict[str, Any], source: str = "AUTO",
                          custom_cap: Optional[float] = None, custom_lev: Optional[int] = None) -> Dict[str, Any]:
        with self.lock:
            sym, side = st["sym"].upper(), st["side"].upper()
            if side not in ("BUY", "SELL"):
                return {"ok": False, "error": "Signal WAIT."}
            if side == "BUY" and not settings.get("allowBuy", True):
                return {"ok": False, "error": "BUY disabled."}
            if side == "SELL" and not settings.get("allowSell", True):
                return {"ok": False, "error": "SELL disabled."}
            if source == "AUTO" and not self._check_flip_cooldown(sym, side, settings):
                return {"ok": False, "error": f"{sym} flip cooldown active."}
            if self._is_stale(sym, settings):
                return {"ok": False, "error": f"{sym} price stale - entry skip."}
            price = float(st["price"])
            rps = max(0.5, float(st.get("riskPerShare") or abs(price - float(st["stopLoss"]))))
            ok_g, rsn = self.can_open("EQUITY", sym, mode, settings, {sym: price})
            if not ok_g:
                return {"ok": False, "error": rsn}
            cap = self._gate_custom(custom_cap, settings, "tradeCapital")
            try:
                lev = int(custom_lev or settings.get("leverage", 5))
            except Exception:
                lev = 5
            qty = calc_equity_qty(cap, lev, price, rps, float(settings.get("riskPerTradePct", 1.5)),
                                  float(settings.get("marginBufferPct", 0.88)))["qty"]
            if qty <= 0:
                return {"ok": False, "error": f"Insufficient capital/buying power for {sym}."}
            entry_oid, fill_verified = "", False
            info = self.om.eng.tokens.get(sym, {"symbol": f"{sym}-EQ", "token": ""})
            if mode == "LIVE":
                if not info.get("token"):
                    return {"ok": False, "error": f"{sym} token paoa jayni."}
                er = self._enter_live("NSE", info["symbol"], info["token"], side, qty, price, "EQUITY")
                if not er.get("ok"):
                    self._set_cooldown(sym, 60 if er.get("notfilled") else 300)
                    return er
                entry_oid, fill_verified, qty = er.get("orderId", ""), bool(er.get("verified")), int(er.get("qty", qty))
                if er.get("fillPrice", 0) > 0:
                    price = float(er["fillPrice"])
            else:
                slip = price * float(settings.get("demoSlipEqPct", 0.03)) / 100.0
                price = price + slip if side == "BUY" else price - slip
            sl, t1, t2 = self._levels(price, rps, side, float(settings.get("rrTarget1", 1.5)), float(settings.get("rrTarget2", 2.5)))
            dt = now_ist()
            tr = {
                "id": f"EQ-{mode[0]}-{int(dt.timestamp() * 1000)}", "date": dt.strftime("%Y-%m-%d"),
                "entryTime": dt.strftime("%H:%M:%S"), "exitTime": "", "openTs": dt.timestamp(),
                "mode": mode, "segment": "EQUITY", "source": source, "exchange": "NSE",
                "sym": sym, "tradingsymbol": info["symbol"], "symboltoken": info["token"],
                "priceKey": sym, "side": side, "qty": qty, "remQty": qty, "lotSize": 1,
                "leverageLabel": f"{lev}x MIS", "entryPrice": round2(price), "peakPrice": round2(price),
                "initSl": round2(sl), "currSl": round2(sl), "t1": round2(t1), "t2": round2(t2),
                "riskPerShare": round2(rps), "prob": st.get("prob", 0), "beMoved": False, "t1Booked": False,
                "orders": 1, "lastLp": round2(price), "realizedPnl": 0.0, "grossPnl": 0.0, "charges": 0.0,
                "netPnl": 0.0, "exitPrice": 0.0, "exitReason": "", "status": "OPEN",
                "entryOrderId": entry_oid, "slOrderId": "", "fillVerified": fill_verified
            }
            self.trades.append(tr)
            self.last_flip[sym] = (side, dt.timestamp())
            self._save(tr)
            if mode == "LIVE" and not self._place_protective_sl(tr):
                self._alert(f"{sym}: broker SL place FAILED - flattening position")
                if not self._close(tr, price, "SL PLACE FAIL", slip=False):
                    self._set_kill(True)
                return {"ok": False, "error": "Broker SL place hoyni - position exit kora hocche."}
            self._save(tr)
            return {"ok": True, "trade": tr, "message": f"{mode} EQUITY {side} {qty} {sym} @ Rs {round2(price)}"}

    def open_option_trade(self, opt_sig: Dict[str, Any], mode: str, settings: Dict[str, Any], source: str = "AUTO",
                          custom_cap: Optional[float] = None, custom_lots: Optional[int] = None) -> Dict[str, Any]:
        with self.lock:
            opt_side = opt_sig.get("side", "WAIT")
            if opt_side not in ("CALL", "PUT"):
                return {"ok": False, "error": "Option signal WAIT."}
            ik = opt_sig.get("indexKey", "NIFTY")
            allow_opt = {x.strip().upper() for x in str(settings.get("optionTradeIndices", "NIFTY,BANKNIFTY")).split(",") if x.strip()}
            if source == "AUTO" and allow_opt and ik.upper() not in allow_opt:
                return {"ok": False, "error": f"{ik} auto option disabled."}
            if source == "AUTO":
                sl_rem = int(self.opt_sl_cooldowns.get(ik.upper(), 0.0) - now_ist().timestamp())
                if sl_rem > 0:
                    return {"ok": False, "error": f"{ik} SL cooldown active ({(sl_rem + 59) // 60}m baki)."}
            if source == "AUTO" and not self._check_flip_cooldown(ik, opt_side, settings):
                return {"ok": False, "error": f"{ik} flip cooldown active."}
            exch = opt_sig.get("optExch", "NFO")
            strike_sym = opt_sig.get("tradingsymbol") or opt_sig.get("strikeName", "INDEX_OPT")
            opt_key = opt_sig.get("optKey", "")
            opt_ltp = float(opt_sig.get("optLtp", 0.0))
            opt_sl = float(opt_sig.get("optSl", 0.0))
            if opt_ltp <= 5.0 or opt_sl <= 0:
                return {"ok": False, "error": "Live option premium ready noy."}
            if self._is_stale(opt_key, settings):
                return {"ok": False, "error": "Option price stale - entry skip."}
            open_n = [t for t in self._today(mode, "OPTION") if t["status"] == "OPEN"]
            if open_n:
                if any(t.get("optType") != opt_side for t in open_n):
                    return {"ok": False, "error": "Opposite NIFTY position open - hedge entry blocked."}
                if not all(t.get("beMoved") for t in open_n):
                    return {"ok": False, "error": "1st NIFTY trade breakeven-safe na howa porjonto 2nd entry nei."}
            ok_g, rsn = self.can_open("OPTION", strike_sym, mode, settings, {opt_key: opt_ltp})
            if not ok_g:
                return {"ok": False, "error": rsn}
            cap = self._gate_custom(custom_cap, settings, "optionCapital")
            lot_sz = int(opt_sig.get("lotSize", 65))
            sl_pts = max(5.0, opt_ltp - opt_sl)
            try:
                lots_req = int(custom_lots or settings.get("optionMaxLots", 2))
            except Exception:
                lots_req = int(settings.get("optionMaxLots", 2))
            lots_req = max(1, min(lots_req, HARD_MAX_LOTS))
            sz = calc_option_lots(cap, opt_ltp, sl_pts, lot_sz, float(settings.get("optionRiskPct", 2.0)), lots_req)
            qty = sz["qty"]
            if qty <= 0:
                return {"ok": False, "error": f"Capital Rs {cap}-e 1 lot ({lot_sz} @ Rs {opt_ltp}) hochhe na."}
            entry_oid, fill_verified = "", False
            sym_tok = opt_sig.get("symboltoken", "")
            if mode == "LIVE":
                if not sym_tok:
                    return {"ok": False, "error": "Option token paoa jayni."}
                er = self._enter_live(exch, strike_sym, sym_tok, "BUY", qty, opt_ltp, "OPTION")
                if not er.get("ok"):
                    self._set_cooldown(strike_sym, 60 if er.get("notfilled") else 300)
                    return er
                entry_oid, fill_verified, qty = er.get("orderId", ""), bool(er.get("verified")), int(er.get("qty", qty))
                lots_eff = max(1, qty // lot_sz)
                if er.get("fillPrice", 0) > 0:
                    opt_ltp = float(er["fillPrice"])
            else:
                opt_ltp = self._book_price(opt_key, "BUY", opt_ltp, settings) or (opt_ltp + float(settings.get("demoSlipOptPts", 1.0)))
                lots_eff = sz["lots"]
            opt_sl = tick_round(max(0.05, opt_ltp - sl_pts))
            opt_t1 = tick_round(opt_ltp + max(14.0, sl_pts * float(settings.get("optFastT1Mult", 1.25))))
            opt_t2 = tick_round(opt_ltp + sl_pts * float(settings.get("rrTarget2", 2.5)))
            dt = now_ist()
            pkey = "OPTC_" + str(sym_tok or strike_sym)      # contract-specific price key
            try:
                _eng = self.om.eng
                _ti = dict(_eng.tokens.get(opt_key, {}))
                with _eng.lock:
                    _eng.tokens[pkey] = {"token": sym_tok, "exch": exch, "symbol": strike_sym, "strike": _ti.get("strike", 0),
                                         "optType": _ti.get("optType", "CE" if opt_side == "CALL" else "PE"), "lotSize": lot_sz,
                                         "under": opt_sig.get("indexKey", "NIFTY")}
            except Exception: pass
            tr = {
                "id": f"OPT-{mode[0]}-{int(dt.timestamp() * 1000)}", "date": dt.strftime("%Y-%m-%d"),
                "entryTime": dt.strftime("%H:%M:%S"), "exitTime": "", "openTs": dt.timestamp(),
                "mode": mode, "segment": "OPTION", "source": source, "exchange": exch,
                "indexKey": ik, "expiryLabel": opt_sig.get("expiryLabel", ""),
                "sym": opt_sig.get("strikeName", strike_sym), "tradingsymbol": strike_sym, "symboltoken": sym_tok,
                "priceKey": pkey, "side": "BUY", "optType": opt_side, "qty": qty, "remQty": qty, "lotSize": lot_sz,
                "leverageLabel": f"{lots_eff} Lot ({qty})", "entryPrice": round2(opt_ltp), "peakPrice": round2(opt_ltp),
                "initSl": round2(opt_sl), "currSl": round2(opt_sl), "t1": round2(opt_t1), "t2": round2(opt_t2),
                "riskPerShare": round2(sl_pts),
                "dynBePts": round2(max(8.0, sl_pts * float(settings.get("optQuickBeMult", 0.80)))),
                "dynTrailPts": round2(max(6.0, sl_pts * float(settings.get("optPeakTrailMult", 0.60)))),
                "prob": opt_sig.get("activeProb", 0), "beMoved": False, "t1Booked": False,
                "orders": 1, "lastLp": round2(opt_ltp), "realizedPnl": 0.0, "grossPnl": 0.0, "charges": 0.0,
                "netPnl": 0.0, "exitPrice": 0.0, "exitReason": "", "status": "OPEN",
                "entryOrderId": entry_oid, "slOrderId": "", "fillVerified": fill_verified
            }
            self.trades.append(tr)
            self.last_flip[ik] = (opt_side, dt.timestamp())
            self._save(tr)
            if mode == "LIVE" and not self._place_protective_sl(tr):
                self._alert(f"{tr['sym']}: broker SL place FAILED - flattening position")
                if not self._close(tr, opt_ltp, "SL PLACE FAIL", slip=False):
                    self._set_kill(True)
                return {"ok": False, "error": "Broker SL place hoyni - position exit kora hocche."}
            self._save(tr)
            return {"ok": True, "trade": tr, "message": f"{mode} {ik} BUY {lots_eff} Lot {tr['sym']} @ Rs {round2(opt_ltp)}"}

    def open_stock_option_trade(self, so_sig: Dict[str, Any], mode: str, settings: Dict[str, Any], source: str = "AUTO") -> Dict[str, Any]:
        """Opens Fixed 1-Lot Stock ATM Option trade (DEMO-first) with completely separate book & 45m per-stock cooldown."""
        with self.lock:
            opt_side = so_sig.get("side", "WAIT")
            if opt_side not in ("CALL", "PUT"):
                return {"ok": False, "error": "Stock Option signal WAIT."}
            under = str(so_sig.get("sym", "")).upper()
            if not under:
                return {"ok": False, "error": "Underlying symbol missing."}
            if source == "AUTO":
                sl_rem = int(self.stk_opt_sl_cooldowns.get(under, 0.0) - now_ist().timestamp())
                if sl_rem > 0:
                    return {"ok": False, "error": f"{under} Stock Opt SL cooldown active ({(sl_rem + 59) // 60}m baki)."}
                if not self._check_flip_cooldown("SO_" + under, opt_side, settings):
                    return {"ok": False, "error": f"{under} flip cooldown active."}
            exch = so_sig.get("optExch", "NFO")
            strike_sym = so_sig.get("tradingsymbol") or so_sig.get("strikeName", f"{under}_ATM")
            opt_key = so_sig.get("optKey", "")
            opt_ltp = float(so_sig.get("optLtp", 0.0))
            opt_sl = float(so_sig.get("optSl", 0.0))
            lot_sz = int(so_sig.get("lotSize", 0))
            if opt_ltp <= 1.0 or opt_sl <= 0 or lot_sz <= 0:
                return {"ok": False, "error": "Live Stock Option premium/lot ready noy."}
            ok_g, rsn = self.can_open("STOCK_OPTION", strike_sym, mode, settings, {opt_key: opt_ltp}, under_sym=under)
            if not ok_g:
                return {"ok": False, "error": rsn}
            if self._is_stale(opt_key, settings):
                return {"ok": False, "error": f"{under} option price stale - entry skip."}
            lots_eff = 1
            qty = lot_sz * lots_eff
            sl_pts = max(1.0, opt_ltp - opt_sl)
            entry_oid, fill_verified = "", False
            sym_tok = so_sig.get("symboltoken", "")
            if mode == "LIVE":
                if not sym_tok:
                    return {"ok": False, "error": "Stock Option token paoa jayni."}
                er = self._enter_live(exch, strike_sym, sym_tok, "BUY", qty, opt_ltp, "STOCK_OPTION")
                if not er.get("ok"):
                    self._set_cooldown(strike_sym, 60 if er.get("notfilled") else 300)
                    return er
                entry_oid, fill_verified, qty = er.get("orderId", ""), bool(er.get("verified")), int(er.get("qty", qty))
                if er.get("fillPrice", 0) > 0:
                    opt_ltp = float(er["fillPrice"])
            else:
                opt_ltp = self._book_price(opt_key, "BUY", opt_ltp, settings) or (opt_ltp + min(float(settings.get("demoSlipOptPts", 1.0)), round2(opt_ltp * 0.006)))
            opt_sl = tick_round(max(0.05, opt_ltp - sl_pts))
            opt_t1 = tick_round(opt_ltp + max(2.0, sl_pts * float(settings.get("optFastT1Mult", 1.25))))
            opt_t2 = tick_round(opt_ltp + sl_pts * float(settings.get("rrTarget2", 2.5)))
            dt = now_ist()
            pkey = "OPTC_" + str(sym_tok or strike_sym)
            try:
                _eng = self.om.eng
                _ti = dict(_eng.tokens.get(opt_key, {}))
                with _eng.lock:
                    _eng.tokens[pkey] = {
                        "token": sym_tok, "exch": exch, "symbol": strike_sym, "strike": _ti.get("strike", so_sig.get("strike", 0)),
                        "optType": _ti.get("optType", "CE" if opt_side == "CALL" else "PE"), "lotSize": lot_sz,
                        "under": under, "isStockOpt": True
                    }
            except Exception:
                pass
            tr = {
                "id": f"SO-{mode[0]}-{int(dt.timestamp() * 1000)}", "date": dt.strftime("%Y-%m-%d"),
                "entryTime": dt.strftime("%H:%M:%S"), "exitTime": "", "openTs": dt.timestamp(),
                "mode": mode, "segment": "STOCK_OPTION", "source": source, "exchange": exch,
                "underSym": under, "expiryLabel": so_sig.get("expiryLabel", ""),
                "sym": so_sig.get("strikeName", strike_sym), "tradingsymbol": strike_sym, "symboltoken": sym_tok,
                "priceKey": pkey, "side": "BUY", "optType": opt_side, "qty": qty, "remQty": qty, "lotSize": lot_sz,
                "leverageLabel": f"1 Lot ({qty})", "entryPrice": round2(opt_ltp), "peakPrice": round2(opt_ltp),
                "initSl": round2(opt_sl), "currSl": round2(opt_sl), "t1": round2(opt_t1), "t2": round2(opt_t2),
                "riskPerShare": round2(sl_pts),
                "dynBePts": round2(max(1.5, sl_pts * float(settings.get("optQuickBeMult", 0.80)))),
                "dynTrailPts": round2(max(1.2, sl_pts * float(settings.get("optPeakTrailMult", 0.60)))),
                "prob": so_sig.get("activeProb", 0), "beMoved": False, "t1Booked": False,
                "orders": 1, "lastLp": round2(opt_ltp), "realizedPnl": 0.0, "grossPnl": 0.0, "charges": 0.0,
                "netPnl": 0.0, "exitPrice": 0.0, "exitReason": "", "status": "OPEN",
                "entryOrderId": entry_oid, "slOrderId": "", "fillVerified": fill_verified
            }
            self.trades.append(tr)
            self.last_flip["SO_" + under] = (opt_side, dt.timestamp())
            self._save(tr)
            if mode == "LIVE" and not self._place_protective_sl(tr):
                self._alert(f"{tr['sym']}: broker SL place FAILED - flattening position")
                if not self._close(tr, opt_ltp, "SL PLACE FAIL", slip=False):
                    self._set_kill(True)
                return {"ok": False, "error": "Broker SL place hoyni - position exit kora hocche."}
            self._save(tr)
            return {"ok": True, "trade": tr, "message": f"{mode} STKOPT BUY 1 Lot {tr['sym']} @ Rs {round2(opt_ltp)}"}

    def _finalize(self, t: Dict[str, Any], exit_px: float, reason: str):
        dt = now_ist()
        rem = int(t["remQty"])
        diff = (exit_px - t["entryPrice"]) if t["side"] == "BUY" else (t["entryPrice"] - exit_px)
        gross = round2(float(t.get("realizedPnl", 0.0)) + diff * rem)
        b_val = t["entryPrice"] * t["qty"] if t["side"] == "BUY" else exit_px * t["qty"]
        s_val = exit_px * t["qty"] if t["side"] == "BUY" else t["entryPrice"] * t["qty"]
        brk = float(load_settings().get("brokeragePerOrder", 10.0))
        chg = est_charges(t["segment"], b_val, s_val, orders=int(t.get("orders", 1)) + (1 if rem > 0 else 0), brokerage=brk)
        net_pnl = round2(gross - chg)
        t.update({
            "remQty": 0, "exitPrice": round2(exit_px), "exitTime": dt.strftime("%H:%M:%S"),
            "exitReason": reason, "grossPnl": gross, "charges": chg, "netPnl": net_pnl, "status": "CLOSED"
        })
        if t.get("segment") == "OPTION" and net_pnl < 0:      # v3.4: profit trail-SL exits must NOT block the index
            cd_m = int(load_settings().get("optSlCooldownMin", 45))
            if cd_m > 0:
                ik = str(t.get("indexKey") or "NIFTY").upper()
                self.opt_sl_cooldowns[ik] = dt.timestamp() + cd_m * 60
        elif t.get("segment") == "STOCK_OPTION" and net_pnl < 0:
            cd_m = int(load_settings().get("stockOptSlCooldownMin", 45))
            if cd_m > 0:
                us = str(t.get("underSym") or t.get("sym") or "").upper()
                self.stk_opt_sl_cooldowns[us] = dt.timestamp() + cd_m * 60
        self._save(t)

    def _close(self, t: Dict[str, Any], exit_px: float, reason: str, slip: bool = True) -> bool:
        rem = int(t["remQty"])
        if t["mode"] == "LIVE" and rem > 0:
            if time.time() < float(t.get("nextExitTry", 0.0)):
                return False
            if t.get("slOrderId"):
                fv = self.om.verify_order_fill(t["slOrderId"], 0.0, attempts=1)
                if fv["status"] == "FILLED" and fv["fillPrice"] > 0:
                    self._finalize(t, fv["fillPrice"], "BROKER SL HIT")
                    return True
                self.om.cancel_order(t["slOrderId"])
            known, bq = self.om.broker_net_qty(t["tradingsymbol"])
            send_qty = rem
            if known:
                if bq == 0:
                    self._finalize(t, exit_px, reason + " (broker flat)")
                    return True
                send_qty = min(rem, abs(bq))
            xr = self._exit_live(t, send_qty, exit_px)
            if not xr.get("ok"):
                t["exitFailed"] = int(t.get("exitFailed", 0)) + 1
                t["nextExitTry"] = time.time() + 15
                self._alert(f"{t['sym']}: EXIT FAILED ({reason}) attempt {t['exitFailed']} - m.Stock app-e exit korun!")
                if not t.get("slOrderId") or t["exitFailed"] == 1:
                    self._place_protective_sl(t)
                self._save(t)
                return False
            exit_px = float(xr.get("fillPrice") or exit_px)
        elif t["mode"] == "DEMO" and slip:
            st = load_settings()
            exit_s = "SELL" if t["side"] == "BUY" else "BUY"
            sp = (min(float(st.get("demoSlipOptPts", 1.0)), round2(exit_px * 0.006)) if t["segment"] == "STOCK_OPTION"
                  else (float(st.get("demoSlipOptPts", 1.0)) if t["segment"] == "OPTION"
                  else exit_px * float(st.get("demoSlipEqPct", 0.03)) / 100.0))
            book = self._book_price(t["priceKey"], exit_s, exit_px, st) if t["segment"] != "EQUITY" else 0.0
            if book > 0:
                exit_px = min(exit_px, book) if exit_s == "SELL" else max(exit_px, book)
            else:
                exit_px = max(0.05, exit_px - sp if exit_s == "SELL" else exit_px + sp)
        self._finalize(t, exit_px, reason)
        return True

    def manage_open(self, live_prices: Dict[str, float], ema9_map: Dict[str, float],
                    settings: Dict[str, Any], mkt_open: bool, now_ts_override: Optional[float] = None):
        dt = now_ist()
        mins = dt.hour * 60 + dt.minute
        now_ts = now_ts_override or dt.timestamp()
        try:
            sq_h, sq_m = map(int, str(settings.get("squareOffTime", "15:15")).split(":"))
            sq_min = sq_h * 60 + sq_m
        except Exception:
            sq_min = 15 * 60 + 15
        be_mult = float(settings.get("optQuickBeMult", 0.80))
        trail_mult = float(settings.get("optPeakTrailMult", 0.60))
        theta_stop_sec = int(settings.get("optThetaStopMin", 20)) * 60
        enable_partial = bool(settings.get("enablePartialT1", True))
        today_s = dt.strftime("%Y-%m-%d")

        with self.lock:
            for t in list(self.trades):
                if t["status"] != "OPEN":
                    continue
                lp = live_prices.get(t["priceKey"], 0.0)
                is_buy = t["side"] == "BUY"
                if t["date"] != today_s and not ALLOW_CLOSED_SIGNALS:
                    self._close(t, lp or t["entryPrice"], "PREV-DAY SQOFF")
                    continue
                if lp <= 0:
                    continue
                if t["mode"] == "LIVE" and now_ts - float(t.get("lastRecon", 0.0)) > 15:
                    self._reconcile_live(t, now_ts)
                    if t["status"] != "OPEN":
                        continue
                rps = max(0.5, float(t["riskPerShare"]))
                quick_be_pts = float(t.get("dynBePts") or max(8.0, rps * be_mult))
                peak_trail_pts = float(t.get("dynTrailPts") or max(6.0, rps * trail_mult))
                prev = float(t.get("lastLp", t["entryPrice"]))
                t["lastLp"] = lp
                if is_buy and lp > float(t.get("peakPrice", t["entryPrice"])):
                    t["peakPrice"] = round2(lp)
                elif (not is_buy) and lp < float(t.get("peakPrice", t["entryPrice"])):
                    t["peakPrice"] = round2(lp)

                if mins >= sq_min:
                    self._close(t, lp, "3:15 SQOFF")
                    continue

                sl = float(t["currSl"])
                if (is_buy and lp <= sl) or ((not is_buy) and lp >= sl):
                    crossed = (prev > sl >= lp) if is_buy else (prev < sl <= lp)
                    px = sl if (crossed and t["mode"] == "LIVE") else (min(lp, sl) if is_buy else max(lp, sl))   # v3.7: DEMO fills gap-through price
                    rsn = "PEAK TRAIL SL" if (t["segment"] in ("OPTION", "STOCK_OPTION") and t["beMoved"]) else (
                        "TRAIL SL" if t["t1Booked"] else (
                            "PROFIT LOCK SL" if (t["segment"] == "EQUITY" and int(t.get("lockStage", 0)) >= 2)
                            else ("BREAKEVEN" if t["beMoved"] else "SL HIT")
                        )
                    )
                    self._close(t, px, rsn)
                    continue

                if (is_buy and lp >= t["t2"]) or ((not is_buy) and lp <= t["t2"]):
                    self._close(t, t["t2"], "TARGET 2", slip=False)
                    continue

                if t["segment"] in ("OPTION", "STOCK_OPTION") and (not t["beMoved"]) and (now_ts - float(t.get("openTs", now_ts))) >= theta_stop_sec:
                    if lp < t["entryPrice"] + quick_be_pts * 0.7:
                        self._close(t, lp, "THETA TIME-STOP")
                        continue

                if (not t["t1Booked"]) and ((is_buy and lp >= t["t1"]) or ((not is_buy) and lp <= t["t1"])):
                    bq = 0
                    if enable_partial:
                        ls = int(t.get("lotSize", 1))
                        bq = ((t["remQty"] // (2 * ls)) * ls) if (t["segment"] in ("OPTION", "STOCK_OPTION") and t["remQty"] >= 2 * ls) else (
                            max(1, t["remQty"] // 2) if (t["segment"] == "EQUITY" and t["remQty"] >= 2) else 0
                        )
                    fill = t["t1"]
                    if bq > 0:
                        if t["mode"] == "LIVE":
                            xr = self._exit_live(t, bq, lp)
                            if not xr.get("ok"):
                                self._alert(f"{t['sym']}: T1 partial exit failed - retrying")
                                continue
                            fill = float(xr.get("fillPrice") or t["t1"])
                        diff = (fill - t["entryPrice"]) if is_buy else (t["entryPrice"] - fill)
                        t["realizedPnl"] = round2(float(t.get("realizedPnl", 0.0)) + diff * bq)
                        t["remQty"] -= bq
                        t["orders"] = int(t.get("orders", 1)) + 1
                        t["t1Qty"], t["t1Price"], t["t1Time"] = bq, round2(fill), now_ist().strftime("%H:%M:%S")
                    t["t1Booked"] = True
                    t["beMoved"] = True
                    new_sl = tick_round(
                        max(t["currSl"], t["peakPrice"] - peak_trail_pts) if t["segment"] in ("OPTION", "STOCK_OPTION")
                        else (t["entryPrice"] + (rps * 0.35 if is_buy else -rps * 0.35))
                    )
                    if (is_buy and new_sl < lp) or ((not is_buy) and new_sl > lp):
                        t["currSl"] = new_sl
                    if t["mode"] == "LIVE":
                        self._resync_sl(t)
                    self._save(t)

                if t["segment"] == "EQUITY" and not t["t1Booked"] and bool(settings.get("enableEquityProfitLock", False)):
                    fav = (lp - t["entryPrice"]) if is_buy else (t["entryPrice"] - lp)
                    stage = int(t.get("lockStage", 0))
                    s1_trig = clamp(rps * 0.50, t["entryPrice"] * 0.0015, t["entryPrice"] * 0.0020)
                    s2_trig = clamp(rps * 0.85, t["entryPrice"] * 0.0028, t["entryPrice"] * 0.0032)
                    new_sl = None
                    if stage < 2 and fav >= s2_trig:
                        buf = t["entryPrice"] * 0.0018
                        new_sl = tick_round(t["entryPrice"] + buf if is_buy else t["entryPrice"] - buf)
                        t["lockStage"] = 2
                        t["beMoved"] = True
                    elif stage < 1 and fav >= s1_trig:
                        buf = t["entryPrice"] * 0.0010
                        new_sl = tick_round(t["entryPrice"] + buf if is_buy else t["entryPrice"] - buf)
                        t["lockStage"] = 1
                        t["beMoved"] = True
                    if new_sl is not None and ((is_buy and new_sl > t["currSl"] and new_sl < lp) or ((not is_buy) and new_sl < t["currSl"] and new_sl > lp)):
                        t["currSl"] = new_sl
                        if t["mode"] == "LIVE":
                            self._resync_sl(t)
                        self._save(t)
                elif not t["beMoved"]:
                    be_trig = (t["entryPrice"] + min(rps, quick_be_pts)) if t["segment"] in ("OPTION", "STOCK_OPTION") else (
                        (t["entryPrice"] + rps) if is_buy else (t["entryPrice"] - rps)
                    )
                    if (is_buy and lp >= be_trig) or ((not is_buy) and lp <= be_trig):
                        be_pad = min(2.0, round2(rps * 0.15)) if t["segment"] == "STOCK_OPTION" else 2.0
                        t["currSl"] = tick_round(t["entryPrice"] + be_pad) if t["segment"] in ("OPTION", "STOCK_OPTION") else round2(t["entryPrice"])
                        t["beMoved"] = True
                        if t["mode"] == "LIVE":
                            self._resync_sl(t)
                        self._save(t)

                if t["segment"] in ("OPTION", "STOCK_OPTION") and t["beMoved"] and t["remQty"] > 0:
                    cand_sl = tick_round(float(t["peakPrice"]) - peak_trail_pts)
                    if cand_sl > t["currSl"] and cand_sl < lp:
                        t["currSl"] = cand_sl
                        if t["mode"] == "LIVE":
                            self._resync_sl(t)
                        self._save(t)
                elif t["segment"] == "EQUITY" and t["t1Booked"] and t["remQty"] > 0:
                    e9 = ema9_map.get(t["sym"], 0.0)
                    if e9 > 0 and ((is_buy and e9 > t["currSl"] and e9 < lp) or ((not is_buy) and e9 < t["currSl"] and e9 > lp)):
                        t["currSl"] = tick_round(e9)
                        if t["mode"] == "LIVE":
                            self._resync_sl(t)
                        self._save(t)

    def auto_run(self, stocks: List[Dict[str, Any]], best_opt: Dict[str, Any], settings: Dict[str, Any],
                 mkt_open: bool, stock_opts: Optional[List[Dict[str, Any]]] = None):
        if not mkt_open and not ALLOW_CLOSED_SIGNALS:
            self.signal_hold.clear()
            return
        try:
            lh, lm = map(int, str(settings.get("demoLastEntryTime", "14:45")).split(":"))
        except Exception:
            lh, lm = 14, 45
        _n = now_ist()
        if not ALLOW_CLOSED_SIGNALS and _n.hour * 60 + _n.minute >= lh * 60 + lm:
            self.signal_hold.clear()
            return
        eq_min = int(settings.get("autoMinPct", 72))
        cands = sorted([s for s in stocks if s["side"] in ("BUY", "SELL") and not s.get("locked") and s["prob"] >= eq_min],
                       key=lambda x: x["prob"], reverse=True)
        opt_ok = (best_opt.get("side") in ("CALL", "PUT") and not best_opt.get("locked")
                  and best_opt.get("activeProb", 0) >= int(settings.get("optAutoMinPct", 72)) and best_opt.get("premiumOk", True))
        so_min = int(settings.get("stockOptAutoMinPct", 72))
        so_cands = sorted(
            [so for so in (stock_opts or [])
             if so.get("side") in ("CALL", "PUT") and not so.get("locked")
             and so.get("activeProb", 0) >= so_min and so.get("premiumOk", True)],
            key=lambda x: (x.get("activeProb", 0), 1 if x.get("futAligned") else 0),
            reverse=True
        )
        active = (
            {"EQ_" + c["sym"] for c in cands}
            | ({"OPT_" + best_opt.get("indexKey", "NIFTY")} if opt_ok else set())
            | {"SO_" + so["sym"] for so in so_cands}
        )
        for k in list(self.signal_hold):          # signal vanished -> its hold timer must restart next time
            if k not in active: self.signal_hold.pop(k, None)
        for st in cands:
            if not self._signal_confirmed_hold("EQ_" + st["sym"], st["side"], settings):
                continue
            if settings.get("demoAutoEquity", True):
                self.open_equity_trade(st, "DEMO", settings, "AUTO")
            if self.live_auto_equity and not self.kill_switched and self._live_auto_allowed(settings):
                self.open_equity_trade(st, "LIVE", settings, "AUTO")
        opt_min = int(settings.get("optAutoMinPct", 72))
        if best_opt.get("side") in ("CALL", "PUT") and not best_opt.get("locked") and best_opt.get("activeProb", 0) >= opt_min and best_opt.get("premiumOk", True):
            if self._signal_confirmed_hold("OPT_" + best_opt.get("indexKey", "NIFTY"), best_opt["side"], settings):
                if settings.get("demoAutoOption", True):
                    self.open_option_trade(best_opt, "DEMO", settings, "AUTO")
                if self.live_auto_option and not self.kill_switched and self._live_auto_allowed(settings):
                    self.open_option_trade(best_opt, "LIVE", settings, "AUTO")
        if is_stock_options_enabled(settings) and settings.get("demoAutoStockOption", True):
            for so in so_cands:
                if not self._signal_confirmed_hold("SO_" + so["sym"], so["side"], settings):
                    continue
                self.open_stock_option_trade(so, "DEMO", settings, "AUTO")

    def demo_proof(self, settings: Dict[str, Any]) -> Dict[str, Any]:
        """LIVE-auto unlock condition: a real DEMO track record (never counts simulator trades - separate store)."""
        need_n, need_d, need_pf = int(settings.get("proofMinTrades", 30)), int(settings.get("proofMinDays", 10)), float(settings.get("proofMinPF", 1.2))
        cl = [t for t in self.trades if t.get("mode") == "DEMO" and t.get("status") == "CLOSED"]
        win = sum(t["netPnl"] for t in cl if t["netPnl"] > 0); loss = -sum(t["netPnl"] for t in cl if t["netPnl"] <= 0)
        pf = (win / loss) if loss > 0 else (99.0 if win > 0 else 0.0); net = sum(t["netPnl"] for t in cl); days = len({t["date"] for t in cl})
        ok = len(cl) >= need_n and days >= need_d and net > 0 and pf >= need_pf
        return {"ok": ok, "trades": len(cl), "tradesNeed": need_n, "days": days, "daysNeed": need_d, "net": round2(net), "pf": round2(pf), "pfNeed": need_pf}

    def _live_auto_allowed(self, settings: Dict[str, Any]) -> bool:
        return (not settings.get("liveProofGate", True)) or self.demo_proof(settings)["ok"]

    def manual_exit(self, tid: str, live_prices: Dict[str, float]) -> Dict[str, Any]:
        with self.lock:
            t = next((x for x in self.trades if x["id"] == tid and x["status"] == "OPEN"), None)
            if not t:
                return {"ok": False, "error": "Open trade pawa jayni."}
            px = live_prices.get(t["priceKey"], t["entryPrice"])
            t["nextExitTry"] = 0.0
            if not self._close(t, px, "MANUAL EXIT"):
                return {"ok": False, "error": f"{t['sym']} exit FAIL - m.Stock app-e manually exit korun!"}
            return {"ok": True, "message": f"{t['sym']} exited @ Rs {t['exitPrice']}"}

    def emergency_exit_all(self, mode: str, live_prices: Dict[str, float]) -> Dict[str, Any]:
        with self.lock:
            if mode in ("LIVE", "ALL"):
                self.live_auto_equity = False
                self.live_auto_option = False
                self._set_kill(True)
            cnt, failed = 0, 0
            for t in list(self.trades):
                if t["status"] == "OPEN" and (mode == "ALL" or t["mode"] == mode):
                    t["nextExitTry"] = 0.0
                    if self._close(t, live_prices.get(t["priceKey"], t["entryPrice"]), "EMERGENCY EXIT"):
                        cnt += 1
                    else:
                        failed += 1
            msg = f"Emergency Exit done ({cnt} closed). All Live Auto OFF." + (
                f" WARNING: {failed} exit FAILED - broker app check korun!" if failed else ""
            )
            return {"ok": failed == 0, "closed": cnt, "failed": failed, "message": msg}

    def demo_portfolio(self, settings: Dict[str, Any], live_prices: Dict[str, float],
                       guard_map: Optional[Dict[str, Dict[str, Any]]] = None) -> Dict[str, Any]:
        """Broker-style DEMO view: separate Options / Intraday books, live MTM P&L, order book. No real orders involved."""
        today = now_ist().strftime("%Y-%m-%d"); guard_map = guard_map or {}
        brk = float(settings.get("brokeragePerOrder", 10.0))
        with self.lock:
            rows = [dict(t) for t in self.trades if t.get("mode") == "DEMO" and t.get("date") == today]

        def pos(t):
            is_buy = t["side"] == "BUY"
            lp = float(live_prices.get(t["priceKey"]) or t.get("lastLp") or t["entryPrice"])
            diff = (lp - t["entryPrice"]) if is_buy else (t["entryPrice"] - lp)
            gross = float(t.get("realizedPnl", 0.0)) + diff * t["remQty"]
            bv, sv = (t["entryPrice"] * t["qty"], lp * t["qty"]) if is_buy else (lp * t["qty"], t["entryPrice"] * t["qty"])
            chg = est_charges(t["segment"], bv, sv, orders=int(t.get("orders", 1)) + 1, brokerage=brk)
            inv = t["entryPrice"] * t["qty"]
            g = guard_map.get(t["id"]) or {}
            kind = "TRAIL SL" if t.get("t1Booked") else ("BREAKEVEN SL" if t.get("beMoved") else "STOP LOSS")
            return {"id": t["id"], "sym": t["sym"], "name": STOCK_NAMES.get(t["sym"], t["sym"]), "side": t["side"], "qty": t["qty"], "remQty": t["remQty"],
                    "qtyLabel": t.get("leverageLabel", ""), "product": "INTRADAY", "entry": t["entryPrice"], "ltp": round2(lp), "sl": t["currSl"], "slKind": kind,
                    "t1": t["t1"], "t2": t["t2"], "invested": round2(inv), "gross": round2(gross), "estCharges": chg, "net": round2(gross - chg),
                    "netPct": round2((gross - chg) / inv * 100.0) if inv else 0.0, "entryTime": t.get("entryTime", ""),
                    "t1Booked": bool(t.get("t1Booked")), "advice": g.get("label", ""), "adviceReason": g.get("reason", "")}

        def seg_book(seg, cap_key):
            sr = [t for t in rows if t["segment"] == seg]
            op = [pos(t) for t in sr if t["status"] == "OPEN"]
            cl = [t for t in sr if t["status"] == "CLOSED"]
            cl.sort(key=lambda x: x.get("exitTime", ""), reverse=True)
            real = sum(float(t.get("netPnl", 0.0)) for t in cl); unreal = sum(p["net"] for p in op)
            chg = sum(float(t.get("charges", 0.0)) for t in cl) + sum(p["estCharges"] for p in op)
            w = sum(1 for t in cl if t.get("netPnl", 0) > 0); cap = float(settings.get(cap_key, 25000.0))
            closed = [{"id": t["id"], "sym": t["sym"], "name": STOCK_NAMES.get(t["sym"], t["sym"]), "side": t["side"], "qty": t["qty"], "qtyLabel": t.get("leverageLabel", ""),
                       "entry": t["entryPrice"], "exit": t.get("exitPrice", 0.0), "entryTime": t.get("entryTime", ""), "exitTime": t.get("exitTime", ""),
                       "reason": t.get("exitReason", ""), "gross": t.get("grossPnl", 0.0), "charges": t.get("charges", 0.0), "net": t.get("netPnl", 0.0)} for t in cl]
            return {"segment": seg, "capital": cap, "realized": round2(real), "unrealized": round2(unreal), "dayPnl": round2(real + unreal),
                    "dayPnlPct": round2((real + unreal) / cap * 100.0) if cap else 0.0, "capitalNow": round2(cap + real + unreal), "charges": round2(chg),
                    "wins": w, "losses": len(cl) - w, "winRate": round(100.0 * w / len(cl), 1) if cl else 0.0, "openCount": len(op), "closedCount": len(cl),
                    "positions": op, "closed": closed}

        orders = []
        for t in rows:
            q_exit = t["qty"] - int(t.get("t1Qty", 0))
            opp = "SELL" if t["side"] == "BUY" else "BUY"
            tag = f"D{t['id'][-6:]}"
            orders.append({"time": t.get("entryTime", ""), "sym": t["sym"], "type": t["side"], "qty": t["qty"], "price": t["entryPrice"], "status": "COMPLETE",
                           "orderId": tag + "E", "segment": t["segment"], "tag": "ENTRY"})
            if t.get("t1Qty"):
                orders.append({"time": t.get("t1Time", ""), "sym": t["sym"], "type": opp, "qty": t["t1Qty"], "price": t["t1Price"], "status": "COMPLETE",
                               "orderId": tag + "P", "segment": t["segment"], "tag": "TARGET 1 PARTIAL"})
            if t["status"] == "CLOSED":
                orders.append({"time": t.get("exitTime", ""), "sym": t["sym"], "type": opp, "qty": q_exit, "price": t.get("exitPrice", 0.0), "status": "COMPLETE",
                               "orderId": tag + "X", "segment": t["segment"], "tag": t.get("exitReason", "EXIT")})
        orders.sort(key=lambda o: o["time"], reverse=True)
        opt = seg_book("OPTION", "optionCapital")
        eq = seg_book("EQUITY", "tradeCapital")
        so = seg_book("STOCK_OPTION", "stockOptCapital")
        return {"date": today, "note": "DEMO ONLY - real market prices, simulated fills. No real order is ever sent.",
                "option": opt, "equity": eq, "stockOption": so,
                "total": {"dayPnl": round2(opt["dayPnl"] + eq["dayPnl"] + so["dayPnl"]),
                          "realized": round2(opt["realized"] + eq["realized"] + so["realized"]),
                          "unrealized": round2(opt["unrealized"] + eq["unrealized"] + so["unrealized"]),
                          "charges": round2(opt["charges"] + eq["charges"] + so["charges"])},
                "orders": orders}

    def eod_summary(self, mode: str, date_str: Optional[str] = None,
                    live_prices: Optional[Dict[str, float]] = None, all_dates: bool = False,
                    guard_map: Optional[Dict[str, Dict[str, Any]]] = None) -> Dict[str, Any]:
        d_str = "ALL" if all_dates else (date_str or now_ist().strftime("%Y-%m-%d"))
        with self.lock:
            rows = [dict(t) for t in self.trades if t.get("mode") == mode and (all_dates or t.get("date") == d_str)]

        def agg(sub):
            op, cl = [], []
            net = gross = chg = 0.0
            w = l = 0
            sum_w = sum_l = 0.0
            days_set = set()
            for r in sub:
                if r.get("date"):
                    days_set.add(r["date"])
                if r["status"] == "OPEN":
                    lp = (live_prices or {}).get(r["priceKey"], r["entryPrice"])
                    diff = (lp - r["entryPrice"]) if r["side"] == "BUY" else (r["entryPrice"] - lp)
                    r["ltp"] = round2(lp)
                    r["livePnl"] = round2(float(r.get("realizedPnl", 0.0)) + diff * r["remQty"])
                    if guard_map and r["id"] in guard_map:
                        r["guard"] = guard_map[r["id"]]
                    op.append(r)
                else:
                    cl.append(r)
            cl_chrono = sorted(cl, key=lambda x: (x.get("date", ""), x.get("exitTime", "")))
            eq_curve = peak = max_dd = 0.0
            for r in cl_chrono:
                npnl = float(r.get("netPnl", 0.0))
                gross += float(r.get("grossPnl", 0.0))
                chg += float(r.get("charges", 0.0))
                net += npnl
                eq_curve += npnl
                if eq_curve > peak:
                    peak = eq_curve
                dd = peak - eq_curve
                if dd > max_dd:
                    max_dd = dd
                if npnl > 0:
                    w += 1
                    sum_w += npnl
                else:
                    l += 1
                    sum_l += abs(npnl)
            pf = round2(sum_w / sum_l) if sum_l > 0 else (9.99 if sum_w > 0 else 0.0)
            return {
                "total": len(sub), "daysCount": len(days_set), "openCount": len(op), "closedCount": len(cl_chrono),
                "wins": w, "losses": l, "winRate": round(100.0 * w / len(cl_chrono), 1) if cl_chrono else 0.0,
                "avgWin": round2(sum_w / w) if w else 0.0, "avgLoss": round2(-sum_l / l) if l else 0.0,
                "profitFactor": pf, "maxDrawdown": round2(max_dd),
                "grossPnl": round2(gross), "charges": round2(chg), "netPnl": round2(net),
                "openTrades": list(reversed(op)), "closedTrades": list(reversed(cl_chrono))
            }

        return {
            "date": d_str, "mode": mode, "combined": agg(rows),
            "equity": agg([r for r in rows if r["segment"] == "EQUITY"]),
            "option": agg([r for r in rows if r["segment"] == "OPTION"]),
            "stockOption": agg([r for r in rows if r["segment"] == "STOCK_OPTION"])
        }


# ==============================================================================
# MULTI-INDEX ENGINE (Low-RAM ScripMaster + Alt-Token Probe + Live 5m/1m Bars)
# ==============================================================================
class MStockMultiIndexEngine:
    def __init__(self):
        self.connected = False
        self.rest_poller_running = False
        self.watchdog_running = False
        self.engine_running = False
        self.mode_label = "STANDBY (SET MSTOCK TOKEN)"
        self.last_error = ""
        self.pending_login: Dict[str, str] = {}
        self._bootstrap_lock = threading.Lock()
        self.token_invalid = False
        self.boot_date = ""
        self.last_boot_try = 0.0
        self.last_auto_try = 0.0
        self.last_missing_idx_try = 0.0
        self.stats = {"restOk": 0, "restFail": 0, "histOk": 0, "histFail": 0, "autoLogins": 0}
        self.tokens: Dict[str, Dict[str, Any]] = {}
        self.token_to_key: Dict[str, str] = {}
        self.opt_pools: Dict[str, List[Tuple[Any, int, str, str, str, int]]] = {k: [] for k in INDEX_SPECS}
        self.fut_pools: Dict[str, List[Tuple[Any, str, str, int]]] = {k: [] for k in INDEX_SPECS}
        self.opt_meta: Dict[str, Dict[str, Any]] = {}
        self.stk_opt_pools: Dict[str, List[Tuple[Any, float, str, str, str, int]]] = {}
        self.stk_fut_pools: Dict[str, List[Tuple[Any, str, str, int]]] = {}
        self.stk_opt_meta: Dict[str, Dict[str, Any]] = {}
        self.oi_base: Dict[str, Dict[str, float]] = {}
        self.fut_base: Dict[str, Dict[str, float]] = {}
        self._oi_file = os.path.join(DATA_DIR, "oi_base.json")
        try:
            _today = now_ist().strftime("%Y-%m-%d")
            if os.path.exists(self._oi_file):
                with open(self._oi_file, "r", encoding="utf-8") as _f: _d = json.load(_f)
                self.oi_base = {k: v for k, v in _d.get("oi", {}).items() if k.startswith(_today)}
                self.fut_base = {k: v for k, v in _d.get("fut", {}).items() if k.startswith(_today)}
        except Exception: pass
        self.veto_last: Dict[str, str] = {}; self.veto_counts: Dict[str, Dict[str, int]] = {}
        self.live_ticks: Dict[str, Dict[str, Any]] = {}
        self.cum_vol: Dict[str, float] = {}
        self.opt_bars_1m: Dict[str, List[Dict[str, Any]]] = {}
        self.opt_cum_vol: Dict[str, float] = {}
        self.opt_session_open: Dict[str, float] = {}
        self.index_hist_poll: Dict[str, float] = {}
        self.hist_diag: Dict[str, Dict[str, Any]] = {}
        self.hist_days: Dict[str, str] = {}
        self.live_days: Dict[str, str] = {}
        self._sim_running = False
        self.bars_5m: Dict[str, List[Dict[str, Any]]] = {}
        self.prev_close: Dict[str, float] = {}
        self.last_seed = 0.0
        self._seeding = False
        self.bar_end_stamped = False
        self._snap: Optional[Dict[str, Any]] = None
        self._snap_ts = 0.0
        self._snap_lock = threading.Lock()
        self.lock = threading.RLock()
        self.order_mgr = MStockOrderManager(self)
        self.trade_engine = UnifiedTradeEngine(self.order_mgr)

    def _headers(self, tok: str) -> Dict[str, str]:
        return {"X-Mirae-Version": "1", "Authorization": f"Bearer {tok}",
                "X-PrivateKey": get_api_key(), "Content-Type": "application/json"}

    def _data_call(self, url: str, tok: str, payload: Optional[Dict[str, Any]], timeout: float = 8.0) -> requests.Response:
        r = requests.request("GET", url, json=payload, headers=self._headers(tok), timeout=timeout)
        if r.status_code in (404, 405):
            r = requests.request("POST", url, json=payload, headers=self._headers(tok), timeout=timeout)
        if r.status_code in (401, 403):
            self.token_invalid = True
        return r

    @staticmethod
    def _body_flag(d: Dict[str, Any]) -> Tuple[bool, str]:
        return (str(d.get("status", "")).strip().lower() in ("true", "success", "ok"),
                str(d.get("message") or d.get("error") or d.get("raw") or "").strip())

    @staticmethod
    def _safe_json(r: requests.Response) -> Dict[str, Any]:
        try:
            j = r.json()
            return j if isinstance(j, dict) else {"raw": str(j)}
        except Exception:
            return {"raw": (r.text or "")[:240]}

    def has_token(self) -> Tuple[bool, str]:
        if SIM_FEED: return True, "SIMULATION"
        tok = sanitize_token(load_settings().get("mstockAccessToken") or ENV_MSTOCK_TOKEN)
        return (bool(get_api_key() and tok), tok)

    def validate_token(self, tok: str) -> Tuple[str, str]:
        if not get_api_key():
            return "invalid", "MSTOCK_API_KEY Render Environment-e nei."
        try:
            r = requests.request("GET", f"{MSTOCK_BASE}/openapi/typeb/instruments/quote",
                                 json={"mode": "LTP", "exchangeTokens": {"NSE": ["3045"]}},
                                 headers=self._headers(tok), timeout=10)
            j = self._safe_json(r)
            ok, msg = self._body_flag(j)
            if r.status_code == 200 and (ok or (j.get("data") or {}).get("fetched")):
                self.token_invalid = False
                return "valid", "Token valid"
            if r.status_code in (401, 403):
                return "invalid", f"Token rejected: {msg[:120]}"
            return "unknown", msg[:120]
        except Exception as e:
            return "unknown", str(e)

    def login_step1(self, cc: str, pw: str) -> Dict[str, Any]:
        if not get_api_key():
            return {"ok": False, "error": "MSTOCK_API_KEY missing in Render Env."}
        cc, pw = (cc or MSTOCK_CLIENT_CODE).strip(), (pw or MSTOCK_PASSWORD).strip()
        if not cc or not pw:
            return {"ok": False, "error": "Client Code & Password lagbe."}
        try:
            r = requests.post(f"{MSTOCK_BASE}/openapi/typeb/connect/login",
                              json={"clientcode": cc, "password": pw, "totp": "", "state": ""},
                              headers={"X-Mirae-Version": "1", "X-PrivateKey": get_api_key(), "Content-Type": "application/json"},
                              timeout=15)
            j = self._safe_json(r)
            ok, msg = self._body_flag(j)
            d = j.get("data") or {}
            if r.status_code == 200 and ok and isinstance(d, dict):
                self.pending_login = {"jwt": sanitize_token(d.get("jwtToken") or ""),
                                      "refresh": sanitize_token(d.get("refreshToken") or "")}
                return {"ok": True, "refreshToken": self.pending_login["refresh"] or self.pending_login["jwt"],
                        "message": msg or "OTP pathano hoyeche."}
            return {"ok": False, "error": f"Login failed ({r.status_code}): {msg}"}
        except Exception as e:
            return {"ok": False, "error": str(e)}

    def verify_otp_step2(self, otp: str, refresh_token: str = "", mode: str = "") -> Dict[str, Any]:
        if not get_api_key():
            return {"ok": False, "error": "MSTOCK_API_KEY missing."}
        code = re.sub(r"\D", "", otp or "") or (totp_now(MSTOCK_TOTP_SECRET) if MSTOCK_TOTP_SECRET else "")
        if not code:
            return {"ok": False, "error": "6-digit OTP/TOTP din."}
        cands = [sanitize_token(x) for x in (refresh_token, self.pending_login.get("refresh"), self.pending_login.get("jwt")) if sanitize_token(x)]
        if not cands:
            return {"ok": False, "error": "Age Step 1 (Send OTP) korun."}
        hdr = {"X-Mirae-Version": "1", "X-PrivateKey": get_api_key(), "Content-Type": "application/json"}
        for rt in cands:
            attempts = ([("session/token", {"refreshToken": rt, "otp": code})] if mode != "totp" else []) + \
                       ([("session/verifytotp", {"refreshToken": rt, "totp": code})] if mode != "otp" else [])
            for path, body in attempts:
                try:
                    r = requests.post(f"{MSTOCK_BASE}/openapi/typeb/{path}", json=body, headers=hdr, timeout=15)
                    j = self._safe_json(r)
                    d = j.get("data") or {}
                    tok = sanitize_token((d.get("jwtToken") or d.get("access_token") or "") if isinstance(d, dict) else "")
                    if tok and tok != self.pending_login.get("jwt") and r.status_code == 200:
                        return self.activate_token(tok)
                except Exception:
                    pass
        return {"ok": False, "error": "OTP/TOTP verify failed."}

    def auto_login_possible(self) -> bool:
        return bool(get_api_key() and MSTOCK_CLIENT_CODE and MSTOCK_PASSWORD and MSTOCK_TOTP_SECRET)

    def auto_login(self, force: bool = False) -> Dict[str, Any]:
        if not self.auto_login_possible():
            return {"ok": False, "error": "Auto-login Env Vars missing."}
        self.last_auto_try = time.time()
        r1 = self.login_step1(MSTOCK_CLIENT_CODE, MSTOCK_PASSWORD)
        if not r1.get("ok"):
            return r1
        r2 = self.verify_otp_step2(totp_now(MSTOCK_TOTP_SECRET), r1.get("refreshToken", ""), mode="totp")
        if r2.get("ok"):
            self.stats["autoLogins"] += 1
        return r2

    def activate_token(self, tok_str: str) -> Dict[str, Any]:
        tok = sanitize_token(tok_str)
        st, msg = self.validate_token(tok)
        if st == "invalid":
            self.last_error = msg
            return {"ok": False, "error": msg}
        save_settings({"mstockAccessToken": tok, "mstockTokenDate": now_ist().strftime("%Y-%m-%d %I:%M %p")})
        self.token_invalid = False
        self.mode_label = "CONNECTING m.STOCK..."
        self.last_error = ""
        threading.Thread(target=self.bootstrap, daemon=True).start()
        return {"ok": True, "message": "m.Stock Token verified! NiftyPulse Planner Pro v3.7 Engine started."}

    @staticmethod
    def _parse_expiry(s: str):
        for fmt in ("%d%b%Y", "%Y-%m-%d", "%d-%b-%Y", "%d%b%y", "%d-%m-%Y"):
            try:
                return datetime.strptime((s or "").strip(), fmt).date()
            except Exception:
                pass
        return None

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

    def _parse_candles(self, rows: Any) -> List[Dict[str, Any]]:
        out = {}
        if not isinstance(rows, list):
            return []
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
                if not dt or c <= 0:
                    continue
                o = o or c
                h = max(h, o, c)
                l = min(l, o, c) if l > 0 else min(o, c)
                t_ms = int(dt.timestamp() * 1000)
                out[t_ms] = {"t": t_ms, "day": dt.strftime("%Y-%m-%d"), "hhmm": dt.strftime("%H:%M"),
                             "o": o, "h": h, "l": l, "c": c, "v": v}
            except Exception:
                continue
        return [out[k] for k in sorted(out.keys())]

    def _load_scrip_master(self, tok: str, wanted: List[str]) -> List[Dict[str, Any]]:
        """Low-RAM ScripMaster loader with daily disk cache + immediate gc.collect() for Render 512MB safety."""
        today = now_ist().strftime("%Y-%m-%d")
        sig = ",".join(sorted(wanted))
        if os.path.exists(SCRIP_CACHE_FILE):
            try:
                with open(SCRIP_CACHE_FILE, "r", encoding="utf-8") as f:
                    c = json.load(f)
                if isinstance(c, dict) and c.get("date") == today and c.get("sig") == sig and c.get("rows"):
                    return c["rows"]
            except Exception:
                pass
        today_d = now_ist().date()
        max_exp = today_d + timedelta(days=70)
        keep: List[Dict[str, Any]] = []
        r = requests.get(f"{MSTOCK_BASE}/openapi/typeb/instruments/OpenAPIScripMaster",
                         headers=self._headers(tok), timeout=90, stream=True)
        if r.status_code != 200:
            self.last_error = f"ScripMaster HTTP {r.status_code}"
            r.raise_for_status()
        ctype = (r.headers.get("Content-Type") or "").lower()
        wanted_set = set(wanted)

        def filter_row(row):
            n = norm_scrip(row)
            if not n:
                return
            ex, inst = n["exch"], n["inst"]
            if ex in ("NSE", "BSE") and ("IDX" in inst or "INDEX" in inst or (ex == "BSE" and inst == "" and not n["tsym"].upper().endswith("-EQ"))):
                keep.append(n)
            elif _eq_base_match(n, wanted_set)[0]:
                keep.append(n)
            elif ex == "NFO" and inst.startswith("OPT"):
                exp = self._parse_expiry(n["expiry"])
                if exp and today_d <= exp <= max_exp:
                    matched_idx = False
                    for sp in INDEX_SPECS.values():
                        if ex == sp["optExch"] and (n["a"] in sp["optUnder"] or n["b"] in sp["optUnder"]):
                            keep.append(n)
                            matched_idx = True
                            break
                    if (not matched_idx) and (n["a"] in wanted_set or n["b"] in wanted_set):
                        keep.append(n)
            elif ex == "NFO" and inst.startswith("FUT"):
                exp = self._parse_expiry(n["expiry"])
                if exp and today_d <= exp <= max_exp:
                    matched_idx = False
                    for sp in INDEX_SPECS.values():
                        if ex == sp["optExch"] and (n["a"] in sp["optUnder"] or n["b"] in sp["optUnder"]):
                            keep.append(n)
                            matched_idx = True
                            break
                    if (not matched_idx) and (n["a"] in wanted_set or n["b"] in wanted_set):
                        keep.append(n)

        if "csv" in ctype or "text/plain" in ctype:
            lines = (ln.decode("utf-8", errors="ignore") for ln in r.iter_lines())
            for row in csv.DictReader(lines):
                filter_row(row)
            r.close()
        else:
            raw_txt = r.text
            r.close()
            try:
                j = json.loads(raw_txt)
                del raw_txt
                rows = j if isinstance(j, list) else (j.get("data") or [])
                for row in rows:
                    filter_row(row)
                del j, rows
            except Exception:
                for row in csv.DictReader(io.StringIO(raw_txt)):
                    filter_row(row)
                del raw_txt
        gc.collect()
        try:
            with open(SCRIP_CACHE_FILE, "w", encoding="utf-8") as f:
                json.dump({"date": today, "sig": sig, "rows": keep}, f)
        except Exception:
            pass
        return keep

    def _resolve_all_tokens(self, tok: str):
        s = load_settings()
        wanted = [x.strip().upper().replace(".NS", "") for x in s["intradayTickers"].split(",") if x.strip()][:15]
        rows = self._load_scrip_master(tok, wanted)
        today_d = now_ist().date()
        tokens = {k: {"token": sp["defaultSpotTok"], "exch": sp["spotExch"], "symbol": sp["label"]} for k, sp in INDEX_SPECS.items()}
        wanted_set = set(wanted)
        pools: Dict[str, List[Tuple[Any, int, str, str, str, int]]] = {k: [] for k in INDEX_SPECS}
        fpools: Dict[str, List[Tuple[Any, str, str, int]]] = {k: [] for k in INDEX_SPECS}
        so_pools: Dict[str, List[Tuple[Any, float, str, str, str, int]]] = {}
        sf_pools: Dict[str, List[Tuple[Any, str, str, int]]] = {}
        for n in rows:
            ex, inst = n["exch"], n["inst"]
            if ex in ("NSE", "BSE") and ("IDX" in inst or "INDEX" in inst or (ex == "BSE" and inst == "" and not n["tsym"].upper().endswith("-EQ"))):
                for ik, sp in INDEX_SPECS.items():
                    if ex == sp["spotExch"] and (n["a"] in sp["names"] or n["b"] in sp["names"] or n["tsym"].upper() in sp["names"]):
                        tokens[ik] = {"token": n["token"], "exch": ex, "symbol": n["tsym"]}
            elif _eq_base_match(n, wanted_set)[0]:
                base, has_eq = _eq_base_match(n, wanted_set)
                if has_eq or base not in tokens:
                    tokens[base] = {"token": n["token"], "exch": "NSE", "symbol": n["tsym"] if has_eq else f"{base}-EQ"}
            elif ex == "NFO" and inst.startswith("OPT"):
                exp = self._parse_expiry(n["expiry"])
                if not exp or exp < today_d:
                    continue
                matched_idx = False
                for ik, sp in INDEX_SPECS.items():
                    if ex == sp["optExch"] and (n["a"] in sp["optUnder"] or n["b"] in sp["optUnder"]):
                        matched_idx = True
                        try:
                            rv = float(n["strike"] or 0)
                            st_k = int(round(rv / 100.0)) if rv >= 100000 else int(round(rv))
                            ot = "CE" if n["tsym"].upper().endswith("CE") else ("PE" if n["tsym"].upper().endswith("PE") else "")
                            lot = int(float(n["lot"])) if n["lot"] else sp["defaultLot"]
                            if ot and st_k > 0:
                                pools[ik].append((exp, st_k, ot, n["token"], n["tsym"], lot))
                        except Exception:
                            pass
                if not matched_idx:
                    under = n["b"] if n["b"] in wanted_set else (n["a"] if n["a"] in wanted_set else "")
                    if under:
                        try:
                            rv = float(n["strike"] or 0)
                            st_f = round(rv / 100.0, 2) if rv >= 50000 else round(rv, 2)
                            ot = "CE" if n["tsym"].upper().endswith("CE") else ("PE" if n["tsym"].upper().endswith("PE") else "")
                            lot = int(float(n["lot"])) if n["lot"] else 0
                            if ot and st_f > 0 and lot > 0:
                                so_pools.setdefault(under, []).append((exp, st_f, ot, n["token"], n["tsym"], lot))
                        except Exception:
                            pass
            elif ex == "NFO" and inst.startswith("FUT"):
                exp = self._parse_expiry(n["expiry"])
                if not exp or exp < today_d:
                    continue
                matched_idx = False
                for ik, sp in INDEX_SPECS.items():
                    if ex == sp["optExch"] and (n["a"] in sp["optUnder"] or n["b"] in sp["optUnder"]):
                        matched_idx = True
                        try:
                            lot = int(float(n["lot"])) if n["lot"] else sp["defaultLot"]
                            fpools[ik].append((exp, n["token"], n["tsym"], lot))
                        except Exception:
                            pass
                if not matched_idx:
                    under = n["b"] if n["b"] in wanted_set else (n["a"] if n["a"] in wanted_set else "")
                    if under:
                        try:
                            lot = int(float(n["lot"])) if n["lot"] else 0
                            sf_pools.setdefault(under, []).append((exp, n["token"], n["tsym"], lot))
                        except Exception:
                            pass

        # Probe each index token (quote + historical fallback) using altSpotToks
        end_dt = now_ist()
        start_probe = end_dt - timedelta(days=5)
        for ik, sp in INDEX_SPECS.items():
            cands = []
            for tk in (tokens[ik]["token"],) + sp.get("altSpotToks", ()):
                if tk and tk not in cands:
                    cands.append(tk)
            matched_tk = None
            for tk in cands:
                q = self._fetch_quotes(tok, {sp["spotExch"]: [tk]})
                if tk in q and q[tk].get("ltp", 0) > 0:
                    matched_tk = tk
                    break
            if not matched_tk:
                for tk in cands:
                    bars = self._fetch_history_bars(tok, sp["spotExch"], tk, "FIVE_MINUTE", start_probe, end_dt)
                    if bars:
                        matched_tk = tk
                        break
            if matched_tk:
                tokens[ik]["token"] = matched_tk
                logger.info("Index %s resolved token: %s (%s)", ik, matched_tk, sp["spotExch"])

        with self.lock:
            self.tokens = tokens
            self.opt_pools = {k: sorted(v, key=lambda x: (x[0], x[1])) for k, v in pools.items()}
            self.fut_pools = {k: sorted(v, key=lambda x: x[0]) for k, v in fpools.items()}
            self.stk_opt_pools = {k: sorted(v, key=lambda x: (x[0], x[1])) for k, v in so_pools.items()}
            self.stk_fut_pools = {k: sorted(v, key=lambda x: x[0]) for k, v in sf_pools.items()}
            self.token_to_key = {v["token"]: k for k, v in tokens.items()}

    def sync_tickers(self):
        """Hot-syncs Admin 15-stock list (tokens + 5m history + live quote) without server restart."""
        ok, tok = self.has_token()
        if not ok or SIM_FEED:
            return
        s = load_settings()
        wanted = [x.strip().upper().replace(".NS", "") for x in s["intradayTickers"].split(",") if x.strip()][:15]
        wanted_set = set(wanted)
        with self.trade_engine.lock:
            open_eq = {
                t["sym"].upper() for t in self.trade_engine.trades
                if t.get("status") == "OPEN" and t.get("segment") == "EQUITY"
            }
        with self.lock:
            for k in list(self.tokens.keys()):
                v = self.tokens[k]
                is_eq = (
                    v.get("exch") == "NSE" and k not in INDEX_SPECS
                    and "_CE_" not in k and "_PE_" not in k
                    and not k.startswith(("OPTC_", "OI_", "FUT_", "STKOPT_", "STKFUT_"))
                )
                if is_eq and k not in wanted_set and k not in open_eq:
                    self.tokens.pop(k, None)
                    self.live_ticks.pop(k, None)
                elif k.startswith(("STKOPT_", "STKFUT_")):
                    u_s = k.split("_")[1] if "_" in k else ""
                    if u_s and u_s not in wanted_set:
                        self.tokens.pop(k, None)
                        self.live_ticks.pop(k, None)
            existing_eq = {
                k for k, v in self.tokens.items()
                if v.get("exch") == "NSE" and k not in INDEX_SPECS
                and "_CE_" not in k and "_PE_" not in k
                and not k.startswith(("OPTC_", "OI_", "FUT_", "STKOPT_", "STKFUT_"))
            }
            self.token_to_key = {v["token"]: k for k, v in self.tokens.items()}

        missing = [sym for sym in wanted if sym not in existing_eq]
        if not missing:
            return
        try:
            rows = self._load_scrip_master(tok, wanted)
        except Exception as e:
            self.last_error = f"Ticker sync ScripMaster err: {e}"[:180]
            return
        today_d = now_ist().date()
        added = []
        with self.lock:
            for n in rows:
                ex, inst = n["exch"], n["inst"]
                _eb, _heq = _eq_base_match(n, set(missing))
                if _eb and (_heq or _eb not in self.tokens):
                    if _eb not in added:
                        added.append(_eb)
                    self.tokens[_eb] = {"token": n["token"], "exch": "NSE", "symbol": n["tsym"] if _heq else f"{_eb}-EQ"}
                    self.token_to_key[n["token"]] = _eb
                elif ex == "NFO" and inst.startswith("OPT"):
                    exp = self._parse_expiry(n["expiry"])
                    under = n["b"] if n["b"] in wanted_set else (n["a"] if n["a"] in wanted_set else "")
                    if exp and exp >= today_d and under in missing:
                        try:
                            rv = float(n["strike"] or 0)
                            st_f = round(rv / 100.0, 2) if rv >= 50000 else round(rv, 2)
                            ot = "CE" if n["tsym"].upper().endswith("CE") else ("PE" if n["tsym"].upper().endswith("PE") else "")
                            lot = int(float(n["lot"])) if n["lot"] else 0
                            if ot and st_f > 0 and lot > 0:
                                self.stk_opt_pools.setdefault(under, []).append((exp, st_f, ot, n["token"], n["tsym"], lot))
                        except Exception:
                            pass
                elif ex == "NFO" and inst.startswith("FUT"):
                    exp = self._parse_expiry(n["expiry"])
                    under = n["b"] if n["b"] in wanted_set else (n["a"] if n["a"] in wanted_set else "")
                    if exp and exp >= today_d and under in missing:
                        try:
                            lot = int(float(n["lot"])) if n["lot"] else 0
                            self.stk_fut_pools.setdefault(under, []).append((exp, n["token"], n["tsym"], lot))
                        except Exception:
                            pass
            for k in added:
                if k in self.stk_opt_pools:
                    self.stk_opt_pools[k].sort(key=lambda x: (x[0], x[1]))
                if k in self.stk_fut_pools:
                    self.stk_fut_pools[k].sort(key=lambda x: x[0])
        if added:
            self._seed_history(tok, only_keys=added)
            req = {"NSE": [self.tokens[k]["token"] for k in added if k in self.tokens]}
            q = self._fetch_quotes(tok, req)
            now_ts = time.time()
            with self.lock:
                for k in added:
                    tk = self.tokens.get(k, {}).get("token", "")
                    qv = q.get(tk)
                    if qv and qv.get("ltp", 0) > 0:
                        if qv.get("close", 0) > 0:
                            self.prev_close[k] = qv["close"]
                        self.live_ticks[k] = {"ltp": qv["ltp"], "oi": qv.get("oi", 0), "vol": qv.get("vol", 0), "ts": now_ts}
            for k in added:
                sp_px = self.live_ticks.get(k, {}).get("ltp", 0.0) or (self.bars_5m.get(k, [{}])[-1].get("c", 0.0) if self.bars_5m.get(k) else 0.0)
                if sp_px > 0:
                    self._assign_stock_options(k, sp_px, s)
            logger.info("Admin 15-stock auto-sync added (+F&O): %s", added)

    def _assign_index_options(self, idx_key: str, spot: float, settings: Dict[str, Any]):
        pool = self.opt_pools.get(idx_key) or []
        if spot <= 0 or not pool:
            return
        sp = INDEX_SPECS[idx_key]
        step = sp["step"]
        atm = int(round(spot / float(step)) * step)
        with self.lock:
            if self.opt_meta.get(idx_key, {}).get("atm") == atm:
                return
            exp_dt, exp_lbl = select_best_expiry([x[0] for x in pool], now_ist().date(), bool(settings.get("skipZeroDte", True)))
            if not exp_dt:
                return
            want = {f"{idx_key}_CE_ITM": (atm - step, "CE"), f"{idx_key}_PE_ITM": (atm + step, "PE")}
            lot_sz = sp["defaultLot"]
            for exp, st, ot, tk, sym, lot in pool:
                if exp != exp_dt:
                    continue
                for ok_k, (tst, tot) in want.items():
                    if st == tst and ot == tot:
                        prev_tk = self.tokens.get(ok_k, {}).get("token", "")
                        if prev_tk and prev_tk != tk:
                            self.opt_bars_1m.pop(ok_k, None)
                            self.opt_cum_vol.pop(ok_k, None)
                        self.tokens[ok_k] = {"token": tk, "exch": sp["optExch"], "symbol": sym, "strike": st, "optType": ot, "lotSize": lot}
                        lot_sz = lot
            if idx_key in ("NIFTY", "BANKNIFTY"):
                for old_k in [kk for kk in self.tokens if kk.startswith(f"OI_{idx_key}_")]:
                    self.tokens.pop(old_k, None)
                for exp, st, ot, tk, sym, lot in pool:
                    if exp != exp_dt or abs(st - atm) > 3 * step:
                        continue
                    self.tokens[f"OI_{idx_key}_{ot}_{st}"] = {
                        "token": tk, "exch": sp["optExch"], "symbol": sym,
                        "strike": st, "optType": ot, "lotSize": lot
                    }
                fp = self.fut_pools.get(idx_key) or []
                if fp:
                    _, ftk, fsym, flot = fp[0]
                    self.tokens[f"FUT_{idx_key}"] = {
                        "token": ftk, "exch": sp["optExch"], "symbol": fsym, "lotSize": flot
                    }
            self.opt_meta[idx_key] = {"atm": atm, "expiry": exp_dt.strftime("%d %b"), "expiryLabel": exp_lbl, "lotSize": lot_sz}
            self.token_to_key = {v["token"]: k for k, v in self.tokens.items()}

    def _assign_stock_options(self, sym: str, spot: float, settings: Dict[str, Any]):
        """Assigns nearest ATM CE + ATM PE (with 3-day monthly expiry auto-roll) and near-month Stock Future."""
        pool = self.stk_opt_pools.get(sym) or []
        if spot <= 0 or not pool:
            return
        roll_dte = int(settings.get("stockOptRollDte", 3))
        exp_dt, exp_lbl = select_stock_opt_expiry([x[0] for x in pool], now_ist().date(), roll_dte=roll_dte)
        if not exp_dt:
            return
        exp_rows = [x for x in pool if x[0] == exp_dt]
        strikes = sorted({x[1] for x in exp_rows})
        if not strikes:
            return
        atm = min(strikes, key=lambda st: abs(st - spot))
        diffs = [round(strikes[i] - strikes[i - 1], 2) for i in range(1, len(strikes)) if strikes[i] > strikes[i - 1]]
        step = min(diffs) if diffs else max(1.0, round(spot * 0.01, 2))
        with self.lock:
            prev_m = self.stk_opt_meta.get(sym, {})
            if prev_m.get("atm") == atm and prev_m.get("expiry") == exp_dt.strftime("%d %b"):
                return
            lot_sz = 0
            for ot in ("CE", "PE"):
                k = f"STKOPT_{sym}_{ot}_ATM"
                match = next((x for x in exp_rows if x[1] == atm and x[2] == ot), None)
                if match:
                    _, st_v, _, tk, tsym, lot = match
                    prev_tk = self.tokens.get(k, {}).get("token", "")
                    if prev_tk and prev_tk != tk:
                        self.opt_bars_1m.pop(k, None)
                        self.opt_cum_vol.pop(k, None)
                    self.tokens[k] = {
                        "token": tk, "exch": "NFO", "symbol": tsym, "strike": st_v,
                        "optType": ot, "lotSize": lot, "under": sym, "isStockOpt": True
                    }
                    lot_sz = lot
            fp = self.stk_fut_pools.get(sym) or []
            if fp:
                fmatch = next((x for x in fp if x[0] == exp_dt), fp[0])
                _, ftk, fsym, flot = fmatch
                self.tokens[f"STKFUT_{sym}"] = {
                    "token": ftk, "exch": "NFO", "symbol": fsym, "lotSize": flot or lot_sz, "under": sym
                }
            self.stk_opt_meta[sym] = {
                "atm": atm, "step": step, "expiry": exp_dt.strftime("%d %b"),
                "expiryLabel": exp_lbl, "lotSize": lot_sz
            }
            self.token_to_key = {v["token"]: k for k, v in self.tokens.items()}

    def _fetch_quotes(self, tok: str, req: Dict[str, List[str]]) -> Dict[str, Dict[str, Any]]:
        out = {}
        for ex, toks in req.items():
            pref_mode = "FULL" if ex in ("NFO", "BFO") else "OHLC"
            for i in range(0, len(toks), 25):
                batch = toks[i:i + 25]
                payload = {"mode": pref_mode, "exchangeTokens": {ex: batch}}
                try:
                    r = self._data_call(f"{MSTOCK_BASE}/openapi/typeb/instruments/quote", tok, payload, timeout=7)
                    if r.status_code == 429:
                        time.sleep(1.2)
                        r = self._data_call(f"{MSTOCK_BASE}/openapi/typeb/instruments/quote", tok, payload, timeout=7)
                    j = self._safe_json(r)
                    d = j.get("data")
                    fetched = d.get("fetched") if isinstance(d, dict) else (d if isinstance(d, list) else [])
                    if pref_mode == "FULL" and (r.status_code != 200 or not fetched):
                        r = self._data_call(f"{MSTOCK_BASE}/openapi/typeb/instruments/quote", tok, {"mode": "OHLC", "exchangeTokens": {ex: batch}}, timeout=7)
                        j = self._safe_json(r)
                        d = j.get("data")
                        fetched = d.get("fetched") if isinstance(d, dict) else (d if isinstance(d, list) else [])
                    if r.status_code == 200 and fetched:
                        self.stats["restOk"] += 1
                        for it in fetched:
                            if not isinstance(it, dict):
                                continue
                            tk = str(it.get("symbolToken") or it.get("token") or "")

                            def f(*ks):
                                for k in ks:
                                    try:
                                        v = float(it.get(k))
                                        if v:
                                            return v
                                    except Exception:
                                        pass
                                return 0.0

                            ltp = f("ltp", "lastTradedPrice", "last_price")
                            bid_p = ask_p = 0.0
                            dep = it.get("depth")
                            if isinstance(dep, dict):
                                try:
                                    b_arr = dep.get("buy") or []
                                    s_arr = dep.get("sell") or []
                                    if b_arr and isinstance(b_arr[0], dict):
                                        bid_p = float(b_arr[0].get("price", 0) or 0)
                                    if s_arr and isinstance(s_arr[0], dict):
                                        ask_p = float(s_arr[0].get("price", 0) or 0)
                                except Exception:
                                    pass
                            if tk and ltp > 0:
                                out[tk] = {"ltp": round2(ltp), "open": round2(f("open", "openPrice")),
                                           "close": round2(f("close", "closedPrice")),
                                           "vol": f("tradeVolume", "volume"), "oi": f("opnInterest", "openInterest"),
                                           "bid": round2(bid_p), "ask": round2(ask_p)}
                    else:
                        self.stats["restFail"] += 1
                except Exception as e:
                    self.stats["restFail"] += 1
                    self.last_error = f"Quote err ({ex}): {e}"[:180]
        return out

    def _fetch_history_bars(self, tok: str, exch: str, sym_tok: str, interval: str,
                            from_dt: datetime, to_dt: datetime) -> List[Dict[str, Any]]:
        url = f"{MSTOCK_BASE}/openapi/typeb/instruments/historical"
        payload = {"exchange": exch, "symboltoken": sym_tok, "interval": interval,
                   "fromdate": from_dt.strftime("%Y-%m-%d %H:%M"), "todate": to_dt.strftime("%Y-%m-%d %H:%M")}
        try:
            r = self._data_call(url, tok, payload, timeout=12)
            if r.status_code == 429:
                time.sleep(1.5)
                r = self._data_call(url, tok, payload, timeout=12)
            if r.status_code != 200:
                return []
            return self._parse_candles(self._extract_candle_rows(self._safe_json(r)))
        except Exception:
            return []

    def _seed_history(self, tok: str, only_keys: Optional[List[str]] = None):
        end_dt = now_ist()
        start_5m = (end_dt - timedelta(days=7)).replace(hour=9, minute=15, second=0, microsecond=0)
        with self.lock:
            items = [(k, dict(v)) for k, v in self.tokens.items() if (not only_keys or k in only_keys)]
        for k, info in items:
            if "_CE_" in k or "_PE_" in k or k.startswith(("OI_", "FUT_", "OPTC_", "STKOPT_", "STKFUT_")):
                continue
            try:
                bars = self._fetch_history_bars(tok, info["exch"], info["token"], "FIVE_MINUTE", start_5m, end_dt)
                if bars:
                    self.stats["histOk"] += 1
                    with self.lock:
                        merged = bars[-260:]
                        last_key = (merged[-1]["day"], merged[-1]["hhmm"])
                        for ob in (self.bars_5m.get(k) or [])[-2:]:
                            if ob.get("live") and (ob["day"], ob["hhmm"]) > last_key:
                                merged.append(ob)
                        self.bars_5m[k] = merged
                        self.hist_days[k] = bars[-1]["day"]
                        first_today = [b for b in bars if b["day"] == bars[-1]["day"]][0]["hhmm"]
                        if k == "NIFTY":
                            self.bar_end_stamped = first_today >= "09:20"
                        pb = [b for b in bars if b["day"] != bars[-1]["day"]]
                        if pb:
                            pday = pb[-1]["day"]
                            self.prev_close[k] = [b for b in pb if b["day"] == pday][-1]["c"]
                        elif k not in self.prev_close:
                            self.prev_close[k] = bars[0]["o"]
                        self.hist_diag[k] = {"ok": True, "bars": len(self.bars_5m[k]), "tok": info["token"], "exch": info["exch"]}
                else:
                    self.stats["histFail"] += 1
                    with self.lock:
                        self.hist_diag[k] = {"ok": False, "bars": len(self.bars_5m.get(k, [])), "tok": info["token"], "exch": info["exch"]}
                time.sleep(0.22)
            except Exception as e:
                self.stats["histFail"] += 1
                with self.lock:
                    self.hist_diag[k] = {"ok": False, "err": str(e)[:100]}
        self.last_seed = time.time()

    def _reseed_async(self, tok: str):
        if self._seeding:
            return
        self._seeding = True

        def run():
            try:
                self._seed_history(tok)
            finally:
                self._seeding = False

        threading.Thread(target=run, daemon=True).start()

    def _update_live_bar(self, key: str, ltp: float, ts: float, cum_vol: Optional[float] = None):
        dt = datetime.fromtimestamp(ts, IST)
        mins_now = dt.hour * 60 + dt.minute
        if dt.weekday() >= 5 or mins_now < 9 * 60 + 15 or mins_now > 15 * 60 + 31 or ltp <= 0:
            return
        dvol = 0.0
        if cum_vol is not None and cum_vol > 0:
            prev = self.cum_vol.get(key)
            if prev is not None and cum_vol >= prev:
                dvol = cum_vol - prev
            self.cum_vol[key] = cum_vol
        mins_slot = dt.hour * 60 + (dt.minute // 5) * 5 + (5 if self.bar_end_stamped else 0)
        day, hhmm = dt.strftime("%Y-%m-%d"), f"{mins_slot // 60:02d}:{mins_slot % 60:02d}"
        bars = self.bars_5m.setdefault(key, [])
        if bars and bars[-1]["day"] == day and bars[-1]["hhmm"] == hhmm:
            b = bars[-1]
            b["h"] = max(b["h"], ltp)
            b["l"] = min(b["l"], ltp)
            b["c"] = ltp
            b["v"] = float(b.get("v", 0) or 0) + dvol
        elif (not bars) or (day, hhmm) > (bars[-1]["day"], bars[-1]["hhmm"]):
            bars.append({"t": int(ts * 1000), "day": day, "hhmm": hhmm,
                         "o": ltp, "h": ltp, "l": ltp, "c": ltp, "v": dvol, "live": True})
            if len(bars) > 300:
                del bars[0]
        self.live_days[key] = day

    def _update_opt_bar_1m(self, key: str, ltp: float, ts: float,
                           cum_vol: Optional[float] = None, session_open: float = 0.0):
        """Resamples option ticks into full 1-minute OHLCV bars for EMA9, 1m VWAP, Opp-Breakdown & Low-Vol Pullback."""
        if ltp <= 0:
            return
        dt = datetime.fromtimestamp(ts, IST)
        day = dt.strftime("%Y-%m-%d")
        slot = dt.strftime("%Y-%m-%d %H:%M")
        dvol = 0.0
        if cum_vol is not None and cum_vol > 0:
            prev_v = self.opt_cum_vol.get(key)
            if prev_v is not None and cum_vol >= prev_v:
                dvol = float(cum_vol - prev_v)
            self.opt_cum_vol[key] = float(cum_vol)
        open_k = f"{day}_{key}"
        if session_open and session_open > 0:
            self.opt_session_open[open_k] = float(session_open)
        elif open_k not in self.opt_session_open:
            self.opt_session_open[open_k] = float(ltp)
        bars = self.opt_bars_1m.setdefault(key, [])
        if bars and bars[-1]["slot"] == slot:
            b = bars[-1]
            b["h"] = max(float(b.get("h", ltp)), ltp)
            b["l"] = min(float(b.get("l", ltp)), ltp)
            b["c"] = ltp
            b["v"] = float(b.get("v", 0.0) or 0.0) + dvol
        else:
            bars.append({"slot": slot, "day": day, "o": ltp, "h": ltp, "l": ltp, "c": ltp, "v": dvol})
            if len(bars) > 120:
                del bars[0]

    def _poll_index_history(self, ik: str, tok: str):
        info = self.tokens.get(ik)
        if not info:
            return
        if time.time() - self.index_hist_poll.get(ik, 0) < (6 if ik == "NIFTY" else 12):
            return
        self.index_hist_poll[ik] = time.time()
        end_dt = now_ist()
        bars = self._fetch_history_bars(tok, info["exch"], info["token"], "ONE_MINUTE", end_dt - timedelta(minutes=30), end_dt)
        if not bars:
            bars = self._fetch_history_bars(tok, info["exch"], info["token"], "FIVE_MINUTE", end_dt - timedelta(hours=2), end_dt)
        if bars:
            ltp = round2(bars[-1]["c"])
            ts = time.time()
            with self.lock:
                self.live_ticks[ik] = {"ltp": ltp, "oi": 0, "ts": ts}
                self._update_live_bar(ik, ltp, ts, None)

    def _start_sim(self) -> bool:
        """SIM_FEED=true: fake prices + accelerated fake clock so the whole app (signals, DEMO trades, trailing, EOD) can be watched anytime."""
        if getattr(self, "_sim_running", False): return True
        self._sim_running = True
        import random, math
        from datetime import time as dtime
        rnd = random.Random(); st0 = load_settings()
        wanted = [x.strip().upper().replace(".NS", "") for x in st0["intradayTickers"].split(",") if x.strip()][:15]
        base = {"NIFTY": 25000.0, "BANKNIFTY": 54000.0, "SENSEX": 82000.0, "MIDCPNIFTY": 12500.0}
        beta = {"NIFTY": 1.0, "BANKNIFTY": 1.15, "SENSEX": 0.98, "MIDCPNIFTY": 1.2}
        for sym in wanted:
            base[sym] = round2(300 + (sum(map(ord, sym)) * 37 % 2700)); beta[sym] = round(rnd.uniform(0.7, 1.3), 2)
        def tday(d):
            while d.weekday() >= 5: d += timedelta(days=1)
            return d
        start_day = tday(datetime.now(IST).date()); prev_days = []; d = start_day
        while len(prev_days) < 3:
            d -= timedelta(days=1)
            if d.weekday() < 5: prev_days.append(d)
        prev_days.reverse(); px = dict(base)
        with self.lock:
            for ik, sp in INDEX_SPECS.items(): self.tokens[ik] = {"token": f"SIM_{ik}", "exch": sp["spotExch"]}
            for sym in wanted: self.tokens[sym] = {"token": f"SIM_{sym}", "exch": "NSE", "symbol": f"{sym}-EQ"}
            for k in px: self.bars_5m[k] = []
            for day in prev_days:
                regime = rnd.choice([-1, 0, 0, 1]) * 0.00012
                for i in range(75):
                    dt = datetime.combine(day, dtime(9, 15), IST) + timedelta(minutes=5 * i); rn = regime + rnd.gauss(0, 0.0006)
                    for k in px:
                        isidx = k in INDEX_SPECS; r = rn * beta[k] + rnd.gauss(0, 0.00025 if isidx else 0.0008)
                        o = px[k]; c = o * (1 + r); h = max(o, c) + abs(rnd.gauss(0, 0.0003)) * o; l = min(o, c) - abs(rnd.gauss(0, 0.0003)) * o
                        self.bars_5m[k].append({"t": int(dt.timestamp() * 1000), "day": day.strftime("%Y-%m-%d"), "hhmm": dt.strftime("%H:%M"),
                                                "o": round2(o), "h": round2(h), "l": round2(l), "c": round2(c), "v": 0.0 if isidx else rnd.uniform(5e4, 2e5)})
                        px[k] = c
            for k in px: self.prev_close[k] = round2(px[k]); self.hist_days[k] = prev_days[-1].strftime("%Y-%m-%d")
        self.connected = True; self.token_invalid = False; self.boot_date = None
        self.mode_label = "SIMULATION - FAKE PRICES (not real market)"
        sim = [datetime.combine(start_day, dtime(9, 12), IST)]; cum = {k: 0.0 for k in px}

        def loop():
            last_real = time.time(); regime = 0.0; regime_until = 0.0
            while True:
                time.sleep(1.0)
                now_real = time.time(); adv = (now_real - last_real) * SIM_SPEED; last_real = now_real
                cur = sim[0] + timedelta(seconds=adv)
                if cur.hour * 60 + cur.minute > 15 * 60 + 31:            # day finished -> next trading day
                    cur = datetime.combine(tday((cur + timedelta(days=1)).date()), dtime(9, 12), IST)
                    for k in px: self.prev_close[k] = round2(px[k])
                sim[0] = cur; _CLOCK[0] = cur
                if not is_market_open_ist(cur): continue
                ts = cur.timestamp()
                if ts >= regime_until:
                    regime = rnd.choice([-1, -1, 0, 0, 1, 1, 1]) * 0.00014; regime_until = ts + rnd.uniform(1800, 4500)
                frac = max(1.0, adv) / 300.0; rn = regime * frac + rnd.gauss(0, 0.0006 * math.sqrt(frac))
                settings = load_settings(); elapsed = max(0.0, min(1.0, (cur.hour * 60 + cur.minute - 555) / 375.0))
                with self.lock:
                    for k in px:
                        isidx = k in INDEX_SPECS
                        px[k] = max(1.0, px[k] * (1 + rn * beta[k] + rnd.gauss(0, (0.00025 if isidx else 0.0008) * math.sqrt(frac))))
                        if not isidx: cum[k] += rnd.uniform(500, 4000) * frac
                        self.live_ticks[k] = {"ltp": round2(px[k]), "oi": 0, "vol": cum[k], "ts": time.time()}
                        self._update_live_bar(k, round2(px[k]), ts, None if isidx else cum[k])
                    for ik, sp in INDEX_SPECS.items():          # ITM-1 option contracts follow the ATM
                        spot = px[ik]; atm = int(round(spot / float(sp["step"])) * sp["step"])
                        if self.opt_meta.get(ik, {}).get("atm") != atm:
                            ex = cur.date() + timedelta(days=1)
                            while ex.weekday() != 1: ex += timedelta(days=1)
                            for tag, strike, ot in (("CE", atm - sp["step"], "CE"), ("PE", atm + sp["step"], "PE")):
                                self.tokens[f"{ik}_{tag}_ITM"] = {"token": f"SIM_{ik}_{strike}{ot}", "exch": sp["optExch"], "symbol": f"{ik}{ex:%d%b%y}{strike}{ot}".upper(),
                                                                  "strike": strike, "optType": ot, "lotSize": sp["defaultLot"], "under": ik}
                            self.opt_meta[ik] = {"atm": atm, "expiry": ex.strftime("%d %b"), "expiryLabel": f"{ex:%d %b} (SIM)", "lotSize": sp["defaultLot"]}
                    for sym in wanted:
                        s_px = px.get(sym, 0.0)
                        if s_px <= 0:
                            continue
                        s_step = 50.0 if s_px >= 2000 else (20.0 if s_px >= 800 else 10.0)
                        s_atm = round(round(s_px / s_step) * s_step, 2)
                        s_lot = max(50, int(round(600000.0 / max(100.0, s_px) / 25.0)) * 25)
                        if self.stk_opt_meta.get(sym, {}).get("atm") != s_atm:
                            ex = cur.date() + timedelta(days=12)
                            for ot in ("CE", "PE"):
                                self.tokens[f"STKOPT_{sym}_{ot}_ATM"] = {
                                    "token": f"SIM_{sym}_{int(s_atm)}{ot}", "exch": "NFO",
                                    "symbol": f"{sym}{ex:%d%b%y}{int(s_atm)}{ot}".upper(),
                                    "strike": s_atm, "optType": ot, "lotSize": s_lot, "under": sym, "isStockOpt": True
                                }
                            self.tokens[f"STKFUT_{sym}"] = {
                                "token": f"SIM_FUT_{sym}", "exch": "NFO", "symbol": f"{sym}{ex:%b%y}FUT".upper(),
                                "lotSize": s_lot, "under": sym
                            }
                            self.stk_opt_meta[sym] = {"atm": s_atm, "step": s_step, "expiry": ex.strftime("%d %b"),
                                                      "expiryLabel": f"{ex:%d %b} (SIM)", "lotSize": s_lot}
                        f_oi = 100000.0 + (s_px - self.prev_close.get(sym, s_px)) * 120.0
                        self.live_ticks[f"STKFUT_{sym}"] = {"ltp": round2(s_px * 1.001), "oi": max(10000.0, abs(f_oi)), "vol": 50000, "ts": time.time()}
                    for key, info in list(self.tokens.items()):
                        if not info.get("under") or not info.get("strike"): continue
                        spot = px.get(info["under"], 0.0)
                        if spot <= 0: continue
                        intr = (spot - info["strike"]) if info["optType"] == "CE" else (info["strike"] - spot)
                        tv_pct = 0.014 if info.get("isStockOpt") else 0.0045
                        prem = max(2.0, 0.55 * max(0.0, intr) + spot * tv_pct * (1 - 0.25 * elapsed) + rnd.gauss(0, spot * 0.00008))
                        ltp = round(prem * 20) / 20.0
                        sim_ov = self.opt_cum_vol.get(key, 0.0) + rnd.uniform(8000, 35000)
                        self.live_ticks[key] = {"ltp": ltp, "oi": 1000, "vol": sim_ov, "bid": round2(ltp - 0.05), "ask": round2(ltp + 0.05), "ts": time.time()}
                        self._update_opt_bar_1m(key, ltp, ts, sim_ov)
        threading.Thread(target=loop, daemon=True).start()
        logger.warning("SIMULATION MODE ON - fake prices, accelerated clock x%s, LIVE orders impossible.", SIM_SPEED)
        return True

    def bootstrap(self):
        if SIM_FEED: return self._start_sim()
        with self._bootstrap_lock:
            self.last_boot_try = time.time()
            ok, tok = self.has_token()
            if not ok:
                self.connected = False
                return False
            st, msg = self.validate_token(tok)
            if st == "invalid":
                self.connected = False
                self.last_error = msg
                return False
            try:
                self._resolve_all_tokens(tok)
                self._seed_history(tok)
                settings = load_settings()
                req = {}
                for ik in INDEX_SPECS:
                    req.setdefault(self.tokens[ik]["exch"], []).append(self.tokens[ik]["token"])
                q = self._fetch_quotes(tok, req)
                now_ts = time.time()
                for ik in INDEX_SPECS:
                    t_str = self.tokens[ik]["token"]
                    spot = q.get(t_str, {}).get("ltp", 0.0)
                    if spot <= 0 and self.bars_5m.get(ik):
                        spot = self.bars_5m[ik][-1]["c"]
                    if spot > 0:
                        with self.lock:
                            if q.get(t_str, {}).get("close", 0) > 0:
                                self.prev_close[ik] = q[t_str]["close"]
                            self.live_ticks[ik] = {"ltp": round2(spot), "oi": 0, "ts": now_ts}
                        self._assign_index_options(ik, spot, settings)
                wanted_eq = [x.strip().upper().replace(".NS", "") for x in settings["intradayTickers"].split(",") if x.strip()][:15]
                eq_req = {"NSE": [self.tokens[s]["token"] for s in wanted_eq if s in self.tokens]}
                eq_q = self._fetch_quotes(tok, eq_req) if eq_req["NSE"] else {}
                for sym in wanted_eq:
                    tk = self.tokens.get(sym, {}).get("token", "")
                    sp_px = eq_q.get(tk, {}).get("ltp", 0.0)
                    if sp_px <= 0 and self.bars_5m.get(sym):
                        sp_px = self.bars_5m[sym][-1]["c"]
                    if sp_px > 0:
                        with self.lock:
                            if eq_q.get(tk, {}).get("close", 0) > 0:
                                self.prev_close[sym] = eq_q[tk]["close"]
                            self.live_ticks[sym] = {"ltp": round2(sp_px), "oi": 0, "vol": eq_q.get(tk, {}).get("vol", 0), "ts": now_ts}
                        self._assign_stock_options(sym, sp_px, settings)
                self.connected = True
                self.boot_date = now_ist().strftime("%Y-%m-%d")
                self.mode_label = "mSTOCK LIVE ENGINE v3.7 Pro"
                self._start_poller()
                return True
            except Exception as e:
                self.last_error = str(e)[:220]
                self.connected = False
                return False

    def _start_poller(self):
        if self.rest_poller_running:
            return
        self.rest_poller_running = True

        def loop():
            while True:
                mkt_open = is_market_open_ist()
                try:
                    ok, tok = self.has_token()
                    if not ok or not self.connected or self.token_invalid:
                        time.sleep(3)
                        continue
                    with self.lock:
                        req: Dict[str, List[str]] = {}
                        for v in self.tokens.values():
                            lst = req.setdefault(v["exch"], [])
                            if v["token"] not in lst: lst.append(v["token"])
                    q = self._fetch_quotes(tok, req)
                    now_ts = time.time()
                    settings = load_settings()
                    got_toks = set(q.keys())
                    with self.lock:
                        for tk, qv in q.items():
                            for k in [kk for kk, vv in self.tokens.items() if str(vv.get("token")) == tk]:
                                if qv.get("close", 0) > 0:
                                    self.prev_close[k] = qv["close"]
                                self.live_ticks[k] = {"ltp": qv["ltp"], "oi": qv.get("oi", 0), "vol": qv.get("vol", 0),
                                                      "bid": qv.get("bid", 0.0), "ask": qv.get("ask", 0.0), "ts": now_ts}
                                if k.startswith(("OI_", "FUT_", "STKFUT_")):
                                    pass
                                elif k.startswith(("OPTC_", "STKOPT_")) or "_CE_" in k or "_PE_" in k:
                                    self._update_opt_bar_1m(k, qv["ltp"], now_ts, qv.get("vol"), qv.get("open", 0.0))
                                elif mkt_open:
                                    self._update_live_bar(k, qv["ltp"], now_ts, qv.get("vol"))

                    if mkt_open:
                        for ik in INDEX_SPECS:
                            if self.tokens.get(ik, {}).get("token") not in got_toks:
                                self._poll_index_history(ik, tok)

                    if time.time() - self.last_missing_idx_try > 45:
                        wanted_eq_chk = [x.strip().upper().replace(".NS", "") for x in settings["intradayTickers"].split(",") if x.strip()][:15]
                        with self.lock:
                            missing_keys = [ik for ik in INDEX_SPECS if len(self.bars_5m.get(ik, [])) < 15]
                            missing_keys += [s for s in wanted_eq_chk if s in self.tokens and len(self.bars_5m.get(s, [])) < 15]
                        if missing_keys:
                            self.last_missing_idx_try = time.time()
                            self._seed_history(tok, only_keys=missing_keys)

                    for ik, sp in INDEX_SPECS.items():
                        spot = self.live_ticks.get(ik, {}).get("ltp", 0.0)
                        if spot > 0 and abs(spot - self.opt_meta.get(ik, {}).get("atm", 0)) > sp["step"] * 0.7:
                            self._assign_index_options(ik, spot, settings)

                    if is_stock_options_enabled(settings):
                        for sym in [x.strip().upper().replace(".NS", "") for x in settings["intradayTickers"].split(",") if x.strip()][:15]:
                            s_ltp = self.live_ticks.get(sym, {}).get("ltp", 0.0)
                            sm = self.stk_opt_meta.get(sym, {})
                            step_v = float(sm.get("step", 0.0) or 0.0)
                            if s_ltp > 0 and (not sm or (step_v > 0 and abs(s_ltp - float(sm.get("atm", 0.0))) > step_v * 0.7)):
                                self._assign_stock_options(sym, s_ltp, settings)

                    if mkt_open and time.time() - self.last_seed > 150:
                        self._reseed_async(tok)
                except Exception as e:
                    self.last_error = f"Poller err: {e}"[:180]
                time.sleep(1.5 if mkt_open else 20.0)

        threading.Thread(target=loop, daemon=True).start()

    def _sync_open_option_tokens(self, live_prices: Dict[str, float]):
        """Keep open option contracts subscribed + priced even after the ITM strike moves on."""
        with self.trade_engine.lock:
            open_opt = [dict(t) for t in self.trade_engine.trades if t["status"] == "OPEN" and t["segment"] in ("OPTION", "STOCK_OPTION")]
        keep = set()
        with self.lock:
            for t in open_opt:
                pk = t["priceKey"]; keep.add(pk)
                if pk not in self.tokens and t.get("symboltoken"):
                    self.tokens[pk] = {"token": t["symboltoken"], "exch": t["exchange"], "symbol": t["tradingsymbol"], "strike": 0,
                                       "optType": "CE" if t.get("optType") == "CALL" else "PE", "lotSize": t["lotSize"], "under": t.get("indexKey", "NIFTY")}
                v = self.live_ticks.get(pk)
                if v and v.get("ltp", 0) > 0: live_prices[pk] = v["ltp"]
            for k in [k for k in self.tokens if k.startswith("OPTC_") and k not in keep]:
                self.tokens.pop(k, None); self.live_ticks.pop(k, None)

    def has_today_data(self, today: str) -> bool:
        """True only for REAL today data: API candles dated today, or live bars that actually moved.
        (Flat ticks on an exchange holiday must not count - quotes then just repeat the last close.)"""
        with self.lock:
            if any(d == today for d in self.hist_days.values()): return True
            for k in INDEX_SPECS:
                tb = [b for b in self.bars_5m.get(k, []) if b["day"] == today]
                if len(tb) >= 2 and max(b["h"] for b in tb) > min(b["l"] for b in tb): return True
        return False

    def start_engine_loop(self):
        if self.engine_running:
            return
        self.engine_running = True

        def loop():
            while True:
                try:
                    snap = self.build_snapshot()
                    with self._snap_lock:
                        self._snap, self._snap_ts = snap, time.time()
                except Exception:
                    logger.exception("engine loop error")
                time.sleep(2.0 if is_market_open_ist() else 8.0)

        threading.Thread(target=loop, daemon=True).start()

    def start_watchdog(self):
        if self.watchdog_running:
            return
        self.watchdog_running = True

        def loop():
            while True:
                time.sleep(25)
                ok, _ = self.has_token()
                today = now_ist().strftime("%Y-%m-%d")
                if (not ok or self.token_invalid) and self.auto_login_possible() and time.time() - self.last_auto_try > 120:
                    self.auto_login()
                elif ok and (not self.connected or (self.boot_date and self.boot_date != today)) and time.time() - self.last_boot_try > 60:
                    threading.Thread(target=self.bootstrap, daemon=True).start()

        threading.Thread(target=loop, daemon=True).start()

    def get_snapshot(self) -> Optional[Dict[str, Any]]:
        with self._snap_lock:
            snap, ts = self._snap, self._snap_ts
        if snap is None:
            return None
        out = dict(snap)
        out["snapAgeSec"] = round(time.time() - ts, 1)
        return out

    def _persist_oi_base(self):
        try:
            with open(self._oi_file, "w", encoding="utf-8") as f: json.dump({"oi": self.oi_base, "fut": self.fut_base}, f)
        except Exception: pass

    def _record_veto(self, ik: str, reason: str, day: str):
        """Counts each distinct veto EPISODE per day -> shows which filter is blocking trades (tuning data)."""
        reason = re.sub(r"\s+", " ", re.sub(r"\([^)]*\)|[\d.]+R?", "", reason)).strip()      # group "TOO CLOSE (0.4R)" variants together
        if self.veto_last.get(ik) == reason: return
        self.veto_last[ik] = reason
        d = self.veto_counts.setdefault(day, {}); d[reason] = d.get(reason, 0) + 1

    def calc_oi_and_fut_state(self, ik: str, ticks_copy: Dict[str, Any], today_str: str) -> Dict[str, Any]:
        """Computes ATM±3 Call/Put OI Support-Resistance Walls, intraday OI delta, and Futures OI Buildup."""
        ce_map: Dict[int, float] = {}
        pe_map: Dict[int, float] = {}
        prefix = f"OI_{ik}_"
        with self.lock:
            oi_items = [
                (k, int(v.get("strike", 0) or 0), str(v.get("optType", "")))
                for k, v in self.tokens.items() if k.startswith(prefix)
            ]
        for k, st, ot in oi_items:
            oi = float(ticks_copy.get(k, {}).get("oi", 0) or 0)
            if oi <= 0 or st <= 0:
                continue
            if ot == "CE":
                ce_map[st] = oi
            elif ot == "PE":
                pe_map[st] = oi
        ce_tot, pe_tot = sum(ce_map.values()), sum(pe_map.values())
        call_wall = max(ce_map, key=ce_map.get) if ce_map else 0
        put_wall = max(pe_map, key=pe_map.get) if pe_map else 0
        base_k = f"{today_str}_{ik}"
        if ce_tot > 0 and pe_tot > 0 and base_k not in self.oi_base:
            self.oi_base[base_k] = {"ce": ce_tot, "pe": pe_tot}
            self._persist_oi_base()
        ob = self.oi_base.get(base_k, {"ce": ce_tot, "pe": pe_tot})
        ce_chg, pe_chg = ce_tot - ob["ce"], pe_tot - ob["pe"]

        ft = ticks_copy.get(f"FUT_{ik}", {})
        fp, foi = float(ft.get("ltp", 0) or 0), float(ft.get("oi", 0) or 0)
        fut_state, fut_p_pct, fut_oi_pct = "NO_DATA", 0.0, 0.0
        if fp > 0 and foi > 0:
            if base_k not in self.fut_base:
                _pcl = float(self.prev_close.get(f"FUT_{ik}", 0.0) or 0.0)      # price change vs PREVIOUS CLOSE (not vs server start)
                self.fut_base[base_k] = {"p": _pcl if _pcl > 0 else fp, "oi": foi}
                self._persist_oi_base()
            fb = self.fut_base[base_k]
            fut_p_pct = round2((fp - fb["p"]) / max(1.0, fb["p"]) * 100.0)
            fut_oi_pct = round2((foi - fb["oi"]) / max(1.0, fb["oi"]) * 100.0)
            if abs(fut_p_pct) < 0.08 or abs(fut_oi_pct) < 0.25:
                fut_state = "FLAT"
            elif fut_p_pct > 0 and fut_oi_pct > 0:
                fut_state = "LONG_BUILDUP"
            elif fut_p_pct < 0 and fut_oi_pct > 0:
                fut_state = "SHORT_BUILDUP"
            elif fut_p_pct > 0 and fut_oi_pct < 0:
                fut_state = "SHORT_COVERING"
            else:
                fut_state = "LONG_UNWINDING"
        return {
            "callWall": call_wall, "putWall": put_wall,
            "pcr": round2(pe_tot / ce_tot) if ce_tot > 0 else 0.0,
            "ceOiTot": round2(ce_tot), "peOiTot": round2(pe_tot),
            "ceOiChg": round2(ce_chg), "peOiChg": round2(pe_chg),
            "futLtp": round2(fp), "futOi": round2(foi),
            "futState": fut_state, "futPricePct": fut_p_pct, "futOiPct": fut_oi_pct
        }

    def calc_stock_fut_state(self, sym: str, ticks_copy: Dict[str, Any], today_str: str) -> Dict[str, Any]:
        """Computes near-month Stock Futures (FUTSTK) OI buildup state for one F&O stock."""
        ft = ticks_copy.get(f"STKFUT_{sym}", {})
        fp, foi = float(ft.get("ltp", 0) or 0), float(ft.get("oi", 0) or 0)
        base_k = f"{today_str}_STKFUT_{sym}"
        fut_state, fut_p_pct, fut_oi_pct = "NO_DATA", 0.0, 0.0
        if fp > 0 and foi > 0:
            if base_k not in self.fut_base:
                _pcl = float(self.prev_close.get(f"STKFUT_{sym}", 0.0) or 0.0)
                self.fut_base[base_k] = {"p": _pcl if _pcl > 0 else fp, "oi": foi}
                self._persist_oi_base()
            fb = self.fut_base[base_k]
            fut_p_pct = round2((fp - fb["p"]) / max(1.0, fb["p"]) * 100.0)
            fut_oi_pct = round2((foi - fb["oi"]) / max(1.0, fb["oi"]) * 100.0)
            if abs(fut_p_pct) < 0.12 or abs(fut_oi_pct) < 0.30:
                fut_state = "FLAT"
            elif fut_p_pct > 0 and fut_oi_pct > 0:
                fut_state = "LONG_BUILDUP"
            elif fut_p_pct < 0 and fut_oi_pct > 0:
                fut_state = "SHORT_BUILDUP"
            elif fut_p_pct > 0 and fut_oi_pct < 0:
                fut_state = "SHORT_COVERING"
            else:
                fut_state = "LONG_UNWINDING"
        return {
            "futLtp": round2(fp), "futOi": round2(foi),
            "futState": fut_state, "futPricePct": fut_p_pct, "futOiPct": fut_oi_pct
        }

    def _eval_stock_options(self, stocks_out: List[Dict[str, Any]], ticks_copy: Dict[str, Any],
                            pc_copy: Dict[str, float], opt_bars_copy: Dict[str, List[Dict[str, Any]]],
                            opt_open_copy: Dict[str, float], nifty_sig: Dict[str, Any],
                            part_oi: Dict[str, Any], settings: Dict[str, Any],
                            today_str: str, locked: bool, lock_msg: str, vix: float,
                            banned_set: set) -> List[Dict[str, Any]]:
        """v3.6 Dynamic Stock ATM Option Engine (Read-Only on score_equity() outputs)."""
        if not is_stock_options_enabled(settings):
            return []
        opt_wait_min = get_option_open_wait_min(settings)
        prime_ok, prime_msg = is_option_prime_window(open_wait_min=opt_wait_min)
        if not settings.get("primeTimeOnly", True) or ALLOW_CLOSED_SIGNALS:
            prime_ok = True
        max_spread = float(settings.get("stockOptMaxSpreadPct", 1.5))
        vix_block = vix > 0 and vix > float(settings.get("vixMax", 22))
        n_cp = int(nifty_sig.get("callProb", 50) or 50)
        n_pp = int(nifty_sig.get("putProb", 50) or 50)
        nifty_strong_bull = (n_cp >= 70 and (n_cp - n_pp) >= 14)
        nifty_strong_bear = (n_pp >= 70 and (n_pp - n_cp) >= 14)

        out: List[Dict[str, Any]] = []
        for s in stocks_out:
            sym = s["sym"]
            spot = float(s["price"])
            spot_pct = float(s["pct"])
            cp, pp = int(s["callProb"]), int(s["putProb"])
            is_call = cp >= pp
            prob = int(s["prob"])
            meta = self.stk_opt_meta.get(sym) or {}
            ce_k, pe_k = f"STKOPT_{sym}_CE_ATM", f"STKOPT_{sym}_PE_ATM"
            opt_key = ce_k if is_call else pe_k
            opp_key = pe_k if is_call else ce_k
            tok_info = self.tokens.get(opt_key) or {}
            lot_sz = int(tok_info.get("lotSize") or meta.get("lotSize") or 0)
            fut_ctx = self.calc_stock_fut_state(sym, ticks_copy, today_str)
            fs = fut_ctx["futState"]
            fut_aligned = (is_call and fs == "LONG_BUILDUP") or ((not is_call) and fs == "SHORT_BUILDUP")

            if sym in banned_set:
                out.append({
                    "sym": sym, "name": s["name"], "sector": SECTOR_MAP.get(sym, sym), "spot": spot, "spotPct": spot_pct,
                    "side": "WAIT", "action": "STKOPT VETO: NSE F&O BAN", "locked": True, "isFno": True, "banned": True,
                    "activeProb": prob, "callProb": cp, "putProb": pp, "optExch": "NFO", "optKey": opt_key,
                    "strikeName": f"{sym} F&O BAN", "tradingsymbol": "", "symboltoken": "", "strike": 0,
                    "expiryLabel": meta.get("expiryLabel", "--"), "optLtp": 0.0, "optSl": 0.0, "optT1": 0.0, "optT2": 0.0,
                    "lotSize": lot_sz, "lots": 1, "estCost": 0.0, "estRiskRs": 0.0, "premiumOk": False,
                    "futCtx": fut_ctx, "futAligned": False, "optMtf": {"mtfTag": "F&O BAN"}, "paTag": s.get("paTag", ""),
                    "trendDots": s.get("trendDots", []), "rank": 0
                })
                continue

            if not tok_info.get("token") or lot_sz <= 0:
                out.append({
                    "sym": sym, "name": s["name"], "sector": SECTOR_MAP.get(sym, sym), "spot": spot, "spotPct": spot_pct,
                    "side": "WAIT", "action": "NON-F&O / LOADING OPT", "locked": True, "isFno": False, "banned": False,
                    "activeProb": prob, "callProb": cp, "putProb": pp, "optExch": "NFO", "optKey": opt_key,
                    "strikeName": f"{sym} (NON-F&O)", "tradingsymbol": "", "symboltoken": "", "strike": 0,
                    "expiryLabel": "--", "optLtp": 0.0, "optSl": 0.0, "optT1": 0.0, "optT2": 0.0,
                    "lotSize": 0, "lots": 0, "estCost": 0.0, "estRiskRs": 0.0, "premiumOk": False,
                    "futCtx": fut_ctx, "futAligned": False, "optMtf": {"mtfTag": "NON-F&O"}, "paTag": s.get("paTag", ""),
                    "trendDots": s.get("trendDots", []), "rank": 0
                })
                continue

            t_tick = ticks_copy.get(opt_key, {})
            o_tick = ticks_copy.get(opp_key, {})
            opt_ltp = float(t_tick.get("ltp", 0.0) or 0.0)
            opp_ltp = float(o_tick.get("ltp", 0.0) or 0.0)
            bid_p, ask_p = float(t_tick.get("bid", 0.0) or 0.0), float(t_tick.get("ask", 0.0) or 0.0)

            ob1m = opt_bars_copy.get(opt_key) or []
            opp1m = opt_bars_copy.get(opp_key) or []
            opt_closes = [x["c"] for x in ob1m]
            opt_ema9 = ema_series(opt_closes, 9)[-1] if len(opt_closes) >= 5 else opt_ltp
            if opt_ltp > 0:
                premium_ok = (opt_ltp >= opt_ema9 * 0.995) if len(opt_closes) >= 5 else ((len(opt_closes) >= 2) or (_CLOCK[0] is not None))
            else:
                premium_ok = False

            t_open = float(opt_open_copy.get(f"{today_str}_{opt_key}", 0.0) or pc_copy.get(opt_key, 0.0))
            o_open = float(opt_open_copy.get(f"{today_str}_{opp_key}", 0.0) or pc_copy.get(opp_key, 0.0))
            mtf = eval_stock_option_mtf(ob1m, opp1m, t_open, o_open, is_call, spot_pct, opt_ltp, bid_p, ask_p, max_spread)

            eff_cp, eff_pp, eff_prob = cp, pp, prob
            if mtf["ready"] and mtf["lowVolPullback"] and fut_aligned and mtf["deltaSyncOk"] and mtf["oppBreakdown"]:
                if is_call:
                    eff_cp = int(clamp(eff_cp + 6, 0, 100))
                else:
                    eff_pp = int(clamp(eff_pp + 6, 0, 100))
                eff_prob = eff_cp if is_call else eff_pp
                mtf["boostApplied"] = 6
                mtf["mtfTag"] = (mtf["mtfTag"] + " · +6 FUT-PB").strip(" ·")

            nifty_contra = (is_call and nifty_strong_bear and eff_prob < 78) or ((not is_call) and nifty_strong_bull and eff_prob < 78)
            fii_contra = (
                (fs != "NO_DATA" and part_oi.get("bias") == "BEAR_LEAN" and is_call and fs not in ("LONG_BUILDUP", "SHORT_COVERING"))
                or (fs != "NO_DATA" and part_oi.get("bias") == "BULL_LEAN" and (not is_call) and fs not in ("SHORT_BUILDUP", "LONG_UNWINDING"))
            )
            fut_contra = (is_call and fs == "SHORT_BUILDUP") or ((not is_call) and fs == "LONG_BUILDUP")
            low_vix_fut_block = bool(settings.get("lowVixNeedsFut", True)) and fs != "NO_DATA" and (0 < vix < 14.0) and (not fut_aligned)

            so_locked = locked or (not prime_ok)
            side, act = "WAIT", f"WAIT ({eff_prob}%)"
            if locked:
                act = lock_msg
            elif not prime_ok:
                act = prime_msg
            elif opt_ltp <= 1.0:
                act = "WAIT — OPTION LTP LOADING"
            elif s["side"] not in ("BUY", "SELL"):
                act = f"CASH {s['action']}"
            elif vix_block:
                act = f"WAIT — VIX {vix} > {settings.get('vixMax', 22)}"
            elif mtf["spreadVeto"]:
                act = f"STKOPT VETO: WIDE SPREAD ({mtf['spreadPct']}%)"
            elif mtf["freakWick"]:
                act = "STKOPT VETO: FREAK SPIKE WICK"
            elif not mtf["deltaSyncOk"]:
                act = "STKOPT VETO: OPT LAG / IV CRUSH"
            elif not premium_ok:
                act = "STKOPT VETO: THETA (< 1m EMA9)"
            elif mtf["ready"] and not mtf["targetStrong"]:
                act = "STKOPT VETO: OPT < 1m VWAP"
            elif mtf["ready"] and opp_ltp > 0 and not mtf["oppBreakdown"]:
                act = "STKOPT VETO: OPP ATM NOT BREAKING"
            elif mtf["ready"] and (not mtf["mtf5mOk"] or not mtf["mtf10mOk"]):
                act = "STKOPT VETO: 5m/10m OPT WEAK"
            elif fut_contra:
                act = f"STKOPT VETO: STKFUT {fs}"
            elif fii_contra:
                act = "STKOPT VETO: FII BIAS CONFLICT"
            elif low_vix_fut_block:
                act = "STKOPT VETO: LOW-VIX NEEDS FUT"
            elif nifty_contra:
                act = "STKOPT VETO: NIFTY OPPOSITE TREND"
            elif eff_prob >= int(settings.get("stockOptMinPct", 65)) and abs(eff_cp - eff_pp) >= 14:
                side = "CALL" if is_call else "PUT"
                act = ("STRONG " if eff_prob >= int(settings.get("stockOptAutoMinPct", 72)) else "BUY ") + side

            strike_val = tok_info.get("strike", meta.get("atm", 0))
            st_lbl = int(strike_val) if float(strike_val).is_integer() else strike_val
            strike_name = f"{sym} {st_lbl} {'CE' if is_call else 'PE'}"
            spot_sl_d = float(s.get("riskPerShare", max(1.0, spot * 0.005)))
            sl_pts = round2(clamp(spot_sl_d * 0.52, max(1.5, opt_ltp * 0.06), max(3.0, opt_ltp * 0.16))) if opt_ltp > 0 else 0.0
            opt_sl = tick_round(max(0.5, opt_ltp - sl_pts)) if opt_ltp > 0 else 0.0
            opt_t1 = tick_round(opt_ltp + max(2.0, sl_pts * float(settings.get("optFastT1Mult", 1.25)))) if opt_ltp > 0 else 0.0
            opt_t2 = tick_round(opt_ltp + sl_pts * float(settings.get("rrTarget2", 2.5))) if opt_ltp > 0 else 0.0

            checks = [
                [f"Score {int(settings.get('stockOptMinPct', 65))}%+", eff_prob >= int(settings.get("stockOptMinPct", 65))],
                ["CALL-PUT gap 14+", abs(eff_cp - eff_pp) >= 14],
                ["Stock chart signal", s["side"] in ("BUY", "SELL")],
                ["Premium > EMA9", bool(premium_ok)],
                ["Spot-Option sync", bool(mtf["deltaSyncOk"])],
                ["Spread OK", not mtf["spreadVeto"] and not mtf["freakWick"]],
                ["Option MTF", bool(mtf["ready"] and mtf["targetStrong"] and mtf["mtf5mOk"] and mtf["mtf10mOk"] and (mtf["oppBreakdown"] or opp_ltp <= 0))],
                ["FUT OI support", not (fut_contra or fii_contra or low_vix_fut_block)],
                ["NIFTY support", not nifty_contra],
                ["VIX OK", not vix_block],
            ]
            out.append({
                "checks": checks,
                "sym": sym, "name": s["name"], "sector": SECTOR_MAP.get(sym, sym),
                "spot": spot, "spotPct": spot_pct, "side": side, "action": act,
                "locked": so_locked, "isFno": True, "banned": False,
                "activeProb": eff_prob, "callProb": eff_cp, "putProb": eff_pp,
                "optExch": "NFO", "optKey": opt_key, "strike": strike_val,
                "strikeName": strike_name, "tradingsymbol": tok_info.get("symbol", strike_name),
                "symboltoken": tok_info.get("token", ""), "expiryLabel": meta.get("expiryLabel", "--"),
                "optLtp": round2(opt_ltp), "optSl": opt_sl, "optT1": opt_t1, "optT2": opt_t2,
                "lotSize": lot_sz, "lots": 1, "qty": lot_sz,
                "estCost": round2(opt_ltp * lot_sz), "estRiskRs": round2(sl_pts * lot_sz),
                "premiumOk": premium_ok, "futCtx": fut_ctx, "futAligned": fut_aligned,
                "optMtf": mtf, "paTag": s.get("paTag", ""), "trendDots": s.get("trendDots", []), "rank": 0
            })

        out.sort(key=lambda x: (
            1 if (x["side"] in ("CALL", "PUT") and x["premiumOk"] and not x["locked"]) else 0,
            1 if x["isFno"] and not x["banned"] else 0,
            x["activeProb"],
            1 if x["futAligned"] else 0
        ), reverse=True)
        for idx_i, row in enumerate(out, 1):
            row["rank"] = idx_i
        return out

    def get_diag(self) -> Dict[str, Any]:
        s = load_settings()
        cap = float(s.get("tradeCapital", 25000.0))
        lev = int(s.get("leverage", 5))
        mb = max(0.50, min(1.0, float(s.get("marginBufferPct", 0.88))))
        with self.lock:
            idx_bars = {ik: len(self.bars_5m.get(ik, [])) for ik in INDEX_SPECS}
            idx_ltp = {ik: self.live_ticks.get(ik, {}).get("ltp", 0.0) for ik in INDEX_SPECS}
            opt_pools = {ik: len(self.opt_pools.get(ik, [])) for ik in INDEX_SPECS}
            eq_loaded = sorted([
                k for k, v in self.tokens.items()
                if v.get("exch") == "NSE" and k not in INDEX_SPECS
                and "_CE_" not in k and "_PE_" not in k and not k.startswith(("OPTC_", "OI_", "FUT_", "STKOPT_", "STKFUT_"))
            ])
            stkopt_loaded = sorted(self.stk_opt_meta.keys())
        return {
            "indexBars5m": idx_bars, "indexLtp": idx_ltp, "optPools": opt_pools,
            "restOk": self.stats["restOk"], "restFail": self.stats["restFail"],
            "histOk": self.stats["histOk"], "histFail": self.stats["histFail"],
            "tradeCapital": cap, "leverage": lev, "marginBufferPct": mb,
            "buyingPower": round2(cap * lev * mb),
            "optionCapital": float(s.get("optionCapital", 25000.0)),
            "optionMaxLots": int(s.get("optionMaxLots", 2)),
            "optionRiskPct": float(s.get("optionRiskPct", 2.0)),
            "riskPerTradePct": float(s.get("riskPerTradePct", 1.5)),
            "hardMaxLots": HARD_MAX_LOTS, "hardMaxCapital": HARD_MAX_CAPITAL,
            "brokeragePerOrder": float(s.get("brokeragePerOrder", 10.0)),
            "usePriceActionMath": bool(s.get("usePriceActionMath", True)),
            "paGroupCap": float(s.get("paGroupCap", 38.0)),
            "chopFilter": bool(s.get("chopFilter", False)),
            "liveProofGate": bool(s.get("liveProofGate", True)),
            "stockMinPct": int(s.get("stockMinPct", 62)),
            "autoMinPct": int(s.get("autoMinPct", 72)),
            "enablePartialT1": bool(s.get("enablePartialT1", True)),
            "liveEnabled": LIVE_TRADING_ENABLED, "plannerViewOnly": PLANNER_VIEW_ONLY, "simulation": SIM_FEED,
            "autoFiiOk": fii_cache.auto_ok, "fiiErr": fii_cache.last_err,
            "participantOiOk": participant_cache.ok, "participantOiErr": participant_cache.err,
            "optionTradeIndices": str(s.get("optionTradeIndices", "NIFTY,BANKNIFTY")),
            "indexPaGroupCap": float(s.get("indexPaGroupCap", 30.0)),
            "optSlCooldownMin": int(s.get("optSlCooldownMin", 45)),
            "useOiOverlay": bool(s.get("useOiOverlay", True)),
            "enableEquityProfitLock": bool(s.get("enableEquityProfitLock", False)),
            "onePerSector": bool(s.get("onePerSector", True)),
            "enableOptionMtfTrigger": bool(s.get("enableOptionMtfTrigger", True)),
            "optionMtfEffective": is_option_mtf_enabled(s),
            "optionMtfPullbackBoost": int(s.get("optionMtfPullbackBoost", 8)),
            "optionOpenWaitMin": get_option_open_wait_min(s),
            "enableStockOptions": is_stock_options_enabled(s),
            "stockOptFixedLots": 1,
            "maxOpenStockOption": int(s.get("maxOpenStockOption", 2)),
            "maxStockOptionTradesPerDay": int(s.get("maxStockOptionTradesPerDay", 5)),
            "stockOptDailyMaxLossRs": float(s.get("stockOptDailyMaxLossRs", 3500.0)),
            "loadedStockOptCount": len(stkopt_loaded), "loadedStockOptTickers": stkopt_loaded,
            "fnoBanOk": fno_ban_cache.ok, "fnoBanCount": len(fno_ban_cache.banned), "fnoBanList": sorted(fno_ban_cache.banned),
            "loadedEquityCount": len(eq_loaded), "loadedEquityTickers": eq_loaded
        }

    def selfcheck(self) -> Dict[str, Any]:
        ok, tok = self.has_token()
        st = load_settings()
        res: Dict[str, Any] = {"time": ist_str(), "version": "3.7"}
        res["env"] = {
            "apiKey": bool(get_api_key()), "adminPin": len(st["adminPin"]) >= 6,
            "tradePin": len(st["tradePin"]) >= 6, "activationCodes": bool(st["activationCodes"]),
            "liveEnabled": LIVE_TRADING_ENABLED, "db": self.trade_engine.store.backend,
            "allowClosedSignals": ALLOW_CLOSED_SIGNALS
        }
        res["token"] = "simulation" if SIM_FEED else (self.validate_token(tok)[0] if ok else "missing")
        res["diag"] = self.get_diag()
        with self.lock:
            res["spotTokens"] = {k: self.tokens.get(k, {}).get("token") for k in INDEX_SPECS}
            res["optionTokens"] = {k: v.get("symbol") for k, v in self.tokens.items() if "_CE_" in k or "_PE_" in k}
            res["lotSizes"] = {k: m.get("lotSize") for k, m in self.opt_meta.items()}
            res["expiries"] = {k: m.get("expiryLabel") for k, m in self.opt_meta.items()}
            res["lastBar"] = {k: (v[-1]["day"] + " " + v[-1]["hhmm"]) for k, v in self.bars_5m.items() if v}
            res["feedAgeSec"] = {k: round(time.time() - v["ts"], 1) for k, v in self.live_ticks.items() if k in INDEX_SPECS}
        res["barEndStamped"] = self.bar_end_stamped
        if ok and not SIM_FEED:
            pk, rows = self.order_mgr.get_open_positions()
            res["positionsApi"] = {"reachable": pk, "openCount": len(rows)}
        return res

    def _eval_one_index(self, ik: str, bars_copy, ticks_copy, pc_copy, macro_an, fii_net,
                        settings, mkt_open, locked, lock_msg, vix: float = 0.0,
                        oi_st: Optional[Dict[str, Any]] = None, mtf_allowed: bool = True,
                        opt_bars_copy: Optional[Dict[str, List[Dict[str, Any]]]] = None,
                        opt_open_copy: Optional[Dict[str, float]] = None,
                        early_opt_window: bool = False) -> Dict[str, Any]:
        sp = INDEX_SPECS[ik]
        nb5 = bars_copy.get(ik, [])
        live_spot = ticks_copy.get(ik, {}).get("ltp", 0.0)
        if len(nb5) < 15:
            fallback_spot = live_spot or (nb5[-1]["c"] if nb5 else 0.0)
            pc = pc_copy.get(ik, fallback_spot)
            pct = round2(((fallback_spot - pc) / pc) * 100.0) if (pc and fallback_spot > 0) else 0.0
            return {
                "indexKey": ik, "label": sp["label"], "optExch": sp["optExch"], "side": "WAIT", "action": "LOADING...",
                "activeProb": 0, "callProb": 0, "putProb": 0, "locked": True, "spot": round2(fallback_spot),
                "prevClose": round2(pc), "pct": pct, "bars5mCount": len(nb5), "trendDots": calc_trend_dots(nb5, 6),
                "paTag": "Loading", "strikeName": "--", "optLtp": 0.0, "optSl": 0.0, "optT1": 0.0, "optT2": 0.0,
                "lots": 0, "lotSize": sp["defaultLot"], "premiumOk": False, "expiryLabel": "--"
            }

        spot = live_spot or nb5[-1]["c"]
        pc = pc_copy.get(ik, nb5[0]["o"])
        pct = round2(((spot - pc) / pc) * 100.0) if pc else 0.0
        sc = score_index(nb5, spot, settings, fii_net, macro_an["net"])
        atr, box, d5, d15, pa = sc["atr"], sc["box"], sc["d5"], sc["d15"], sc["pa"]
        cp, pp, is_call, prob = sc["cp"], sc["pp"], sc["is_call"], sc["prob"]

        ce_k, pe_k = f"{ik}_CE_ITM", f"{ik}_PE_ITM"
        ce_oi = ticks_copy.get(ce_k, {}).get("oi", 0) or 0
        pe_oi = ticks_copy.get(pe_k, {}).get("oi", 0) or 0
        pcr = round2(pe_oi / ce_oi) if ce_oi > 0 else 1.0
        opt_key = ce_k if is_call else pe_k
        opt_ltp = ticks_copy.get(opt_key, {}).get("ltp", 0.0)

        # 1-minute resampled Option OHLCV + EMA9 Theta filter + v3.5 Smart Futures-Aligned Option MTF
        opp_key = pe_k if is_call else ce_k
        opp_ltp = ticks_copy.get(opp_key, {}).get("ltp", 0.0)
        ob_map = opt_bars_copy if opt_bars_copy is not None else self.opt_bars_1m
        ob1m = ob_map.get(opt_key) or []
        opp1m = ob_map.get(opp_key) or []
        opt_closes = [x["c"] for x in ob1m]
        opt_ema9 = ema_series(opt_closes, 9)[-1] if len(opt_closes) >= 5 else opt_ltp
        if opt_ltp > 0:
            if len(opt_closes) >= 5:
                premium_ok = opt_ltp >= opt_ema9 * 0.995
            else:
                premium_ok = (len(opt_closes) >= 2) or (_CLOCK[0] is not None)
        else:
            premium_ok = True

        today_s = now_ist().strftime("%Y-%m-%d")
        oo_map = opt_open_copy if opt_open_copy is not None else self.opt_session_open
        t_open = float(oo_map.get(f"{today_s}_{opt_key}", 0.0) or pc_copy.get(opt_key, 0.0))
        o_open = float(oo_map.get(f"{today_s}_{opp_key}", 0.0) or pc_copy.get(opp_key, 0.0))
        mtf_on = is_option_mtf_enabled(settings) and mtf_allowed
        mtf = eval_option_mtf(ob1m, opp1m, t_open, o_open) if mtf_on else {
            "ready": False, "bars": 0, "targetStrong": True, "oppBreakdown": True,
            "lowVolPullback": False, "boostApplied": 0, "targetVwap": 0.0,
            "targetEma9": round2(opt_ema9), "oppEma9": 0.0, "hasOptVol": False, "mtfTag": "MTF OFF"
        }

        fs = (oi_st or {}).get("futState", "NO_DATA")
        fut_aligned = (is_call and fs == "LONG_BUILDUP") or ((not is_call) and fs == "SHORT_BUILDUP")
        mtf_veto_msg = ""
        if mtf_on and opt_ltp > 0 and opp_ltp > 0:
            if mtf["ready"]:
                if not mtf["targetStrong"]:
                    mtf_veto_msg = "MTF VETO: OPT < 1m VWAP/EMA9"
                elif not mtf["oppBreakdown"]:
                    mtf_veto_msg = "MTF VETO: OPP OPT NOT BREAKING"
                elif early_opt_window and not (mtf["lowVolPullback"] and fut_aligned):
                    mtf_veto_msg = "MTF WAIT: EARLY 9:25 NEEDS FULL ALIGN"
                elif mtf["lowVolPullback"] and fut_aligned:
                    boost = int(settings.get("optionMtfPullbackBoost", 8))
                    if boost > 0:
                        if is_call:
                            cp = int(clamp(cp + boost, 0, 100))
                        else:
                            pp = int(clamp(pp + boost, 0, 100))
                        prob = cp if is_call else pp
                        mtf["boostApplied"] = boost
                        mtf["mtfTag"] = (mtf["mtfTag"] + f" · +{boost} FUT-PB").strip(" ·")
            elif early_opt_window:
                mtf_veto_msg = "MTF WAIT: EARLY 9:25 WARMUP"

        opt_wait_min = get_option_open_wait_min(settings)
        prime_ok, prime_msg = is_option_prime_window(open_wait_min=opt_wait_min)
        if not settings.get("primeTimeOnly", True) or ALLOW_CLOSED_SIGNALS:
            prime_ok = True
        trend_ok = (is_call and d5 == "BULL" and d15 != "BEAR") or ((not is_call) and d5 == "BEAR" and d15 != "BULL")
        vix_block = vix > 0 and vix > float(settings.get("vixMax", 22))
        macro_conflict = bool(settings.get("macroConflictBlock", True)) and macro_an.get("strong") and (
            (is_call and macro_an.get("bias") == "BEARISH") or ((not is_call) and macro_an.get("bias") == "BULLISH")
        )
        side, act = "WAIT", f"WAIT ({prob}%)"
        if locked:
            act = lock_msg
        elif not prime_ok:
            locked = True
            act = prime_msg
        elif box["state"] == "FAKE":
            act = "WAIT — FAKE BREAK"
        elif box["state"] == "CHOP":
            act = "WAIT — CHOPPY BOX"
        elif str(box["state"]).startswith("LATE_"):
            act = "WAIT — EXTENDED (NO CHASE)"
        elif sc["paVeto"]:
            act = sc["paVetoMsg"]
        elif macro_conflict:
            act = "WAIT — GLOBAL MACRO CONFLICT"
        elif vix_block:
            act = f"WAIT — VIX {vix} > {settings.get('vixMax', 22)}"
        elif not trend_ok:
            act = "WAIT — 5m/15m TREND MISMATCH"
        elif not premium_ok:
            act = "WAIT — THETA DECAY (OPT < 1m EMA9)"
        elif mtf_veto_msg:
            act = mtf_veto_msg
        elif prob >= int(settings.get("optMinPct", 65)) and abs(cp - pp) >= 12:
            side = "CALL" if is_call else "PUT"
            act = ("STRONG " if prob >= int(settings.get("optAutoMinPct", 72)) else "BUY ") + side

        meta = self.opt_meta.get(ik, {})
        tok_info = self.tokens.get(opt_key, {})
        atm = int(round(spot / float(sp["step"])) * sp["step"])
        strike_num = tok_info.get("strike", atm - sp["step"] if is_call else atm + sp["step"])
        strike_name = f"{ik} {strike_num} {'CE' if is_call else 'PE'}"
        lot_sz = int(tok_info.get("lotSize") or meta.get("lotSize") or sp["defaultLot"])
        max_opt_sl = 45.0 if ik in ("SENSEX", "BANKNIFTY") else 26.0
        min_opt_sl = 12.0 if ik in ("SENSEX", "BANKNIFTY") else 8.0
        sl_pts = round2(clamp(atr * 1.35 * 0.56, min_opt_sl, max_opt_sl))
        dyn_be_pts = round2(max(8.0, sl_pts * float(settings.get("optQuickBeMult", 0.80))))
        dyn_t1_pts = round2(max(14.0, sl_pts * float(settings.get("optFastT1Mult", 1.25))))
        dyn_trail_pts = round2(max(6.0, sl_pts * float(settings.get("optPeakTrailMult", 0.60))))
        opt_sl = tick_round(max(5.0, opt_ltp - sl_pts)) if opt_ltp > 0 else 0.0
        opt_t1 = tick_round(opt_ltp + dyn_t1_pts) if opt_ltp > 0 else 0.0
        opt_t2 = tick_round(opt_ltp + sl_pts * 2.5) if opt_ltp > 0 else 0.0
        sz = calc_option_lots(float(settings.get("optionCapital", 25000.0)), opt_ltp, sl_pts, lot_sz,
                              float(settings.get("optionRiskPct", 2.0)), int(settings.get("optionMaxLots", 2)))
        return {
            "indexKey": ik, "label": sp["label"], "optExch": sp["optExch"], "side": side, "action": act,
            "locked": locked, "callProb": cp, "putProb": pp, "activeProb": prob, "spot": round2(spot),
            "prevClose": round2(pc), "pct": pct, "bars5mCount": len(nb5), "trendDots": calc_trend_dots(nb5, 6),
            "pcr": pcr, "vix": vix, "d5": d5, "d15": d15, "boxText": box["text"], "paTag": pa["paTag"],
            "cprType": pa["cprType"], "optKey": opt_key, "strikeName": strike_name,
            "tradingsymbol": tok_info.get("symbol", strike_name), "symboltoken": tok_info.get("token", ""),
            "expiryLabel": meta.get("expiryLabel", "AUTO NEXT EXPIRY"), "premiumOk": premium_ok,
            "optLtp": opt_ltp, "optSl": opt_sl, "optT1": opt_t1, "optT2": opt_t2,
            "dynBePts": dyn_be_pts, "dynT1Pts": dyn_t1_pts, "dynTrailPts": dyn_trail_pts,
            "lotSize": lot_sz, "lots": sz["lots"], "qty": sz["qty"], "estRiskRs": sz["estRiskRs"],
            "optMtf": mtf
        }

    def build_watchlist(self, stocks_out: List[Dict[str, Any]], so_out: List[Dict[str, Any]],
                        nifty_pct: float, settings: Dict[str, Any]) -> Dict[str, Any]:
        """v3.7 DISPLAY ONLY: Top-2 slots + Next-N preparation list. Never changes scores or entries."""
        n_next = int(settings.get("watchlistSize", 4))
        with self.trade_engine.lock:
            opened = [t for t in self.trade_engine.trades if t["status"] == "OPEN" and t["mode"] == "DEMO"]
        open_eq = {t["sym"] for t in opened if t["segment"] == "EQUITY"}
        open_so = {str(t.get("underSym", "")).upper() for t in opened if t["segment"] == "STOCK_OPTION"}
        stk = {s["sym"]: s for s in stocks_out}

        def row(sym, is_up, up_pct, down_pct, checks, ready_now, is_open, note):
            s = stk[sym]
            done = sum(1 for _, ok in checks if ok)
            rs = round2(float(s["pct"]) - nifty_pct)
            return {
                "sym": sym, "up": is_up, "upPct": up_pct, "downPct": down_pct,
                "ready": int(round(100.0 * done / max(1, len(checks)))),
                "pending": [lbl for lbl, ok in checks if not ok][:3],
                "signal": bool(ready_now), "open": bool(is_open), "rs": rs,
                "trigger": s["trigHi"] if is_up else s["trigLo"], "price": s["price"], "note": note,
            }

        def split(rows):
            rows.sort(key=lambda r: (r["open"], r["signal"], r["ready"], max(r["upPct"], r["downPct"]),
                                     r["rs"] if r["up"] else -r["rs"]), reverse=True)
            top = [r for r in rows if r["open"] or r["signal"]][:2]
            used = {r["sym"] for r in top}
            return {"top": top, "next": [r for r in rows if r["sym"] not in used][:n_next]}

        eq_rows = []
        for s in stocks_out:
            cp, pp = s["callProb"], s["putProb"]
            up = cp >= pp
            checks = [
                [f"Score {int(settings.get('stockMinPct', 62))}%+", s["prob"] >= int(settings.get("stockMinPct", 62))],
                ["BUY-SELL gap 14+", abs(cp - pp) >= 14],
                ["Breakout clean", s["boxState"] not in ("FAKE", "CHOP") and not str(s["boxState"]).startswith("LATE_")],
                ["Price action OK", not s["paVeto"]],
                ["VWAP side", (s["price"] > s["vwap"]) if up else (s["price"] < s["vwap"])],
                ["EMA9 side", (s["price"] > s["ema9"]) if up else (s["price"] < s["ema9"])],
            ]
            eq_rows.append(row(s["sym"], up, cp, pp, checks, s["side"] in ("BUY", "SELL"), s["sym"] in open_eq, s["action"]))

        so_rows = []
        for so in so_out:
            if so["sym"] not in stk or not so.get("isFno") or so.get("banned") or not so.get("checks"):
                continue
            r = row(so["sym"], so["callProb"] >= so["putProb"], so["callProb"], so["putProb"], so["checks"],
                    so["side"] in ("CALL", "PUT") and so["premiumOk"] and not so["locked"], so["sym"] in open_so, so["action"])
            r.update({"contract": so["strikeName"], "optLtp": so["optLtp"], "cost": so["estCost"]})
            so_rows.append(r)

        return {"equity": split(eq_rows), "stockOpt": split(so_rows)}

    def build_snapshot(self) -> Dict[str, Any]:
        settings = load_settings()
        tok_ok, _ = self.has_token()
        cur_dt = now_ist()
        mkt_open = is_market_open_ist(cur_dt)
        mins = cur_dt.hour * 60 + cur_dt.minute
        macro = macro_cache.get()
        macro_an = macro_analysis(macro, settings)
        vx = macro.get("vix") or {}
        vix = float(vx.get("price", 0.0)) if vx.get("ok") else 0.0
        fii_data = fii_cache.get(settings)
        fii_net = float(fii_data["fiiCashCr"]) + float(fii_data["fiiIndexFutCr"])

        with self.lock:
            bars_copy = {k: [dict(b) for b in v] for k, v in self.bars_5m.items()}
            ticks_copy = {k: dict(v) for k, v in self.live_ticks.items()}
            pc_copy = dict(self.prev_close)
            hist_days_copy = dict(self.hist_days)
            opt_bars_copy = {k: [dict(b) for b in v] for k, v in self.opt_bars_1m.items()}
            opt_open_copy = dict(self.opt_session_open)

        # Smart freshest tick across NIFTY & equities (doesn't wrongly lock equities if NIFTY token missed)
        freshest_ts = max((float(v.get("ts", 0.0)) for v in ticks_copy.values()), default=0.0)
        today_str = cur_dt.strftime("%Y-%m-%d")
        any_today_data = self.has_today_data(today_str)

        locked, lock_msg = False, ""
        if not self.connected or not tok_ok:
            locked, lock_msg = True, "STANDBY — ACTIVATE m.STOCK"
        elif settings.get("maintenanceMode"):
            locked, lock_msg = True, "MAINTENANCE"
        elif settings.get("marketOverride") == "WAIT_LOCK":
            locked, lock_msg = True, "ADMIN LOCKED"
        elif not mkt_open and not ALLOW_CLOSED_SIGNALS:
            locked, lock_msg = True, "MARKET CLOSED"
        elif mkt_open and mins < 9 * 60 + 15 + int(settings.get("noTradeOpenMin", 15)):
            locked, lock_msg = True, "OPENING WAIT"
        elif mkt_open and mins >= 15 * 60 + 30 - int(settings.get("noTradeCloseMin", 20)):
            locked, lock_msg = True, "CLOSING WAIT"
        elif mkt_open and freshest_ts > 0 and (time.time() - freshest_ts) > float(settings.get("staleTickSec", 25)):
            locked, lock_msg = True, "STALE FEED"
        elif mkt_open and mins >= 9 * 60 + 25 and not any_today_data:
            locked, lock_msg = True, "NO TODAY DATA (HOLIDAY/FEED)"

        part_oi = participant_cache.get(settings)
        allow_opt = {x.strip().upper() for x in str(settings.get("optionTradeIndices", "NIFTY,BANKNIFTY")).split(",") if x.strip()}
        use_oi_overlay = bool(settings.get("useOiOverlay", True))
        buf_pct = float(settings.get("oiWallBufferPct", 0.30))

        opt_wait_min = get_option_open_wait_min(settings)
        eq_wait_min = int(settings.get("noTradeOpenMin", 15))
        early_opt_win = bool(
            mkt_open and locked and lock_msg == "OPENING WAIT"
            and opt_wait_min < eq_wait_min
            and mins >= (9 * 60 + 15 + opt_wait_min)
            and any_today_data
        )
        opt_locked = False if early_opt_win else locked
        opt_lock_msg = "" if early_opt_win else lock_msg

        idx_keys = [k for k in INDEX_SPECS if (k != "SENSEX" or settings.get("enableSensex", True))]
        oi_by_idx = {
            ik: self.calc_oi_and_fut_state(ik, ticks_copy, today_str)
            for ik in idx_keys if (not allow_opt or ik in allow_opt)
        }
        index_signals = [
            self._eval_one_index(
                ik, bars_copy, ticks_copy, pc_copy, macro_an, fii_net, settings, mkt_open,
                opt_locked, opt_lock_msg, vix,
                oi_st=oi_by_idx.get(ik),
                mtf_allowed=(not allow_opt or ik in allow_opt),
                opt_bars_copy=opt_bars_copy,
                opt_open_copy=opt_open_copy,
                early_opt_window=early_opt_win
            )
            for ik in idx_keys
        ]
        for ix in index_signals:
            ik = ix["indexKey"]
            if allow_opt and ik not in allow_opt:
                ix["side"] = "WAIT"
                ix["action"] = "VIEW ONLY (DISABLED FOR DEMO)"
                ix["oiCtx"] = {}
                continue
            oi_st = oi_by_idx.get(ik) or self.calc_oi_and_fut_state(ik, ticks_copy, today_str)
            ix["oiCtx"] = oi_st
            if oi_st.get("pcr", 0.0) > 0:
                ix["pcr"] = oi_st["pcr"]
            if use_oi_overlay and ix["side"] in ("CALL", "PUT"):
                is_c = ix["side"] == "CALL"
                fs, spot = oi_st["futState"], float(ix.get("spot", 0.0))
                cw, pw = float(oi_st.get("callWall", 0.0)), float(oi_st.get("putWall", 0.0))
                ce_d, pe_d = float(oi_st.get("ceOiChg", 0.0)), float(oi_st.get("peOiChg", 0.0))
                if is_c and fs == "SHORT_BUILDUP":
                    ix["side"], ix["action"] = "WAIT", "OI VETO: FUT SHORT BUILDUP"
                elif (not is_c) and fs == "LONG_BUILDUP":
                    ix["side"], ix["action"] = "WAIT", "OI VETO: FUT LONG BUILDUP"
                elif is_c and spot > 0 and cw > spot and ((cw - spot) / spot) * 100.0 < buf_pct:
                    ix["side"], ix["action"] = "WAIT", f"OI VETO: CALL WALL {int(cw)} CLOSE"
                elif (not is_c) and spot > 0 and 0 < pw < spot and ((spot - pw) / spot) * 100.0 < buf_pct:
                    ix["side"], ix["action"] = "WAIT", f"OI VETO: PUT WALL {int(pw)} CLOSE"
                elif is_c and ce_d > 0 and ce_d > max(1.0, pe_d) * 1.4 and ce_d >= float(settings.get("oiMinChgPct", 1.5)) / 100.0 * max(1.0, float(oi_st.get("ceOiTot", 0.0))):
                    ix["side"], ix["action"] = "WAIT", "OI VETO: HEAVY CE WRITING"
                elif (not is_c) and pe_d > 0 and pe_d > max(1.0, ce_d) * 1.4 and pe_d >= float(settings.get("oiMinChgPct", 1.5)) / 100.0 * max(1.0, float(oi_st.get("peOiTot", 0.0))):
                    ix["side"], ix["action"] = "WAIT", "OI VETO: HEAVY PE WRITING"
                elif fs != "NO_DATA" and part_oi.get("bias") == "BEAR_LEAN" and is_c and fs not in ("LONG_BUILDUP", "SHORT_COVERING"):
                    ix["side"], ix["action"] = "WAIT", "FII BEAR LEAN — NEED FUT LONG"
                elif fs != "NO_DATA" and part_oi.get("bias") == "BULL_LEAN" and (not is_c) and fs not in ("SHORT_BUILDUP", "LONG_UNWINDING"):
                    ix["side"], ix["action"] = "WAIT", "FII BULL LEAN — NEED FUT SHORT"
                elif bool(settings.get("lowVixNeedsFut", True)) and fs != "NO_DATA" and 0 < vix < 14.0:
                    if is_c and fs != "LONG_BUILDUP":
                        ix["side"], ix["action"] = "WAIT", "OI VETO: LOW-VIX NEEDS FUT LONG"
                    elif (not is_c) and fs != "SHORT_BUILDUP":
                        ix["side"], ix["action"] = "WAIT", "OI VETO: LOW-VIX NEEDS FUT SHORT"

        for _ix in index_signals:
            _a = str(_ix.get("action", ""))
            if _a.startswith(("OI VETO", "MTF VETO", "MTF WAIT", "FII ", "PA VETO", "WAIT —")): self._record_veto(_ix["indexKey"], _a, today_str)
        index_signals.sort(key=lambda x: (1 if (x["side"] in ("CALL", "PUT") and x["premiumOk"] and not x["locked"]) else 0, x["activeProb"]), reverse=True)
        tradeable_idx = [x for x in index_signals if (not allow_opt or x["indexKey"] in allow_opt)]
        best_opt = tradeable_idx[0] if tradeable_idx else index_signals[0]
        nifty_sig = next((x for x in index_signals if x["indexKey"] == "NIFTY"), best_opt)
        nifty_bull = nifty_sig["callProb"] >= nifty_sig["putProb"]

        wanted = [x.strip().upper().replace(".NS", "") for x in settings["intradayTickers"].split(",") if x.strip()][:15]
        stocks_out, live_prices, ema9_map = [], {}, {}
        for ix in index_signals:
            if ix.get("optLtp", 0) > 0 and ix.get("optKey"):
                live_prices[ix["optKey"]] = ix["optLtp"]

        cap = float(settings.get("tradeCapital", 25000.0))
        lev = int(settings.get("leverage", 5))
        mb = float(settings.get("marginBufferPct", 0.88))
        r_pct = float(settings.get("riskPerTradePct", 1.5))

        for sym in wanted:
            sb = bars_copy.get(sym, [])
            if len(sb) < 15:
                continue
            if sym in ticks_copy and ticks_copy[sym].get("ltp", 0) > 0:
                tl = ticks_copy[sym]["ltp"]
                sb[-1]["c"] = tl
                sb[-1]["h"] = max(sb[-1]["h"], tl)
                sb[-1]["l"] = min(sb[-1]["l"], tl)
            lp = round2(sb[-1]["c"])
            pc = pc_copy.get(sym, lp)
            pct = round2(((lp - pc) / pc) * 100.0) if pc else 0.0
            sc = score_equity(sb, lp, nifty_bull, settings)
            e9, vw, box, pa, sl_d = sc["e9"], sc["vw"], sc["box"], sc["pa"], sc["sl_d"]
            cp, pp, is_buy, prob = sc["cp"], sc["pp"], sc["is_buy"], sc["prob"]

            macro_conflict = bool(settings.get("macroConflictBlock", True)) and macro_an.get("strong") and (
                (is_buy and macro_an.get("bias") == "BEARISH") or ((not is_buy) and macro_an.get("bias") == "BULLISH")
            )
            side, act = "WAIT", f"WAIT ({prob}%)"
            if locked:
                act = lock_msg
            elif box["state"] == "FAKE":
                act = "WAIT — FAKE BREAK"
            elif box["state"] == "CHOP":
                act = "WAIT — CHOPPY BOX"
            elif str(box["state"]).startswith("LATE_"):
                act = "WAIT — EXTENDED (NO CHASE)"
            elif sc["paVeto"]:
                act = sc["paVetoMsg"]
            elif sc["rsi_block"]:
                act = "WAIT — RSI EXTREME"
            elif macro_conflict:
                act = "WAIT — GLOBAL MACRO CONFLICT"
            elif (is_buy and not settings.get("allowBuy", True)) or ((not is_buy) and not settings.get("allowSell", True)):
                act = "WAIT — SIDE DISABLED"
            elif prob >= int(settings.get("stockMinPct", 65)) and abs(cp - pp) >= 14:
                side = "BUY" if is_buy else "SELL"
                act = ("STRONG " if prob >= int(settings.get("autoMinPct", 72)) else "") + side

            sl = tick_round(lp - sl_d if is_buy else lp + sl_d)
            t1 = tick_round(lp + sl_d * float(settings.get("rrTarget1", 1.5)) if is_buy else lp - sl_d * float(settings.get("rrTarget1", 1.5)))
            t2 = tick_round(lp + sl_d * float(settings.get("rrTarget2", 2.5)) if is_buy else lp - sl_d * float(settings.get("rrTarget2", 2.5)))
            sz = calc_equity_qty(cap, lev, lp, sl_d, r_pct, mb)
            ref_bar = sb[-2] if (len(sb) >= 3 and sb[-1].get("live")) else sb[-1]
            spark = [round2(b["c"]) for b in sb[-14:]]
            stocks_out.append({
                "sym": sym, "name": STOCK_NAMES.get(sym, sym), "price": lp, "prevClose": round2(pc), "pct": pct,
                "side": side, "action": act, "prob": prob, "callProb": cp, "putProb": pp, "locked": locked,
                "stopLoss": sl, "slPct": round2((sl_d / lp) * 100.0), "riskPerShare": sl_d, "target1": t1, "target2": t2,
                "vwap": vw["vwap"], "ema9": round2(e9), "volRatio": vw["volRatio"], "er": sc.get("er", 1.0),
                "boxState": box["state"], "boxText": box["text"], "paTag": pa["paTag"],
                "paVeto": bool(sc["paVeto"]), "paVetoMsg": sc.get("paVetoMsg", ""),
                "struct": pa.get("struct", "NEUTRAL"), "bos": pa.get("bos", ""), "choch": pa.get("choch", ""),
                "refClose": round2(ref_bar["c"]), "calcQty": sz["qty"], "buyingPower": sz["buyingPower"],
                "trendDots": calc_trend_dots(sb, 6), "spark": spark,
                "trigHi": round2(max(b["h"] for b in sb[-7:-1])), "trigLo": round2(min(b["l"] for b in sb[-7:-1]))
            })
            live_prices[sym] = lp
            ema9_map[sym] = round2(e9)

        stocks_out.sort(key=lambda x: (1 if x["side"] in ("BUY", "SELL") else 0, x["prob"]), reverse=True)

        # v3.6 Dynamic Stock ATM Option Evaluation (Read-Only on stocks_out; score_equity untouched!)
        banned_set = fno_ban_cache.get()
        stock_options_out = self._eval_stock_options(
            stocks_out, ticks_copy, pc_copy, opt_bars_copy, opt_open_copy,
            nifty_sig, part_oi, settings, today_str, opt_locked, opt_lock_msg, vix, banned_set
        )
        for so in stock_options_out:
            if so.get("optLtp", 0) > 0 and so.get("optKey"):
                live_prices[so["optKey"]] = so["optLtp"]
            _sa = str(so.get("action", ""))
            if _sa.startswith("STKOPT VETO"):
                self._record_veto("SO_" + so["sym"], _sa, today_str)

        self._sync_open_option_tokens(live_prices)
        self.trade_engine.manage_open(live_prices, ema9_map, settings, mkt_open)
        self.trade_engine.auto_run(stocks_out, best_opt, settings, mkt_open, stock_opts=stock_options_out)

        # Operator Shakeout Guard for OPEN positions (HOLD vs SHAKEOUT_HOLD vs REAL_REVERSAL_EXIT)
        stk_map = {s["sym"]: s for s in stocks_out}
        idx_map = {ix["indexKey"]: ix for ix in index_signals}
        guard_map: Dict[str, Dict[str, Any]] = {}
        with self.trade_engine.lock:
            open_list = [dict(t) for t in self.trade_engine.trades if t["status"] == "OPEN"]
        for t in open_list:
            g = {"state": "HOLD_CLEAN", "label": "HOLD · TREND INTACT", "reason": "Structure & SL safe"}
            if t["segment"] == "EQUITY" and t["sym"] in stk_map:
                sm = stk_map[t["sym"]]
                is_buy = t["side"] == "BUY"
                opp_side = "SELL" if is_buy else "BUY"
                opp_struct = "BEAR" if is_buy else "BULL"
                vw_broken = (sm["refClose"] < sm["vwap"]) if is_buy else (sm["refClose"] > sm["vwap"])
                high_vol = float(sm.get("volRatio", 1.0)) >= 1.5
                opp_choch = (sm.get("choch") == opp_struct or sm.get("bos") == opp_struct)
                opp_flip = (sm["side"] == opp_side and sm["prob"] >= 62)
                if opp_flip or (vw_broken and (high_vol or opp_choch)) or (sm["boxState"] == "FAKE"):
                    why = "Signal Flip" if opp_flip else ("5m Close vs VWAP + Vol/CHoCH" if vw_broken else "Fake Breakout")
                    g = {"state": "REAL_REVERSAL_EXIT", "label": "REAL REVERSAL — EXIT", "reason": why}
                else:
                    lp = live_prices.get(t["priceKey"], t["entryPrice"])
                    dip = (lp < t["entryPrice"]) if is_buy else (lp > t["entryPrice"])
                    score_drop = sm["prob"] < max(55, int(t.get("prob", 70)) - 10)
                    if dip or score_drop:
                        g = {"state": "SHAKEOUT_HOLD", "label": "SHAKEOUT — HOLD SL",
                             "reason": f"5m Close/VWAP safe (SL Rs {t['currSl']})"}
            elif t["segment"] == "OPTION":
                ix = idx_map.get(t.get("indexKey", "NIFTY"))
                if ix:
                    is_call = t.get("optType") == "CALL"
                    opp = "PUT" if is_call else "CALL"
                    if (ix["side"] == opp and ix["activeProb"] >= 65) or (not ix.get("premiumOk", True) and not t.get("beMoved")):
                        g = {"state": "REAL_REVERSAL_EXIT", "label": "OPT REVERSAL / THETA — EXIT",
                             "reason": "Opposite index signal or Opt < 1m EMA9"}
                    elif live_prices.get(t["priceKey"], t["entryPrice"]) < t["entryPrice"]:
                        g = {"state": "SHAKEOUT_HOLD", "label": "PULLBACK — HOLD SL",
                             "reason": f"Index structure intact (SL Rs {t['currSl']})"}
            elif t["segment"] == "STOCK_OPTION":
                us = str(t.get("underSym") or "").upper()
                sm = stk_map.get(us)
                so_row = next((x for x in stock_options_out if x["sym"] == us), None)
                is_call = t.get("optType") == "CALL"
                opp_eq = "SELL" if is_call else "BUY"
                if (sm and sm["side"] == opp_eq and sm["prob"] >= 65) or (so_row and not so_row.get("premiumOk", True) and not t.get("beMoved")):
                    g = {"state": "REAL_REVERSAL_EXIT", "label": "STKOPT REVERSAL / THETA — EXIT",
                         "reason": "Underlying stock flip or ATM Opt < 1m EMA9"}
                elif live_prices.get(t["priceKey"], t["entryPrice"]) < t["entryPrice"]:
                    g = {"state": "SHAKEOUT_HOLD", "label": "PULLBACK — HOLD SL",
                         "reason": f"Stock structure intact (SL Rs {t['currSl']})"}
            guard_map[t["id"]] = g

        prime_ok, prime_lbl = is_option_prime_window(cur_dt, open_wait_min=opt_wait_min)

        # Build clean real-time Planner Signal Timeline (ENTRY / HOLD / SHAKEOUT / EXIT events for today)
        demo_today = self.trade_engine.eod_summary("DEMO", live_prices=live_prices, guard_map=guard_map)
        planner_feed: List[Dict[str, Any]] = []
        for t in demo_today["combined"]["openTrades"]:
            g = t.get("guard") or {"state": "HOLD_CLEAN", "label": "HOLD · TREND INTACT", "reason": ""}
            st_kind = "EXIT_ALERT" if g["state"] == "REAL_REVERSAL_EXIT" else (
                "SHAKEOUT_HOLD" if g["state"] == "SHAKEOUT_HOLD" else (
                    "TRAIL_ACTIVE" if t.get("t1Booked") else ("BE_SAFE" if t.get("beMoved") else "ENTRY_ACTIVE")
                )
            )
            planner_feed.append({
                "id": t["id"], "kind": st_kind, "status": "OPEN", "segment": t["segment"],
                "sym": t["sym"], "side": t["side"], "time": t.get("entryTime", ""),
                "entry": t["entryPrice"], "ltp": t.get("ltp", t["entryPrice"]),
                "sl": t["currSl"], "t1": t["t1"], "t2": t["t2"],
                "pnl": t.get("livePnl", 0.0), "qtyLabel": t.get("leverageLabel", ""),
                "badge": g["label"], "note": g.get("reason", "")
            })
        for t in demo_today["combined"]["closedTrades"]:
            planner_feed.append({
                "id": t["id"], "kind": "CLOSED_EXIT", "status": "CLOSED", "segment": t["segment"],
                "sym": t["sym"], "side": t["side"], "time": t.get("exitTime", ""),
                "entry": t["entryPrice"], "ltp": t.get("exitPrice", 0.0),
                "sl": t["currSl"], "t1": t["t1"], "t2": t["t2"],
                "pnl": t.get("netPnl", 0.0), "qtyLabel": t.get("leverageLabel", ""),
                "badge": f"EXIT: {t.get('exitReason', 'CLOSED')}",
                "note": f"In {t.get('entryTime','')[:5]} @ ₹{t['entryPrice']} → Out {t.get('exitTime','')[:5]} @ ₹{t['exitPrice']} (Chg ₹{t.get('charges',0)})"
            })

        demo_pf = self.trade_engine.demo_portfolio(settings, live_prices, guard_map)
        _got = {x["sym"] for x in stocks_out}
        stocks_pending = [x for x in wanted if x not in _got]      # admin stocks whose token/data is not ready yet

        watch = self.build_watchlist(stocks_out, stock_options_out, float(nifty_sig.get("pct", 0.0) or 0.0), settings)

        return {
            "watch": watch,
            "ok": True, "version": "3.7", "plannerViewOnly": PLANNER_VIEW_ONLY,
            "demoPortfolio": demo_pf, "stocksPending": stocks_pending, "tickers": wanted,
            "vetoStats": dict(sorted(self.veto_counts.get(today_str, {}).items(), key=lambda kv: -kv[1])[:12]),
            "plannerFeed": planner_feed,
            "brokerConnected": bool(self.connected and tok_ok),
            "serverTime": ist_str(), "marketOpen": mkt_open, "primeWindow": {"ok": prime_ok, "label": prime_lbl},
            "lastError": self.last_error, "diag": self.get_diag(), "settings": public_settings(settings),
            "autoState": {
                "demoAutoEquity": bool(settings.get("demoAutoEquity", True)),
                "demoAutoOption": bool(settings.get("demoAutoOption", True)),
                "demoAutoStockOption": bool(settings.get("demoAutoStockOption", True)),
                "liveAutoEquity": self.trade_engine.live_auto_equity,
                "liveAutoOption": self.trade_engine.live_auto_option,
                "killSwitched": self.trade_engine.kill_switched
            },
            "simulation": SIM_FEED, "liveProof": self.trade_engine.demo_proof(settings),
            "optionSignal": best_opt, "allIndices": index_signals, "stocks": stocks_out, "stockOptions": stock_options_out,
            "fiiDii": fii_data, "preMarketBias": part_oi, "macroAnalysis": macro_an, "vix": vix, "alerts": list(self.trade_engine.alerts),
            "feedAgeSec": round(time.time() - freshest_ts, 1) if freshest_ts > 0 else None,
            "demoEod": demo_today,
            "liveEod": self.trade_engine.eod_summary("LIVE", live_prices=live_prices, guard_map=guard_map),
            "demoAll": self.trade_engine.eod_summary("DEMO", live_prices=live_prices, all_dates=True, guard_map=guard_map),
            "liveAll": self.trade_engine.eod_summary("LIVE", live_prices=live_prices, all_dates=True, guard_map=guard_map)
        }


engine = MStockMultiIndexEngine()
app = FastAPI(title="NiftyPulse Planner Pro v3.7 — NIFTY + 15 Stocks + Dynamic Stock ATM Options")
app.add_middleware(
    CORSMiddleware, allow_origins=ALLOWED_ORIGINS, allow_credentials=False,
    allow_methods=["GET", "POST", "OPTIONS", "HEAD"], allow_headers=["Content-Type", "X-App-Code", "X-Admin-Pin"]
)


@app.on_event("startup")
async def on_startup():
    macro_cache.get()
    participant_cache.get(load_settings())
    fno_ban_cache.get()
    if not (len(os.getenv("ADMIN_PIN", "")) >= 6 and os.getenv("ACTIVATION_CODES", "").strip()):
        logger.error("SECURITY: Set ADMIN_PIN (>=6) and ACTIVATION_CODES (>=8) in Render Environment!")
    if PLANNER_VIEW_ONLY:
        logger.info("PLANNER VIEW-ONLY MODE ACTIVE: Live broker orders permanently disabled.")
    if LIVE_TRADING_ENABLED:
        logger.warning("LIVE TRADING ENABLED on this server.")
    threading.Thread(target=engine.bootstrap, daemon=True).start()
    engine.start_watchdog()
    engine.start_engine_loop()


# ---------------- Security Auth (Constant-Time + Brute-Force Lockout) ----------------
_FAILS: Dict[str, List[float]] = {}
_FAIL_LOCK = threading.Lock()
MAX_FAILS, LOCK_SECS = 5, 900


def _client_ip(request: Optional[Request]) -> str:
    try:
        xf = request.headers.get("x-forwarded-for", "")
        if xf:
            return xf.split(",")[-1].strip() or "?"
        return request.client.host if request.client else "?"
    except Exception:
        return "?"


def _is_locked(ip: str) -> bool:
    now = time.time()
    with _FAIL_LOCK:
        arr = [t for t in _FAILS.get(ip, []) if now - t < LOCK_SECS]
        _FAILS[ip] = arr
        return len(arr) >= MAX_FAILS


def _note_fail(ip: str):
    with _FAIL_LOCK:
        _FAILS.setdefault(ip, []).append(time.time())


def _eq(a: str, b: str) -> bool:
    return hmac.compare_digest(a.encode("utf-8"), b.encode("utf-8"))


def _pin_ok(pin: str, key: str, request: Optional[Request] = None) -> bool:
    ip = _client_ip(request) if request is not None else ""
    if request is not None and _is_locked(ip):
        return False
    stored = str(load_settings().get(key, "")).strip()
    ok = len(stored) >= 6 and _eq(str(pin or "").strip(), stored)
    if not ok and request is not None:
        _note_fail(ip)
    return ok


def _code_ok(code: str, request: Optional[Request] = None) -> bool:
    ip = _client_ip(request) if request is not None else ""
    if request is not None and _is_locked(ip):
        return False
    valid = [c.strip().upper() for c in str(load_settings().get("activationCodes", "")).split(",") if len(c.strip()) >= 8]
    given = str(code or "").strip().upper()
    ok = any(_eq(given, v) for v in valid)
    if not ok and request is not None:
        _note_fail(ip)
    return ok


def deny(msg: str = "Unauthorized") -> JSONResponse:
    return JSONResponse(status_code=403, content={"ok": False, "error": msg})


def _fresh_snapshot() -> Optional[Dict[str, Any]]:
    snap = engine.get_snapshot()
    if not snap or snap.get("snapAgeSec", 999) > 12:
        return None
    return snap


def _live_prices() -> Dict[str, float]:
    with engine.lock:
        return {k: v.get("ltp", 0.0) for k, v in engine.live_ticks.items()}


def _admin_pin(request: Request, pin: str = "") -> str:
    return request.headers.get("X-Admin-Pin", "") or pin


@app.api_route("/", methods=["GET", "HEAD"])
@app.api_route("/health", methods=["GET", "HEAD"])
def health():
    return {"ok": True, "version": "3.7", "status": "UP"}


@app.get("/api/verify_code")
def verify_code(request: Request, code: str = ""):
    ok = _code_ok(request.headers.get("X-App-Code", "") or code, request)
    return {"ok": ok, "message": "NiftyPulse Planner Pro v3.7 Activated!" if ok else "Invalid Activation Code (Check Render ENV)"}


@app.get("/api/demo_portfolio")
def api_demo_portfolio(request: Request, code: str = ""):
    if not _code_ok(request.headers.get("X-App-Code", "") or code, request):
        return deny("Private App — Activation Code required")
    snap = engine.get_snapshot()
    if not snap: return {"ok": False, "error": "Engine warming up..."}
    return {"ok": True, "serverTime": snap.get("serverTime"), "marketOpen": snap.get("marketOpen"), "simulation": snap.get("simulation"),
            "snapAgeSec": snap.get("snapAgeSec"), "stocksPending": snap.get("stocksPending", []), "tickers": snap.get("tickers", []),
            "demoPortfolio": snap.get("demoPortfolio")}


@app.get("/api/live")
def api_live(request: Request, code: str = ""):
    if not _code_ok(request.headers.get("X-App-Code", "") or code, request):
        return deny("Private App — Activation Code required")
    snap = engine.get_snapshot()
    if not snap:
        return {"ok": False, "error": "Engine warming up..."}
    return snap


@app.post("/api/trade/config")
async def api_trade_config(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("tradePin", ""), "tradePin", request):
        return deny("Invalid Trade PIN")
    if (b.get("liveAutoEquity") or b.get("liveAutoOption")) and not LIVE_TRADING_ENABLED:
        return JSONResponse(status_code=400, content={"ok": False, "error": "Server-e LIVE_TRADING_ENABLED=true nei - LIVE auto on kora jabe na."})
    if (b.get("liveAutoEquity") or b.get("liveAutoOption")):
        _pf = engine.trade_engine.demo_proof(load_settings())
        if load_settings().get("liveProofGate", True) and not _pf["ok"]:
            return JSONResponse(status_code=400, content={"ok": False, "error": f"LIVE AUTO locked: DEMO track record lagbe - trades {_pf['trades']}/{_pf['tradesNeed']}, din {_pf['days']}/{_pf['daysNeed']}, net Rs {_pf['net']}, PF {_pf['pf']}/{_pf['pfNeed']}. (Manual 1-click LIVE cholbe.)"})
    allowed = (
        "tradeCapital", "leverage", "marginBufferPct", "optionCapital", "optionMaxLots",
        "demoAutoEquity", "demoAutoOption", "dailyMaxLossRs", "primeTimeOnly", "skipZeroDte",
        "enableSensex", "usePriceActionMath", "enablePartialT1", "brokeragePerOrder",
        "useOiOverlay", "enableEquityProfitLock", "onePerSector", "optionDailyMaxLossRs", "optSlCooldownMin", "enableOptionMtfTrigger", "optionMtfPullbackBoost", "optionOpenWaitMin", "enableStockOptions", "demoAutoStockOption", "maxOpenStockOption", "maxStockOptionTradesPerDay", "stockOptDailyMaxLossRs"
    )
    upd = {k: b[k] for k in allowed if k in b}
    if upd:
        save_settings(upd)
    te = engine.trade_engine
    if "liveAutoEquity" in b:
        te.live_auto_equity = bool(b["liveAutoEquity"])
    if "liveAutoOption" in b:
        te.live_auto_option = bool(b["liveAutoOption"])
    if (te.live_auto_equity or te.live_auto_option) and te.kill_switched:
        te._set_kill(False)
    cur_s = load_settings()
    return {
        "ok": True, "message": "v3.2 Pro Config Updated!",
        "demoAutoEquity": bool(cur_s.get("demoAutoEquity", True)),
        "demoAutoOption": bool(cur_s.get("demoAutoOption", True)),
        "liveAutoEquity": te.live_auto_equity,
        "liveAutoOption": te.live_auto_option,
        "tradeCapital": cur_s.get("tradeCapital"),
        "leverage": cur_s.get("leverage"),
        "optionCapital": cur_s.get("optionCapital"),
        "optionMaxLots": cur_s.get("optionMaxLots"),
        "liveProof": te.demo_proof(cur_s)
    }


@app.post("/api/trade/execute_equity")
async def api_exec_eq(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("tradePin", ""), "tradePin", request):
        return deny("Invalid Trade PIN")
    snap = _fresh_snapshot()
    if not snap:
        return JSONResponse(status_code=503, content={"ok": False, "error": "Market data stale/warming up - order blocked."})
    st = next((x for x in snap["stocks"] if x["sym"] == str(b.get("sym", "")).upper()), None)
    if not st:
        return JSONResponse(status_code=404, content={"ok": False, "error": "Stock not found"})
    st = dict(st)
    if b.get("side") in ("BUY", "SELL"):
        st["side"] = b["side"]
    mode = "LIVE" if str(b.get("mode", "DEMO")).upper() == "LIVE" else "DEMO"
    res = await asyncio.to_thread(engine.trade_engine.open_equity_trade, st, mode, load_settings(), "1CLICK", b.get("capital"), b.get("leverage"))
    return res if res.get("ok") else JSONResponse(status_code=400, content=res)


@app.post("/api/trade/execute_option")
async def api_exec_opt(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("tradePin", ""), "tradePin", request):
        return deny("Invalid Trade PIN")
    snap = _fresh_snapshot()
    if not snap:
        return JSONResponse(status_code=503, content={"ok": False, "error": "Market data stale/warming up - order blocked."})
    ik = str(b.get("indexKey", "")).upper()
    opt = dict(next((x for x in snap["allIndices"] if x["indexKey"] == ik), snap["optionSignal"]))
    want = b.get("side")
    if want in ("CALL", "PUT"):
        sig_side = "CALL" if opt.get("callProb", 0) >= opt.get("putProb", 0) else "PUT"
        if want != sig_side:
            return JSONResponse(status_code=400, content={"ok": False, "error": f"Ekhon {opt.get('label')} contract {sig_side} side-er (ITM)."})
        opt["side"] = want
    mode = "LIVE" if str(b.get("mode", "DEMO")).upper() == "LIVE" else "DEMO"
    res = await asyncio.to_thread(engine.trade_engine.open_option_trade, opt, mode, load_settings(), "1CLICK", b.get("capital"), b.get("lots"))
    return res if res.get("ok") else JSONResponse(status_code=400, content=res)


@app.post("/api/trade/exit")
async def api_exit(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("tradePin", ""), "tradePin", request):
        return deny("Invalid Trade PIN")
    return await asyncio.to_thread(engine.trade_engine.manual_exit, str(b.get("tradeId", "")), _live_prices())


@app.post("/api/trade/emergency_exit")
async def api_kill(request: Request):
    b = await request.json()
    if not (_pin_ok(b.get("tradePin", ""), "tradePin", request) or _pin_ok(b.get("pin", ""), "adminPin", request)):
        return deny()
    return await asyncio.to_thread(engine.trade_engine.emergency_exit_all, str(b.get("mode", "ALL")).upper(), _live_prices())


@app.get("/api/eod_csv")
def api_eod_csv(request: Request, mode: str = "DEMO", scope: str = "TODAY", code: str = ""):
    if not _code_ok(request.headers.get("X-App-Code", "") or code, request):
        return deny("Private App — Activation Code required")
    mode = "LIVE" if mode.upper() == "LIVE" else "DEMO"
    all_d = scope.strip().upper() == "ALL"
    rep_ = engine.trade_engine.eod_summary(mode, all_dates=all_d)["combined"]
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["Date", "Mode", "Segment", "Symbol", "Side", "Qty/Lots", "EntryTime", "EntryPrice",
                "ExitTime", "ExitPrice", "Reason", "GrossPnL", "Charges", "NetPnL"])
    for t in rep_["closedTrades"]:
        w.writerow([t["date"], t["mode"], t["segment"], t["sym"], t["side"], t["leverageLabel"],
                    t["entryTime"], t["entryPrice"], t["exitTime"], t["exitPrice"], t["exitReason"],
                    t["grossPnl"], t["charges"], t["netPnl"]])
    sc_lbl = "ALL" if all_d else "TODAY"
    return PlainTextResponse(buf.getvalue(), media_type="text/csv",
                             headers={"Content-Disposition": f"attachment; filename=NiftyPulse_Planner_v37_{mode}_{sc_lbl}.csv"})


@app.get("/api/admin_get")
def admin_get(request: Request, pin: str = ""):
    if not _pin_ok(_admin_pin(request, pin), "adminPin", request):
        return deny("Invalid Admin PIN")
    s = load_settings()
    tok_ok, tok = engine.has_token()
    hide = {"mstockAccessToken", "adminPin", "tradePin", "activationCodes"}
    return {
        "ok": True, "version": "3.7", "serverTime": ist_str(), "brokerConnected": bool(engine.connected and tok_ok),
        "tokenActive": tok_ok, "maskedToken": (tok[:6] + "...") if len(tok) > 10 else ("set" if tok else ""),
        "tokenDate": s.get("mstockTokenDate", ""), "dbBackend": engine.trade_engine.store.backend,
        "dbError": engine.trade_engine.store.db_error, "lastError": engine.last_error,
        "liveEnabled": LIVE_TRADING_ENABLED, "killSwitched": engine.trade_engine.kill_switched,
        "alerts": engine.trade_engine.alerts, "preMarketBias": participant_cache.get(s), "diag": engine.get_diag(),
        "simulation": SIM_FEED, "liveProof": engine.trade_engine.demo_proof(s),
        "demoAll": engine.trade_engine.eod_summary("DEMO", all_dates=True)["combined"],
        "liveAll": engine.trade_engine.eod_summary("LIVE", all_dates=True)["combined"],
        "settings": {k: v for k, v in s.items() if k not in hide}
    }


@app.get("/api/admin_selfcheck")
async def admin_selfcheck(request: Request, pin: str = ""):
    if not _pin_ok(_admin_pin(request, pin), "adminPin", request):
        return deny("Invalid Admin PIN")
    return {"ok": True, **(await asyncio.to_thread(engine.selfcheck))}


@app.post("/api/admin_save")
async def admin_save(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("pin", ""), "adminPin", request):
        return deny()
    inc = dict(b.get("settings") or {})
    for k in ("mstockAccessToken", "adminPin", "tradePin", "activationCodes", "killSwitched"):
        inc.pop(k, None)
    old_t = [x.strip().upper().replace(".NS", "") for x in load_settings().get("intradayTickers", "").split(",") if x.strip()]
    save_settings(inc)
    new_t = [x.strip().upper().replace(".NS", "") for x in load_settings().get("intradayTickers", "").split(",") if x.strip()]
    synced_msg = ""
    if new_t != old_t:
        threading.Thread(target=engine.sync_tickers, daemon=True).start()
        synced_msg = " + 15-Stock Live Sync Started!"
    return {"ok": True, "message": f"v3.7 Settings Saved{synced_msg} (PIN/Codes sudhu Render Environment theke change hoy)"}


@app.post("/api/admin_mstock_login")
async def admin_login(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("pin", ""), "adminPin", request):
        return deny()
    return await asyncio.to_thread(engine.login_step1, b.get("clientCode", ""), b.get("password", ""))


@app.post("/api/admin_mstock_otp")
async def admin_otp(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("pin", ""), "adminPin", request):
        return deny()
    return await asyncio.to_thread(engine.verify_otp_step2, b.get("otp", ""), b.get("refreshToken", ""))


@app.post("/api/admin_mstock_autologin")
async def admin_auto(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("pin", ""), "adminPin", request):
        return deny()
    return await asyncio.to_thread(engine.auto_login, True)


@app.post("/api/admin_mstock_token")
async def admin_tok(request: Request):
    b = await request.json()
    if not _pin_ok(b.get("pin", ""), "adminPin", request):
        return deny()
    return await asyncio.to_thread(engine.activate_token, b.get("accessToken", ""))


if SIM_FEED:   # serve the app UI from the same origin:  http://localhost:8000/ui/
    try:
        from fastapi.staticfiles import StaticFiles
        _ui_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "2_Planner_Frontend_GitHubPages_or_APK")
        app.mount("/ui", StaticFiles(directory=_ui_dir, html=True), name="ui")
    except Exception as _e:
        logger.warning("UI static mount failed: %s", _e)
