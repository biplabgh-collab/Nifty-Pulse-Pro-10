(function () {
  const CFG = window.NP_CONFIG || {
    APP_TITLE: "NiftyPulse Planner v3.7",
    LOCKED_BACKEND_URL: "https://nifty-pulse-pro-10.onrender.com",
    POLL_MS: 3000
  };
  const API_BASE = CFG.LOCKED_BACKEND_URL.replace(/\/+$/, "");
  const LS_CODE = "np_v36_app_code";
  const LS_ALARM = "np_v36_alarm";

  let appCode = (localStorage.getItem(LS_CODE) || "").trim();
  let alarmOn = localStorage.getItem(LS_ALARM) !== "0";
  let lastSignalKeys = new Set();
  let pollTimer = null;

  const $ = (id) => document.getElementById(id);
  const esc = (s) => String(s == null ? "" : s)
    .replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;");
  const rs = (n) => {
    const v = Number(n || 0);
    const sign = v < 0 ? "-" : "";
    return sign + "₹" + Math.abs(v).toLocaleString("en-IN", { maximumFractionDigits: 2 });
  };
  const pnlCls = (n) => (Number(n || 0) > 0 ? "green" : Number(n || 0) < 0 ? "red" : "muted");

  function beep(freq = 880, dur = 0.16) {
    if (!alarmOn) return;
    try {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (!AC) return;
      const ctx = new AC();
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = "sine";
      osc.frequency.value = freq;
      gain.gain.value = 0.08;
      osc.connect(gain);
      gain.connect(ctx.destination);
      osc.start();
      setTimeout(() => { osc.stop(); ctx.close(); }, dur * 1000);
    } catch (e) {}
  }

  function renderDots(dots) {
    if (!Array.isArray(dots) || !dots.length) return "";
    return '<span class="dots">' + dots.map((d) => `<i class="dot ${esc(d)}"></i>`).join("") + "</span>";
  }

  function renderDemoBook(book, emptyText) {
    if (!book) return `<div class="empty-box">${esc(emptyText)}</div>`;
    const posHtml = (book.positions || []).map((p) => {
      const advCls = (p.advice || "").includes("EXIT") ? "exit" : (p.advice || "").includes("SHAKEOUT") || (p.advice || "").includes("PULLBACK") ? "shake" : "";
      return `
        <div class="pos-row">
          <div class="pos-top">
            <div class="pos-sym">${esc(p.sym)} <span class="muted" style="font-size:11px;">${esc(p.side)} · ${esc(p.qtyLabel || p.qty)}</span></div>
            <div class="pos-pnl ${pnlCls(p.net)}">${p.net >= 0 ? "+" : ""}${rs(p.net)}</div>
          </div>
          <div class="pos-meta">
            <span>In: ₹${esc(p.entry)}</span>
            <span>LTP: ₹${esc(p.ltp)}</span>
            <span class="red">${esc(p.slKind)}: ₹${esc(p.sl)}</span>
            <span class="green">T1: ₹${esc(p.t1)}</span>
            <span class="cyan">T2: ₹${esc(p.t2)}</span>
          </div>
          ${p.advice ? `<div class="advice-pill ${advCls}">${esc(p.advice)}${p.adviceReason ? " · " + esc(p.adviceReason) : ""}</div>` : ""}
        </div>`;
    }).join("");

    const clHtml = (book.closed || []).slice(0, 6).map((c) => `
      <div class="pos-row" style="opacity:0.9;">
        <div class="pos-top">
          <div class="pos-sym">${esc(c.sym)} <span class="muted" style="font-size:10.5px;">${esc(c.reason)}</span></div>
          <div class="pos-pnl ${pnlCls(c.net)}">${c.net >= 0 ? "+" : ""}${rs(c.net)}</div>
        </div>
        <div class="pos-meta">
          <span>${esc(c.qtyLabel || c.qty)}</span>
          <span>In ${esc((c.entryTime || "").slice(0, 5))} @ ₹${esc(c.entry)}</span>
          <span>Out ${esc((c.exitTime || "").slice(0, 5))} @ ₹${esc(c.exit)}</span>
          <span>Chg ₹${esc(c.charges)}</span>
        </div>
      </div>`).join("");

    const hdr = `
      <div class="card" style="padding:9px 11px;">
        <div style="display:flex;justify-content:space-between;font-size:11.5px;margin-bottom:${(posHtml || clHtml) ? 8 : 0}px;">
          <span>Open: <strong>${book.openCount || 0}</strong> · Closed: <strong>${book.closedCount || 0}</strong> (W:${book.wins || 0}/L:${book.losses || 0})</span>
          <span class="${pnlCls(book.dayPnl)}" style="font-weight:800;">Day: ${book.dayPnl >= 0 ? "+" : ""}${rs(book.dayPnl)}</span>
        </div>
        ${posHtml}
        ${clHtml}
        ${(!posHtml && !clHtml) ? `<div class="muted" style="font-size:11.5px;margin-top:4px;">${esc(emptyText)}</div>` : ""}
      </div>`;
    return hdr;
  }

  function splitBar(up, down, upLbl, downLbl) {
    const u = Number(up || 0), d = Number(down || 0), t = u + d || 1;
    return `<div class="split-lbl"><span class="green">${upLbl} ${u}%</span><span class="red">${downLbl} ${d}%</span></div>
      <div class="split-bar"><i class="split-up" style="width:${(u * 100) / t}%"></i><i class="split-down" style="width:${(d * 100) / t}%"></i></div>`;
  }

  function renderWatch(el, w, isOpt) {
    if (!w) { el.innerHTML = '<div class="empty-box">Server v3.7 data-r jonno opekkha...</div>'; return; }
    const card = (r) => {
      const upLbl = isOpt ? "CALL" : "BUY", downLbl = isOpt ? "PUT" : "SELL";
      const state = r.open ? "OPEN" : r.signal ? "SIGNAL" : r.ready >= 65 ? "PROSTUT HOW" : "NOJOR RAKHO";
      return `
        <div class="card ${r.open || r.signal ? (r.up ? "hot-call" : "hot-put") : ""}">
          <div class="card-top">
            <div class="card-title">${esc(r.sym)} <span class="muted" style="font-size:12px;">₹${esc(r.price)}</span></div>
            <div class="act-txt ${r.up ? "call" : "put"}">${r.up ? upLbl : downLbl} · ${state}</div>
          </div>
          ${splitBar(r.upPct, r.downPct, upLbl, downLbl)}
          ${isOpt ? `<div class="meta-line"><strong>${esc(r.contract)}</strong> · LTP ₹${esc(r.optLtp)} · 1 lot ${rs(r.cost)}</div>` : ""}
          <div class="meta-line">Ready ${esc(r.ready)}% · Nifty-r tulonay ${r.rs >= 0 ? "+" : ""}${esc(r.rs)}% · Watch level: stock ₹${esc(r.trigger)}-er ${r.up ? "upore" : "niche"}</div>
          ${r.pending.length ? `<div class="tags-row">${r.pending.map((p) => `<span class="tag amber">Baki: ${esc(p)}</span>`).join("")}</div>` : ""}
          <div class="muted" style="font-size:11px;">${esc(r.note)}</div>
        </div>`;
    };
    el.innerHTML = `
      <div class="sec-head"><span>TOP TRADE SLOTS (MAX 2)</span><span class="sec-badge">${w.top.length}/2</span></div>
      ${w.top.map(card).join("") || '<div class="empty-box">Ekhon kono confirmed setup nei — jor kore trade noy.</div>'}
      <div class="sec-head" style="margin-top:14px;"><span>NEXT ${w.next.length} — PROSTUTI LIST</span><span class="sec-badge">Signal noy</span></div>
      ${w.next.map(card).join("")}`;
  }

  function renderNifty(snap) {
    const indices = snap.allIndices || (snap.optionSignal ? [snap.optionSignal] : []);
    if (!indices.length) {
      $("niftyBoard").innerHTML = '<div class="empty-box">Waiting for NIFTY 50 live data...</div>';
      return;
    }
    $("niftyBoard").innerHTML = indices.map((ix, i) => {
      const side = ix.side || "WAIT";
      const hot = side === "CALL" ? "hot-call" : side === "PUT" ? "hot-put" : "";
      const actCls = side === "CALL" ? "call" : side === "PUT" ? "put" : "";
      const oi = ix.oiCtx || {};
      const mtf = ix.optMtf || {};
      const pctCls = ix.pct > 0 ? "green" : ix.pct < 0 ? "red" : "muted";
      return `
        <div class="card ${hot}">
          <div class="card-top">
            <div>
              <div class="card-title"><span class="rank-pill">#${i + 1}</span>${esc(ix.label)} ${esc(ix.spot)}</div>
              <div class="pct-pill ${pctCls}">${ix.pct >= 0 ? "+" : ""}${esc(ix.pct)}%</div>
            </div>
            <div class="status-col">
              <div class="act-txt ${actCls}">${esc(ix.action)}</div>
              <div class="prob-txt">${esc(ix.activeProb)}%</div>
            </div>
          </div>
          ${splitBar(ix.callProb, ix.putProb, "CALL", "PUT")}
          <div class="meta-line">
            <strong>${esc(ix.strikeName)}</strong> · ${esc(ix.expiryLabel)} · <strong>LTP ₹${esc(ix.optLtp)}</strong> ${renderDots(ix.trendDots)}
          </div>
          <div class="tags-row">
            ${ix.paTag ? `<span class="tag">${esc(ix.paTag)}</span>` : ""}
            ${mtf.mtfTag ? `<span class="tag green">${esc(mtf.mtfTag)}</span>` : ""}
            ${oi.futState && oi.futState !== "NO_DATA" ? `<span class="tag amber">FUT: ${esc(oi.futState)}</span>` : ""}
            ${oi.callWall ? `<span class="tag red">CE Wall ${esc(oi.callWall)}</span>` : ""}
            ${oi.putWall ? `<span class="tag green">PE Wall ${esc(oi.putWall)}</span>` : ""}
            ${ix.pcr ? `<span class="tag">PCR ${esc(ix.pcr)}</span>` : ""}
          </div>
          <div class="lvl-grid">
            <div class="lvl-box"><div class="lvl-k">OPT SL</div><div class="lvl-v red">₹${esc(ix.optSl)}</div></div>
            <div class="lvl-box"><div class="lvl-k">FAST T1</div><div class="lvl-v green">₹${esc(ix.optT1)}</div></div>
            <div class="lvl-box"><div class="lvl-k">TARGET 2</div><div class="lvl-v cyan">₹${esc(ix.optT2)}</div></div>
            <div class="lvl-box"><div class="lvl-k">MY LOTS</div><div class="lvl-v">${esc(ix.lots)} (${esc(ix.lotSize)})</div></div>
          </div>
          <div class="bar-wrap"><div class="bar-fill" style="width:${Math.min(100, Math.max(0, ix.activeProb || 0))}%"></div></div>
        </div>`;
    }).join("");

    const optBook = (snap.demoPortfolio || {}).option;
    $("niftyBookBadge").textContent = optBook ? ((optBook.dayPnl >= 0 ? "+" : "") + rs(optBook.dayPnl)) : "₹0";
    $("niftyDemoBook").innerHTML = renderDemoBook(optBook, "No NIFTY DEMO position yet today.");
  }

  function renderStockOptions(snap) {
    const list = snap.stockOptions || [];
    renderWatch($("soWatch"), (snap.watch || {}).stockOpt, true);
    const soBook = (snap.demoPortfolio || {}).stockOption;
    $("soBookBadge").textContent = soBook ? ((soBook.dayPnl >= 0 ? "+" : "") + rs(soBook.dayPnl)) : "₹0";
    $("stockOptDemoBook").innerHTML = renderDemoBook(soBook, "Waiting for top confirmed Stock ATM Option setup (0/1/2 open, Fixed 1 Lot).");

    const fnoCnt = list.filter((x) => x.isFno && !x.banned).length;
    $("soCountBadge").textContent = `${fnoCnt}/${list.length} F&O`;
    if (!list.length) {
      const msg = snap.brokerConnected
        ? "Loading Admin 15-stock ATM Options & Futures..."
        : "STANDBY — Owner Admin Panel theke m.Stock Token activate korun.";
      $("stockOptBoard").innerHTML = `<div class="empty-box">${esc(msg)}</div>`;
      return;
    }

    $("stockOptBoard").innerHTML = list.map((so) => {
      const side = so.side || "WAIT";
      const hot = side === "CALL" ? "hot-call" : side === "PUT" ? "hot-put" : (so.rank <= 2 && so.isFno && !so.banned ? "top2" : "");
      const actCls = side === "CALL" ? "call" : side === "PUT" ? "put" : "";
      const fc = so.futCtx || {};
      const mtf = so.optMtf || {};
      const pctCls = so.spotPct > 0 ? "green" : so.spotPct < 0 ? "red" : "muted";
      return `
        <div class="card ${hot}">
          <div class="card-top">
            <div>
              <div class="card-title">
                <span class="rank-pill ${so.rank <= 2 ? "top" : ""}">#${so.rank}</span>${esc(so.sym)} <span class="muted" style="font-size:12px;">₹${esc(so.spot)}</span>
              </div>
              <div class="pct-pill ${pctCls}">${so.spotPct >= 0 ? "+" : ""}${esc(so.spotPct)}% · ${esc(so.sector)}</div>
            </div>
            <div class="status-col">
              <div class="act-txt ${actCls}">${esc(so.action)}</div>
              <div class="prob-txt">${esc(so.activeProb)}%</div>
            </div>
          </div>
          <div class="meta-line">
            <strong>${esc(so.strikeName)}</strong> · ${esc(so.expiryLabel)} · <strong>LTP ₹${esc(so.optLtp)}</strong> ${renderDots(so.trendDots)}
          </div>
          <div class="tags-row">
            ${so.banned ? '<span class="tag red">NSE F&amp;O BAN</span>' : ""}
            ${!so.isFno ? '<span class="tag amber">NON-F&amp;O</span>' : '<span class="tag">1 LOT (' + esc(so.lotSize) + ')</span>'}
            ${fc.futState && fc.futState !== "NO_DATA" ? `<span class="tag ${so.futAligned ? "green" : "amber"}">FUT: ${esc(fc.futState)} (${fc.futOiPct >= 0 ? "+" : ""}${esc(fc.futOiPct)}%)</span>` : ""}
            ${mtf.mtfTag ? `<span class="tag ${mtf.deltaSyncOk ? "green" : "red"}">${esc(mtf.mtfTag)}</span>` : ""}
          </div>
          ${so.isFno && !so.banned ? `
          <div class="lvl-grid">
            <div class="lvl-box"><div class="lvl-k">OPT SL</div><div class="lvl-v red">₹${esc(so.optSl)}</div></div>
            <div class="lvl-box"><div class="lvl-k">FAST T1</div><div class="lvl-v green">₹${esc(so.optT1)}</div></div>
            <div class="lvl-box"><div class="lvl-k">TARGET 2</div><div class="lvl-v cyan">₹${esc(so.optT2)}</div></div>
            <div class="lvl-box"><div class="lvl-k">1-LOT COST</div><div class="lvl-v">${rs(so.estCost)}</div></div>
          </div>` : ""}
          <div class="bar-wrap"><div class="bar-fill" style="width:${Math.min(100, Math.max(0, so.activeProb || 0))}%"></div></div>
        </div>`;
    }).join("");
  }

  function renderStocks(snap) {
    const stocks = snap.stocks || [];
    renderWatch($("eqWatch"), (snap.watch || {}).equity, false);
    const eqBook = (snap.demoPortfolio || {}).equity;
    $("eqBookBadge").textContent = eqBook ? ((eqBook.dayPnl >= 0 ? "+" : "") + rs(eqBook.dayPnl)) : "₹0";
    $("eqDemoBook").innerHTML = renderDemoBook(eqBook, "No Intraday Equity DEMO position yet today.");
    $("eqCountBadge").textContent = `${stocks.length}/${(snap.tickers || []).length || 15}`;

    if (!stocks.length) {
      const pend = (snap.stocksPending || []).length;
      const msg = snap.brokerConnected
        ? `Loading 15 Intraday Stocks...${pend ? " (Pending: " + pend + ")" : ""}`
        : "STANDBY — Owner Admin Panel theke m.Stock Token activate korun.";
      $("stocksBoard").innerHTML = `<div class="empty-box">${esc(msg)}</div>`;
      return;
    }
    $("stocksBoard").innerHTML = stocks.map((st, idx) => {
      const side = st.side || "WAIT";
      const hot = side === "BUY" ? "hot-call" : side === "SELL" ? "hot-put" : "";
      const actCls = side === "BUY" ? "call" : side === "SELL" ? "put" : "";
      const pctCls = st.pct > 0 ? "green" : st.pct < 0 ? "red" : "muted";
      return `
        <div class="card ${hot}">
          <div class="card-top">
            <div>
              <div class="card-title"><span class="rank-pill">#${idx + 1}</span>${esc(st.sym)} <span class="muted" style="font-size:12px;">₹${esc(st.price)}</span></div>
              <div class="pct-pill ${pctCls}">${st.pct >= 0 ? "+" : ""}${esc(st.pct)}% · VWAP ₹${esc(st.vwap)}</div>
            </div>
            <div class="status-col">
              <div class="act-txt ${actCls}">${esc(st.action)}</div>
              <div class="prob-txt">${esc(st.prob)}%</div>
            </div>
          </div>
          <div class="meta-line">
            ${esc(st.boxText)} · Vol ${esc(st.volRatio)}x ${renderDots(st.trendDots)}
          </div>
          <div class="tags-row">
            ${st.paTag ? `<span class="tag">${esc(st.paTag)}</span>` : ""}
            <span class="tag">SL ${esc(st.slPct)}%</span>
            <span class="tag">Qty ${esc(st.calcQty)}</span>
          </div>
          <div class="lvl-grid">
            <div class="lvl-box"><div class="lvl-k">STOP LOSS</div><div class="lvl-v red">₹${esc(st.stopLoss)}</div></div>
            <div class="lvl-box"><div class="lvl-k">TARGET 1</div><div class="lvl-v green">₹${esc(st.target1)}</div></div>
            <div class="lvl-box"><div class="lvl-k">TARGET 2</div><div class="lvl-v cyan">₹${esc(st.target2)}</div></div>
            <div class="lvl-box"><div class="lvl-k">EMA 9</div><div class="lvl-v">₹${esc(st.ema9)}</div></div>
          </div>
          <div class="bar-wrap"><div class="bar-fill" style="width:${Math.min(100, Math.max(0, st.prob || 0))}%"></div></div>
        </div>`;
    }).join("");
  }

  function renderFeed(snap) {
    const pf = snap.demoPortfolio || {};
    const opt = pf.option || { dayPnl: 0, openCount: 0, closedCount: 0, wins: 0, losses: 0 };
    const so = pf.stockOption || { dayPnl: 0, openCount: 0, closedCount: 0, wins: 0, losses: 0 };
    const eq = pf.equity || { dayPnl: 0, openCount: 0, closedCount: 0, wins: 0, losses: 0 };
    const tot = pf.total || { dayPnl: 0, charges: 0 };

    $("totalPnlBadge").textContent = (tot.dayPnl >= 0 ? "+" : "") + rs(tot.dayPnl);
    $("pnlSummaryCards").innerHTML = `
      <div class="pnl-card">
        <div class="pnl-title">TOTAL DAY NET P&amp;L</div>
        <div class="pnl-num ${pnlCls(tot.dayPnl)}">${tot.dayPnl >= 0 ? "+" : ""}${rs(tot.dayPnl)}</div>
        <div class="pnl-sub">Charges: ${rs(tot.charges)}</div>
      </div>
      <div class="pnl-card">
        <div class="pnl-title">NIFTY 50 OPTION</div>
        <div class="pnl-num ${pnlCls(opt.dayPnl)}">${opt.dayPnl >= 0 ? "+" : ""}${rs(opt.dayPnl)}</div>
        <div class="pnl-sub">Open ${opt.openCount} · W:${opt.wins}/L:${opt.losses}</div>
      </div>
      <div class="pnl-card">
        <div class="pnl-title">STOCK ATM OPTIONS (1 LOT)</div>
        <div class="pnl-num ${pnlCls(so.dayPnl)}">${so.dayPnl >= 0 ? "+" : ""}${rs(so.dayPnl)}</div>
        <div class="pnl-sub">Open ${so.openCount} · W:${so.wins}/L:${so.losses}</div>
      </div>
      <div class="pnl-card">
        <div class="pnl-title">15 INTRADAY STOCKS</div>
        <div class="pnl-num ${pnlCls(eq.dayPnl)}">${eq.dayPnl >= 0 ? "+" : ""}${rs(eq.dayPnl)}</div>
        <div class="pnl-sub">Open ${eq.openCount} · W:${eq.wins}/L:${eq.losses}</div>
      </div>`;

    const feed = snap.plannerFeed || [];
    $("feedCountBadge").textContent = `${feed.length} Events`;
    if (!feed.length) {
      $("liveFeedList").innerHTML = '<div class="empty-box">No DEMO entries or exits recorded yet today.</div>';
      return;
    }
    $("liveFeedList").innerHTML = feed.map((f) => {
      const segLbl = f.segment === "STOCK_OPTION" ? "STOCK OPT" : f.segment === "OPTION" ? "NIFTY OPT" : "EQUITY";
      const advCls = f.kind === "EXIT_ALERT" ? "exit" : f.kind === "SHAKEOUT_HOLD" ? "shake" : "";
      return `
        <div class="pos-row">
          <div class="pos-top">
            <div class="pos-sym"><span class="rank-pill">${segLbl}</span>${esc(f.sym)} <span class="muted" style="font-size:11px;">${esc(f.side)} · ${esc(f.qtyLabel)}</span></div>
            <div class="pos-pnl ${pnlCls(f.pnl)}">${f.pnl >= 0 ? "+" : ""}${rs(f.pnl)}</div>
          </div>
          <div class="pos-meta">
            <span>${esc(f.time)}</span>
            <span>In ₹${esc(f.entry)}</span>
            <span>${f.status === "OPEN" ? "LTP" : "Out"} ₹${esc(f.ltp)}</span>
            <span>SL ₹${esc(f.sl)}</span>
          </div>
          <div class="advice-pill ${advCls}">${esc(f.badge)}${f.note ? " · " + esc(f.note) : ""}</div>
        </div>`;
    }).join("");
  }

  function renderDiag(snap) {
    const d = snap.diag || {};
    const fii = snap.fiiDii || {};
    const pm = snap.preMarketBias || {};
    const lp = snap.liveProof || {};
    const vetos = snap.vetoStats || {};
    $("verBadge").textContent = "v" + (snap.version || "3.7");

    const vetoRows = Object.entries(vetos).map(([k, v]) => `
      <div style="display:flex;justify-content:space-between;padding:4px 0;border-bottom:1px solid rgba(255,255,255,0.05);font-size:11.5px;">
        <span class="muted">${esc(k)}</span><strong>${esc(v)}</strong>
      </div>`).join("");

    $("diagPanel").innerHTML = `
      <div class="card">
        <div class="card-sub-title">Server &amp; Data Health</div>
        <div class="kv-grid">
          <div class="kv"><span>Backend Version</span><strong>v${esc(snap.version)} (${snap.brokerConnected ? "CONNECTED" : "STANDBY"})</strong></div>
          <div class="kv"><span>Feed Age</span><strong>${snap.feedAgeSec != null ? snap.feedAgeSec + "s" : "--"}</strong></div>
          <div class="kv"><span>15 Intraday Stocks</span><strong>${esc(d.loadedEquityCount || 0)} loaded</strong></div>
          <div class="kv"><span>Stock ATM Options</span><strong>${esc(d.loadedStockOptCount || 0)} F&amp;O active</strong></div>
          <div class="kv"><span>FII Auto Fetch</span><strong class="${d.autoFiiOk ? "green" : "amber"}">${d.autoFiiOk ? "AUTO NSE OK" : "MANUAL/WAIT"} (${esc(fii.dateLabel || "--")})</strong></div>
          <div class="kv"><span>NSE F&amp;O Ban List</span><strong>${esc(d.fnoBanCount || 0)} banned</strong></div>
          <div class="kv"><span>Stock Opt Slots</span><strong>Max ${esc(d.maxOpenStockOption || 2)} open / ${esc(d.maxStockOptionTradesPerDay || 5)} day</strong></div>
          <div class="kv"><span>Stock Opt Loss Lock</span><strong>₹${esc(d.stockOptDailyMaxLossRs || 3500)} (Separate)</strong></div>
        </div>
      </div>
      <div class="card">
        <div class="card-sub-title">FII/DII Participant OI Pre-Market Bias (${esc(pm.date || "--")})</div>
        <div style="font-size:12px;font-weight:700;margin-bottom:6px;" class="${pm.bias === "BULL_LEAN" ? "green" : pm.bias === "BEAR_LEAN" ? "red" : "amber"}">${esc(pm.verdict || "Waiting")}</div>
        <div class="kv-grid">
          <div class="kv"><span>FII Fut Long %</span><strong>${esc(pm.fiiFutLongPct || 50)}%</strong></div>
          <div class="kv"><span>Pro / Client Long %</span><strong>${esc(pm.proFutLongPct || 50)}% / ${esc(pm.clientFutLongPct || 50)}%</strong></div>
        </div>
      </div>
      <div class="card">
        <div class="card-sub-title">All-Time DEMO Track Record</div>
        <div class="kv-grid">
          <div class="kv"><span>Closed Trades / Days</span><strong>${esc(lp.trades || 0)} trades · ${esc(lp.days || 0)} days</strong></div>
          <div class="kv"><span>Profit Factor / Net</span><strong class="${pnlCls(lp.net)}">PF ${esc(lp.pf || 0)} · ${rs(lp.net || 0)}</strong></div>
        </div>
      </div>
      <div class="card">
        <div class="card-sub-title">Today's Veto Stats (Fake Moves Blocked)</div>
        ${vetoRows || '<div class="muted" style="font-size:11.5px;">No vetoes recorded yet today.</div>'}
      </div>`;
  }

  function checkSignalAlarms(snap) {
    const cur = new Set();
    (snap.allIndices || []).forEach((ix) => {
      if (ix.side === "CALL" || ix.side === "PUT") cur.add("IDX_" + ix.indexKey + "_" + ix.side);
    });
    (snap.stockOptions || []).forEach((so) => {
      if (so.side === "CALL" || so.side === "PUT") cur.add("SO_" + so.sym + "_" + so.side);
    });
    (snap.stocks || []).forEach((st) => {
      if (st.side === "BUY" || st.side === "SELL") cur.add("EQ_" + st.sym + "_" + st.side);
    });
    for (const k of cur) {
      if (!lastSignalKeys.has(k)) {
        beep(920, 0.18);
        break;
      }
    }
    lastSignalKeys = cur;
  }

  function renderAll(snap) {
    $("statusSub").textContent = (snap.brokerConnected ? "m.Stock LIVE · " : "STANDBY · ") + (snap.serverTime || "");
    const ma = snap.macroAnalysis || {};
    $("mGlobal").textContent = `${ma.bias || "WAIT"} ${ma.net >= 0 ? "+" : ""}${ma.net || 0}`;
    $("mGlobal").className = "m-val " + (ma.bias === "BULLISH" ? "green" : ma.bias === "BEARISH" ? "red" : "amber");

    const fii = snap.fiiDii || {};
    const fCash = Math.round(Number(fii.fiiCashCr || 0));
    $("mFii").textContent = `${fCash >= 0 ? "+" : ""}${fCash}Cr`;
    $("mFii").className = "m-val " + (fCash > 0 ? "green" : fCash < 0 ? "red" : "muted");

    const vix = Number(snap.vix || 0);
    $("mVix").textContent = vix > 0 ? vix.toFixed(1) : "--";
    $("mVix").className = "m-val " + (vix > 20 ? "red" : vix > 0 ? "cyan" : "muted");

    const pw = snap.primeWindow || {};
    $("mPrime").textContent = pw.ok ? "PRIME ON" : "LUNCH/OFF";
    $("mPrime").className = "m-val " + (pw.ok ? "green" : "amber");

    renderNifty(snap);
    renderStockOptions(snap);
    renderStocks(snap);
    renderFeed(snap);
    renderDiag(snap);
    checkSignalAlarms(snap);
  }

  async function pollOnce() {
    if (!appCode) {
      $("authGate").classList.remove("hidden");
      return;
    }
    try {
      const r = await fetch(`${API_BASE}/api/live`, {
        headers: { "X-App-Code": appCode },
        cache: "no-store"
      });
      if (r.status === 403) {
        $("authGate").classList.remove("hidden");
        $("authMsg").textContent = "Invalid Activation Code. Check code and try again.";
        return;
      }
      const j = await r.json();
      if (j && j.ok) {
        $("authGate").classList.add("hidden");
        renderAll(j);
      } else {
        $("statusSub").textContent = (j && j.error) ? j.error : "Engine warming up...";
      }
    } catch (e) {
      $("statusSub").textContent = "Waking Render server (up to 45s)...";
    }
  }

  async function verifyAndSave(codeVal, msgEl) {
    const c = (codeVal || "").trim();
    if (!c) { msgEl.textContent = "Enter Activation Code."; return; }
    msgEl.textContent = "Verifying with Render server...";
    try {
      const r = await fetch(`${API_BASE}/api/verify_code`, { headers: { "X-App-Code": c } });
      const j = await r.json();
      if (j && j.ok) {
        appCode = c;
        localStorage.setItem(LS_CODE, appCode);
        $("diagCodeInput").value = appCode;
        msgEl.textContent = "Activated!";
        $("authGate").classList.add("hidden");
        pollOnce();
      } else {
        msgEl.textContent = (j && j.message) || "Invalid Activation Code.";
      }
    } catch (e) {
      msgEl.textContent = "Server waking up or unreachable. Try again in 15s.";
    }
  }

  function downloadCsv(scope) {
    if (!appCode) return;
    const url = `${API_BASE}/api/eod_csv?mode=DEMO&scope=${scope}&code=${encodeURIComponent(appCode)}`;
    window.open(url, "_blank");
  }

  // Tabs
  document.querySelectorAll(".nav-btn").forEach((btn) => {
    btn.addEventListener("click", () => {
      document.querySelectorAll(".nav-btn").forEach((b) => b.classList.remove("active"));
      document.querySelectorAll(".tab-pane").forEach((p) => p.classList.remove("active"));
      btn.classList.add("active");
      const pane = $("tab-" + btn.dataset.tab);
      if (pane) pane.classList.add("active");
      window.scrollTo({ top: 0, behavior: "instant" });
    });
  });

  // Alarm toggle
  const syncAlarmBtn = () => {
    $("btnAlarm").classList.toggle("active", alarmOn);
    $("btnAlarm").innerHTML = alarmOn ? "&#128276; Alarm" : "&#128277; Muted";
  };
  syncAlarmBtn();
  $("btnAlarm").addEventListener("click", () => {
    alarmOn = !alarmOn;
    localStorage.setItem(LS_ALARM, alarmOn ? "1" : "0");
    syncAlarmBtn();
    if (alarmOn) beep(760, 0.12);
  });

  $("btnActivate").addEventListener("click", () => verifyAndSave($("codeInput").value, $("authMsg")));
  $("btnSaveCode").addEventListener("click", () => verifyAndSave($("diagCodeInput").value, $("diagCodeMsg")));
  $("btnCsvToday").addEventListener("click", () => downloadCsv("TODAY"));
  $("btnCsvAll").addEventListener("click", () => downloadCsv("ALL"));

  if (appCode) {
    $("diagCodeInput").value = appCode;
    pollOnce();
  } else {
    $("authGate").classList.remove("hidden");
  }
  pollTimer = setInterval(pollOnce, CFG.POLL_MS || 3000);
})();
