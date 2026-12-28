/* 兔子老師的教室：作答進度自動儲存（七～九年級數學雷達診斷、數學群島、會考複習戰士共用）
 * 每答一題、每看一步提示就存一次：先存在這台裝置，再同步到雲端的學生紀錄（drafts 欄位）。
 * 各網站只要：1) 在主程式前載入本檔  2) 啟動前呼叫 installSaveProgress()  3) 同步雲端時帶上 drafts。
 *
 * 草稿格式 drafts[key] = { s, rid, t, L }
 *   key：單元編號（"0"；只做基礎題是 "0b"）、"review1"、"mock"、"gen3"
 *   s：上一次「完成或從頭開始」的時間，早於它的作答一律作廢；rid：這一回開始的時間；t：最後儲存時間
 *   L：每題 { k 題目代碼, o 選項順序, h 看了幾步提示, a 選了哪個選項（-1 未作答）, c 是否答對, at 時間, r 錯題重練結果, x 加練題內容 }
 */
(function () {
  "use strict";
  let drafts = {}, round = null, replaying = false, syncTimer = null, dirty = false, lastPromote = null, mergedDraft = false, syncing = null;

  // ---------- 小工具 ----------
  function qKey(q) {
    let h = 2166136261; const s = q.q + "|" + q.options.join("|") + (q.gen && q.fig ? JSON.stringify(q.fig) : "");
    for (let i = 0; i < s.length; i++) { h ^= s.charCodeAt(i); h = Math.imul(h, 16777619); }
    return (h >>> 0).toString(36) + s.length.toString(36);
  }
  let qMap = null;
  function findByKey(k) {
    if (!qMap) { qMap = {}; appData.modules.forEach(m => m.practice.forEach(q => { qMap[qKey(q)] = q; })); }
    return qMap[k];
  }
  const viewKey = v => typeof v === "number" ? v + (typeof useBasic === "function" && useBasic(v) ? "b" : "") : String(v);
  const isRound = k => /^(\d+b?|review[123]|mock|gen\d+)$/.test(k);
  const keyView = k => /^\d+b?$/.test(k) ? parseInt(k, 10) : k;
  const touched = e => e.a >= 0 || e.h > 0;
  const doneN = d => d.L.filter(e => e.a >= 0).length;
  const isOpen = d => !!d && d.L.some(touched) && d.L.some(e => e.a < 0);
  function lsOK() { try { localStorage.setItem("__sp", "1"); localStorage.removeItem("__sp"); return true; } catch (e) { return false; } }
  function canSave() { return lsOK() || !!db; }
  function keyTitle(k) {
    let m;
    if ((m = /^(\d+)(b?)$/.exec(k))) { const u = appData.modules[+m[1]]; return u ? u.title + (m[2] ? "（基礎題）" : "") : ""; }
    if ((m = /^review(\d)$/.exec(k))) return "錯題重練・" + STAGE_INFO[m[1]].short;
    if ((m = /^gen(\d+)$/.exec(k))) { const u = appData.modules[+m[1]]; return u ? "隨機加練・" + u.title : ""; }
    return k === "mock" ? "會考比例模擬" : "";
  }

  // ---------- 儲存與合併 ----------
  const lsKey = () => LS_PREFIX + "drafts_" + getStudentId();
  function persist() { if (studentName) lsSet(lsKey(), drafts); }
  function pack(D) { const o = {}; for (const k in D) { const d = D[k]; o[k] = { s: d.s, rid: d.rid, t: d.t, j: JSON.stringify(d.L) }; } return o; }   // 雲端不能存巢狀陣列，題目轉成文字
  function unpack(D) {
    const o = {};
    for (const k in D || {}) { try { const d = D[k]; if (isRound(k)) o[k] = { s: d.s || 0, rid: d.rid || 0, t: d.t || 0, L: d.j ? JSON.parse(d.j) : [] }; } catch (e) {} }
    return o;
  }
  // 兩台裝置都有同一回的進度 → 逐題合併；同一題兩邊都作答，以先作答的為準
  function mergeOne(k, a, b) {
    if (!a) return b; if (!b) return a;
    const s = Math.max(a.s, b.s), live = d => d.L.filter(e => e.at > s);
    const A = { ...a, L: live(a) }, B = { ...b, L: live(b) }, nw = B.t > A.t ? B : A, od = nw === A ? B : A;
    const base = { s, rid: nw.rid, t: Math.max(a.t, b.t) };
    if (!nw.L.length || !od.L.length) return { ...base, rid: (nw.L.length ? nw : od).rid, L: nw.L.length ? nw.L : od.L };
    if (a.rid !== b.rid && /^(mock|gen)/.test(k)) return { ...base, L: nw.L };
    const M = new Map(od.L.map(e => [e.k, e]));
    const L = nw.L.map(e => {
      const p = M.get(e.k); if (!p) return e; M.delete(e.k);
      if (e.a >= 0 && p.a >= 0) return p.at < e.at ? p : e;
      if (e.a >= 0 || p.a >= 0) return e.a >= 0 ? e : p;
      return p.h > e.h ? p : e;
    });
    return { ...base, L: L.concat([...M.values()]) };
  }
  function mergeDrafts(X, Y) { const o = { ...X }; for (const k in Y) o[k] = mergeOne(k, o[k], Y[k]); return o; }
  const sigOf = d => d ? d.L.filter(touched).map(e => e.k + e.h + "." + e.a).sort().join() : "";

  function queueSync() {
    dirty = true;
    if (syncTimer) return;   // 連續作答時每 3 秒最多同步一次，節省雲端用量
    syncTimer = setTimeout(flush, 3000);
  }
  function flush() { clearTimeout(syncTimer); syncTimer = null; if (!dirty || !db || !studentName) return Promise.resolve(); dirty = false; const p = syncDataToCloud().finally(() => { if (syncing === p) syncing = null; }); syncing = p; return p; }

  function saveRound() {
    if (!round || replaying || !studentName) return;
    const old = drafts[round.key], tm = document.getElementById("mock-timer");
    const L = currentModuleData.map((q, i) => {
      const st = qState[i], a = st.answered ? q.options.indexOf(q.shuffled[st.selectedOption]) : -1;
      const e = { k: qKey(q), o: q.shuffled.map(x => q.options.indexOf(x)).join(","), h: st.answered ? st.hintsUsed : st.hintsShown, a, at: st._at || round.rid };
      if (a >= 0) e.c = st.correct ? 1 : 0;
      if (st._r) e.r = st._r;
      if (q.gen) { const { shuffled, ...x } = q; e.x = x; }
      return e;
    });
    if (tm) { const p = tm.textContent.replace(/[^\d:]/g, "").split(":"); L[0].sec = (+p[0] || 0) * 60 + (+p[1] || 0); }
    drafts[round.key] = { s: old ? old.s : 0, rid: round.rid, t: Date.now(), L };
    persist(); queueSync(); paintStatus();
  }
  function clearDraft(k) { const n = Date.now(); drafts[k] = { s: n, rid: 0, t: n, L: [] }; persist(); }

  // ---------- 接續作答 ----------
  function applyOrder(q, e) {
    const idx = e.o.split(",").map(Number);
    const ok = idx.length === q.options.length && idx.every(i => i >= 0 && i < q.options.length);
    return { ...q, shuffled: ok ? idx.map(i => q.options[i]) : q.shuffled || shuffleArray(q.options) };
  }
  function buildResume(key, d) {
    const E = new Map(d.L.map(e => [e.k, e])), fresh = currentModuleData, items = [];
    if (/^\d/.test(key)) fresh.forEach(q => { const e = E.get(qKey(q)); items.push(e ? [applyOrder(q, e), e] : [q, null]); });   // 單元：以目前題庫為準，老師改過的題目會重新作答
    else if (/^review/.test(key)) {   // 錯題重練：已作答的保留，還沒作答的要仍在這一關，再補上新解鎖的
      const F = new Map(fresh.map(q => [qKey(q), q]));
      d.L.forEach(e => { const q = e.a >= 0 ? findByKey(e.k) : F.get(e.k); F.delete(e.k); if (q) items.push([applyOrder(q, e), e]); });
      F.forEach(q => items.push([q, null]));
    } else d.L.forEach(e => { const q = e.x || findByKey(e.k); if (q) items.push([applyOrder(q, e), e]); });
    return items;
  }
  function replay(modIdx, i, e) {
    const st = qState[i]; st._at = e.at; st.hintsShown = Math.min(3, e.h); if (st.hintsShown === 3) st.isMistake = true;
    if (e.a < 0) { if (e.h) updateQuestionUI(i); return; }
    const q = currentModuleData[i], o = q.shuffled.indexOf(q.options[e.a]); if (o < 0) return;
    st._r = e.r || null;
    // 只重畫畫面、重算本回得分；錯題與關卡在當初作答時已經記過，不再重複記
    const keep = [addToMistakes, promoteMistake, checkModuleCompletion, nowTs];
    try {
      addToMistakes = () => {}; promoteMistake = () => e.r || null; checkModuleCompletion = () => {}; nowTs = () => e.at;
      if (orig.selectHintOption.length === 3) orig.selectHintOption(modIdx, i, o); else orig.selectHintOption(i, o);
    } finally { [addToMistakes, promoteMistake, checkModuleCompletion, nowTs] = keep; }
  }
  const orig = {};

  function renderRound(modIdx) {
    round = null;
    orig.renderModule(modIdx);
    const box = document.getElementById("quiz-container");
    const key = viewKey(modIdx);
    if (!isQuizActive || !box || !isRound(key)) return;
    const d = drafts[key];
    round = { key, rid: Math.max(Date.now(), (d ? d.s : 0) + 1) };
    let resumed = false;
    if (isOpen(d)) {
      const items = buildResume(key, d);
      if (items.some(([, e]) => e && touched(e)) && items.some(([, e]) => !e || e.a < 0)) {
        resumed = true; round.rid = d.rid;
        currentModuleData = items.map(x => x[0]); currentModuleCorrectCount = 0; qState = [];
        box.outerHTML = renderHintQuizUI(modIdx);
        replaying = true;
        try { items.forEach(([, e], i) => { if (e) replay(modIdx, i, e); }); } finally { replaying = false; }
        document.getElementById("score-badge").textContent = `獨立答對: ${currentModuleCorrectCount}/${currentModuleData.length}`;
        triggerKatex(document.getElementById("quiz-container"));
        const sec = (d.L.find(e => e.sec) || {}).sec;
        if (key === "mock" && sec) resumeTimer(sec);
      } else clearDraft(key);
    }
    decorate(modIdx, resumed, d);
    if (resumed) {
      const n = qState.findIndex(s => !s.answered);
      setTimeout(() => goto(n), 60);
      showToast(`⏯ 接續上次的進度，從第 ${n + 1} 題開始！`, "ok", 4000);
    }
  }
  function goto(i) { const el = document.getElementById("q-block-" + i); if (el) { el.style.scrollMarginTop = "88px"; el.scrollIntoView({ block: "start" }); } }
  function resumeTimer(sec) {
    stopMockTimer(); const t0 = Date.now() - sec * 1000;
    const tick = () => { const el = document.getElementById("mock-timer"); if (!el) return stopMockTimer(); const s = Math.floor((Date.now() - t0) / 1000); el.textContent = `⏱ ${String(Math.floor(s / 60)).padStart(2, "0")}:${String(s % 60).padStart(2, "0")}`; };
    tick(); mockTimer = setInterval(tick, 1000);
  }

  // ---------- 作答頁上的按鈕與狀態 ----------
  function decorate(modIdx, resumed, d) {
    const badge = document.getElementById("score-badge"), ab = document.getElementById("abandon-btn"), box = document.getElementById("quiz-container");
    if (badge) badge.insertAdjacentHTML("afterend", `<div id="sp-status" class="px-4 py-2.5 rounded-2xl bg-emerald-50 text-emerald-800 font-bold text-sm"></div>`);
    if (resumed && box) box.insertAdjacentHTML("beforebegin", `<div id="sp-banner" class="mb-6 rounded-2xl bg-emerald-50 border border-emerald-200 px-5 py-4 text-emerald-900 font-bold">⏯ 已接續上次的進度（${fmtTime(d.t)} 儲存），已完成 ${qState.filter(s => s.answered).length}/${qState.length} 題。</div>`);
    if (ab) {
      ab.textContent = "⏸ 先休息，下次繼續"; ab.className = "px-6 py-3 rounded-2xl bg-emerald-600 hover:bg-emerald-700 text-white font-black";
      ab.insertAdjacentHTML("afterend", `<div id="sp-more" class="mt-4"><div class="text-sm text-stone-500">每答一題都會自動儲存，可以放心離開。</div><button id="sp-restart" class="mt-3 text-sm text-stone-500 underline hover:text-stone-700">清除這一回，從頭開始</button></div>`);
      const rb = document.getElementById("sp-restart"); let armed = null;
      rb.onclick = () => {
        if (!armed) { rb.textContent = `確定清除這一回已作答的 ${qState.filter(s => s.answered).length} 題嗎？再按一次就清除`; rb.classList.add("text-rose-600", "font-bold"); armed = setTimeout(() => { armed = null; rb.textContent = "清除這一回，從頭開始"; rb.classList.remove("text-rose-600", "font-bold"); }, 5000); return; }
        clearTimeout(armed); clearDraft(round.key); queueSync(); renderModule(modIdx); renderNav(); window.scrollTo(0, 0);
      };
    }
    paintStatus();
  }
  function paintStatus() {
    const el = document.getElementById("sp-status"); if (!el || !round) return;
    const n = qState.filter(s => s.answered).length;
    el.textContent = !canSave() ? `⚠️ 這個瀏覽器無法儲存進度 ${n}/${qState.length}` : `💾 進度 ${n}/${qState.length}${n || qState.some(s => s.hintsShown) ? " 已儲存" : ""}`;
  }

  // ---------- 選單、總覽、關卡上的「接續」標示 ----------
  const chip = d => `<span class="sp-chip" style="display:inline-block;margin-left:6px;padding:1px 8px;border-radius:999px;background:#059669;color:#fff;font-size:11px;font-weight:900;white-space:nowrap">⏯ 接續 ${doneN(d)}/${d.L.length}</span>`;
  function annotate() {
    if (!studentName || currentView === "teacher") return;
    document.querySelectorAll("button[onclick*='switchView(']").forEach(b => {
      if (b.closest("#retry-footer") || b.querySelector(".sp-chip")) return;
      const m = /switchView\((?:(\d+)|'(review\d|gen\d+|mock)')\)/.exec(b.getAttribute("onclick")); if (!m) return;
      const d = drafts[m[1] !== undefined ? viewKey(+m[1]) : m[2]]; if (!isOpen(d)) return;
      const inNav = b.closest("#nav-list") && b.querySelector(".min-w-0");
      (inNav || b).insertAdjacentHTML("beforeend", chip(d));
    });
  }
  function openList() {
    return Object.keys(drafts).filter(k => isOpen(drafts[k]) && keyTitle(k) && (!/^\d/.test(k) || viewKey(parseInt(k, 10)) === k)).sort((a, b) => drafts[b].t - drafts[a].t);
  }
  function continuePanel() {
    const old = document.getElementById("sp-continue"); if (old) old.remove();
    const ks = openList(), main = document.getElementById("main-content"); if (!ks.length || !studentName) return;
    const stage = main.querySelector(".stage");
    if (stage) {   // 群島地圖是全螢幕畫面，放一顆浮動按鈕
      const k = ks[0], d = drafts[k];
      stage.insertAdjacentHTML("beforeend", `<button id="sp-continue" data-k="${k}" class="absolute z-40 px-5 py-3 rounded-full bg-emerald-600 text-white font-black shadow-lg text-sm" style="top:${isTall() ? 112 : 122}px;left:12px;max-width:92vw">⏯ 繼續 ${escapeHtml(keyTitle(k))} ${doneN(d)}/${d.L.length}</button>`);
    } else main.insertAdjacentHTML("afterbegin", `<section id="sp-continue" class="mb-6 rounded-[28px] bg-emerald-50 border-2 border-emerald-200 p-5 fade-in"><div class="font-black text-emerald-900 text-lg mb-3">⏯ 還沒寫完，可以接著寫</div><div class="grid sm:grid-cols-2 gap-3">${ks.slice(0, 6).map(k => { const d = drafts[k]; return `<button data-k="${k}" class="text-left bg-white rounded-2xl border border-emerald-200 px-4 py-3 hover:bg-emerald-100"><span class="block font-black text-stone-800">${escapeHtml(keyTitle(k))}</span><span class="block text-sm text-stone-500 mt-1">已完成 ${doneN(d)}/${d.L.length} 題・${fmtTime(d.t)} 儲存</span></button>`; }).join("")}</div></section>`);
    const el = document.getElementById("sp-continue");
    (el.dataset.k ? [el] : [...el.querySelectorAll("[data-k]")]).forEach(b => { b.onclick = () => switchView(keyView(b.dataset.k)); });
  }

  // ---------- 教師後台：未完成的進度 ----------
  function teacherRows(r) {
    const D = unpack(r.drafts);
    return Object.keys(D).filter(k => isOpen(D[k]) && keyTitle(k)).sort((a, b) => D[b].t - D[a].t).map(k => {
      const d = D[k], A = d.L.filter(e => e.a >= 0);
      return { title: keyTitle(k), t: d.t, n: A.length, max: d.L.length, indep: A.filter(e => e.c && e.h < 3).length, full: A.filter(e => e.c && e.h >= 3).length, wrong: A.filter(e => !e.c).length };
    });
  }

  window.draftsForCloud = () => pack(drafts);
  window.autosaveReady = () => canSave();

  window.installSaveProgress = function () {
    ["loadLocal", "mergeCloudIntoLocal", "renderModule", "switchView", "showHint", "selectHintOption", "promoteMistake", "checkModuleCompletion", "openLeaveModal", "changeStudentName", "renderNav", "mergeRecords", "displayTeacherStudentList", "selectTeacherStudent"].forEach(n => { orig[n] = window[n]; });

    loadLocal = function () { orig.loadLocal(); round = null; drafts = lsGet(lsKey(), {}); };
    mergeCloudIntoLocal = function (c) {
      orig.mergeCloudIntoLocal(c);
      if (!c.drafts) return;
      const before = JSON.stringify(Object.keys(drafts).sort().map(k => k + sigOf(drafts[k]))), cur = round && isQuizActive ? sigOf(drafts[round.key]) : null;
      drafts = mergeDrafts(drafts, unpack(c.drafts)); persist();
      if (before === JSON.stringify(Object.keys(drafts).sort().map(k => k + sigOf(drafts[k])))) return;
      if (cur !== null) { if (cur !== sigOf(drafts[round.key])) renderRound(currentView); renderNav(); }   // 剛開始作答時，雲端進度才載入
      else if (!mergedDraft) { mergedDraft = true; setTimeout(() => { mergedDraft = false; refreshHome(); }, 0); }
    };
    renderModule = renderRound;
    switchView = function (v) {   // 沒有出題程式的網站，按「加練」時不要離開目前的作答
      if (/^gen\d+$/.test(String(v)) && typeof G === "undefined") { showToast("🎲 這個網站的隨機加練還沒開放。", "info", 4000); return; }
      orig.switchView(v);
    };
    showHint = function (...a) { const i = a[a.length - 1], b = qState[i].hintsShown; orig.showHint(...a); if (qState[i].hintsShown !== b) { qState[i]._at = Date.now(); saveRound(); } };
    promoteMistake = function (q) { return (lastPromote = orig.promoteMistake(q)); };
    selectHintOption = function (...a) {
      const st = qState[a[a.length - 2]]; if (st.answered) return;
      lastPromote = null; st._at = Date.now(); orig.selectHintOption(...a); st._r = lastPromote;
      if (isQuizActive) { saveRound(); renderNav(); }
    };
    checkModuleCompletion = function (v) {
      const end = qState.every(s => s.answered);
      if (end && round) { clearDraft(round.key); round = null; ["sp-more", "sp-status", "sp-banner"].forEach(id => { const e = document.getElementById(id); if (e) e.remove(); }); }
      orig.checkModuleCompletion(v);
    };
    // 離開作答頁不再跳出「不會記錄」的警告：直接儲存並離開
    openLeaveModal = function () {
      if (!canSave()) return orig.openLeaveModal();
      pauseRound(); confirmLeave();
    };
    changeStudentName = async function () {
      if (isQuizActive && !canSave()) return orig.changeStudentName();
      pauseRound(true); isQuizActive = false;
      const id = getStudentId();
      if ((dirty || syncing) && db) { showToast("💾 正在儲存進度…", "info", 5000); await Promise.race([dirty ? flush() : syncing, new Promise(r => setTimeout(r, 4000))]); hideToast(); }
      if (id !== getStudentId()) return;
      round = null; drafts = {}; dirty = false; orig.changeStudentName();
    };
    if (typeof setAdvMode === "function") { orig.setAdvMode = setAdvMode; setAdvMode = function (on) { if (isQuizActive) { pauseRound(true); isQuizActive = false; } orig.setAdvMode(on); }; }

    renderNav = function () { orig.renderNav(); annotate(); };
    ["renderOverview", "renderWorldMap"].forEach(n => { if (typeof window[n] !== "function") return; const f = window[n]; window[n] = function (...a) { f(...a); continuePanel(); annotate(); }; });
    ["renderReviewHub", "renderBook", "openUnitSheet"].forEach(n => { if (typeof window[n] !== "function") return; const f = window[n]; window[n] = function (...a) { f(...a); annotate(); }; });

    mergeRecords = function (...a) { const rs = a[a.length - 1], o = orig.mergeRecords(...a); o.drafts = pack(rs.reduce((a, r) => mergeDrafts(a, unpack(r.drafts)), {})); return o; };
    displayTeacherStudentList = function (list) {
      orig.displayTeacherStudentList(list);
      const tr = document.querySelectorAll("#t-rows > tr");
      list.forEach((r, i) => { const w = teacherRows(r); if (w.length && tr[i]) tr[i].cells[0].insertAdjacentHTML("beforeend", `<span class="block text-[11px] font-bold text-emerald-700">⏸ 未完成 ${w.length} 回</span>`); });
    };
    selectTeacherStudent = function (id) {
      orig.selectTeacherStudent(id);
      const r = allDashboardRecords.find(x => x.studentId === id), el = document.querySelector("#t-detail > div"), w = r ? teacherRows(r) : [];
      if (!el || !w.length) return;
      el.children[0].insertAdjacentHTML("afterend", `<div id="sp-teacher"><div class="font-bold text-stone-700 mb-2">⏸ 還沒寫完的進度（完成後才會列入下方紀錄）</div><div class="overflow-x-auto border border-emerald-200 rounded-xl"><table class="w-full text-sm"><thead class="bg-emerald-50 text-emerald-900 text-xs"><tr><th class="text-left px-3 py-2">最後作答</th><th class="text-left px-3 py-2">單元</th><th class="px-2 py-2">已完成</th><th class="px-2 py-2">獨立答對</th><th class="px-2 py-2">看完提示才答對</th><th class="px-2 py-2">答錯</th></tr></thead><tbody>${w.map(x => `<tr class="border-t border-stone-100"><td class="px-3 py-2 whitespace-nowrap text-stone-500">${fmtTime(x.t)}</td><td class="px-3 py-2">${escapeHtml(x.title)}</td><td class="px-2 py-2 text-center"><b>${x.n}</b>/${x.max}</td><td class="px-2 py-2 text-center text-emerald-700">${x.indep}</td><td class="px-2 py-2 text-center text-amber-700">${x.full}</td><td class="px-2 py-2 text-center text-rose-600">${x.wrong}</td></tr>`).join("")}</tbody></table></div></div>`);
    };
    const bye = () => { if (document.visibilityState === "hidden") { if (round && isQuizActive && qState.some(s => s.answered || s.hintsShown)) saveRound(); flush(); } };
    document.addEventListener("visibilitychange", bye);
  };
  function refreshHome() {
    if (isQuizActive || !studentName) return;
    renderNav();
    if (currentView === "overview") renderOverview();
    else if (currentView === "map" && typeof renderWorldMap === "function") renderWorldMap();
    else if (currentView === "review") renderReviewHub();
  }
  function pauseRound(quiet) {
    if (!round || !isQuizActive) return;
    if (qState.some(s => s.answered || s.hintsShown)) {
      saveRound(); flush();
      if (!quiet) showToast(`💾 已儲存！完成 ${qState.filter(s => s.answered).length}/${qState.length} 題，下次可以接著寫。`, "ok", 4500);
    }
    round = null;
  }
})();
