"use strict";

const get = (id) => document.getElementById(id);
const dateFormat = new Intl.DateTimeFormat("es-PE", { hour: "2-digit", minute: "2-digit", second: "2-digit" });
const memberStates = {
  "activo": ["Activo", "working"],
  "listo": ["Listo", "good"],
  "sin-idea": ["Sin propuesta", "waiting"],
  "error": ["Aplazado", "warn"],
  "interrumpido": ["Interrumpido", "waiting"],
};
const proofStates = {
  "enviado": ["PR enviado", "good"],
  "verificado": ["Verificado", "good"],
  "omitido": ["Omitido", "waiting"],
  "intentado": ["Intento guardado", "warn"],
};
let currentRoot = "";
let rendered = "";
let nextProblem = null;
let selecting = false;
let selectionTicket = null;
let repeatTicket = null;
let currentStep = "";

function element(tag, className, text) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text !== undefined) node.textContent = text;
  return node;
}

function tone(node, text, name) {
  if (node.textContent !== text) node.textContent = text;
  node.dataset.tone = name;
  return node;
}

function chip(text, name) {
  return tone(element("span", "status"), text, name);
}

function link(label, url, className) {
  const node = element("a", className, label);
  node.href = url;
  node.target = "_blank";
  node.rel = "noopener noreferrer";
  return node;
}

function problemUrl(id) {
  return "https://lefttosolve.com/p/" + encodeURIComponent(id);
}

function renderSelection(selection) {
  nextProblem = selection || null;
  const row = get("next-problem");
  row.hidden = !nextProblem;
  if (nextProblem) {
    const anchor = get("next-link");
    if (nextProblem.mode === "automatic") {
      anchor.textContent = "Selección automática";
      anchor.removeAttribute("href");
    } else if (nextProblem.mode === "stop-retries") {
      anchor.textContent = "Detener reintentos";
      anchor.removeAttribute("href");
    } else {
      anchor.textContent = nextProblem.title === nextProblem.id ? nextProblem.id : nextProblem.title + " · " + nextProblem.id;
      if (nextProblem.retry === "repeat") anchor.textContent += " · Con reintentos";
      anchor.href = problemUrl(nextProblem.id);
    }
  }
}

async function focusRequest(path, options = {}) {
  let response;
  try {
    response = await fetch(path, { ...options, cache: "no-store" });
  } catch {
    throw new Error("Se perdió la conexión con el panel local. Comprueba que panel-enfoque sigue abierto.");
  }
  const data = await response.json().catch(() => null);
  if (data?.error) throw new Error(data.error);
  if (!response.ok || data === null) {
    if ([404, 405, 501].includes(response.status)) {
      throw new Error("El servidor local está desactualizado. Ciérralo con Ctrl+C y vuelve a iniciar panel-enfoque.");
    }
    if (response.status === 403) throw new Error("Abre el panel directamente en " + location.origin + ".");
    throw new Error("El panel devolvió una respuesta inesperada (HTTP " + response.status + ").");
  }
  return data;
}

async function chooseProblem(payload) {
  if (selecting) return;
  selecting = true;
  const buttons = [...document.querySelectorAll(".selector button"), get("retry-step"), get("stop-retries")];
  buttons.forEach((button) => { button.disabled = true; });
  get("selector-message").textContent = "Comprobando la selección…";
  try {
    const data = await focusRequest("/api/enfoque/seleccion", {
      method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(payload),
    });
    renderSelection(data.next_problem);
    selectionTicket = data.next_problem?.ticket || null;
    get("selector-message").textContent = data.next_problem
      ? "Cambio solicitado. El estado aparecerá aquí cuando el bot lo confirme."
      : "Selección quitada.";
    if (payload.id) {
      get("problem-results").replaceChildren();
      get("repeat-retries").checked = false;
    }
  } catch (error) {
    get("selector-message").textContent = error.message;
  } finally {
    selecting = false;
    buttons.forEach((button) => { button.disabled = false; });
  }
}

function selectManual(id) {
  return chooseProblem(get("repeat-retries").checked ? { id, retry: "repeat" } : { id });
}

function renderSearch(items) {
  get("problem-results").replaceChildren(...items.map((problem) => {
    const row = element("li", "problem-result");
    const description = element("div");
    description.append(element("p", "", problem.title), element("code", "", problem.id + " · " + problem.difficulty + "/100"));
    const button = element("button", "selector-button", "Elegir");
    button.type = "button";
    button.setAttribute("aria-label", "Elegir " + problem.title);
    button.addEventListener("click", () => selectManual(problem.id));
    row.append(description, button);
    return row;
  }));
}

function renderMembers(focus, running) {
  const members = Object.values(focus.members || {});
  const working = members.filter((member) => running && member.phase === "activo").length;
  const size = focus.team_size || members.length;
  get("member-count").textContent = size ? working + " / " + size + " activos" : "0 activos";
  get("members").replaceChildren(...(members.length ? members.map((member) => {
    const phase = running ? member.phase : (member.phase === "activo" ? "en-espera" : member.phase);
    const [state, color] = memberStates[phase] || ["En espera", "waiting"];
    const row = element("li", "member");
    row.dataset.phase = phase;
    const marker = element("span", "member-marker");
    marker.setAttribute("aria-hidden", "true");
    const content = element("div", "member-main");
    content.append(element("p", "member-name", member.name), element("p", "member-task", member.task));
    const label = Number.isInteger(member.account) ? state + " · Cta. " + member.account : state;
    const meta = element("div", "member-meta");
    meta.append(chip(label, color));
    if (Number.isFinite(member.started_at)) {
      const duration = element("span", "process-time");
      if (running && member.phase === "activo") duration.dataset.since = member.started_at;
      else if (Number.isFinite(member.ended_at)) duration.textContent = elapsed(member.ended_at - member.started_at);
      meta.append(duration);
    }
    row.append(marker, content, meta);
    return row;
  }) : [element("li", "empty", "El equipo aparecerá cuando el bot elija un problema.")]));
}

function elapsed(seconds) {
  const count = Math.max(0, Math.floor(seconds));
  return count >= 60 ? Math.floor(count / 60) + " min " + count % 60 + " s" : count + " s";
}

function updateTimers() {
  const now = Date.now() / 1000;
  for (const time of document.querySelectorAll("[data-since]")) {
    time.textContent = elapsed(now - Number(time.dataset.since));
  }
  const countdown = get("retry-countdown");
  if (!countdown.hidden) countdown.textContent = "Próximo intento en " + elapsed(Number(countdown.dataset.until) - now);
}

function renderTimeline(focus, active) {
  const entries = focus.timeline || [];
  const goal = get("process-goal");
  goal.hidden = !focus.last_goal;
  goal.textContent = focus.last_goal || "";
  const timer = get("process-time");
  timer.textContent = "";
  delete timer.dataset.since;
  if (Number.isFinite(active?.phase_time)) timer.dataset.since = active.phase_time;
  const rows = entries.map((entry, index) => {
    const row = element("li", "phase-entry");
    if (active && index === entries.length - 1) row.dataset.active = "true";
    const date = new Date(entry.time * 1000);
    const time = element("time", "", dateFormat.format(date));
    time.dateTime = date.toISOString();
    row.append(time, element("span", "", entry.phase));
    return row;
  });
  get("timeline").replaceChildren(...(rows.length ? rows : [element("li", "empty", "Las fases aparecerán al iniciar un objetivo.")]));
}

function renderEvents(focus) {
  const events = (focus.events || []).slice().reverse();
  get("events").replaceChildren(...(events.length ? events.map((event) => {
    const row = element("li", "event");
    const meta = element("div");
    const time = element("time");
    if (Number.isFinite(event.time)) {
      const date = new Date(event.time * 1000);
      time.dateTime = date.toISOString();
      time.textContent = dateFormat.format(date);
    }
    meta.append(element("span", "event-author", event.role), time);
    if (typeof event.goal === "string") {
      meta.append(link(event.goal, problemUrl(event.goal), "event-goal"));
    }
    const message = element("p", "event-text", event.text);
    row.append(meta, message);
    return row;
  }) : [element("li", "empty", "Las consultas al equipo y los resultados de Lean aparecerán aquí.")]));
}

function render(data) {
  if (!selecting) renderSelection(data.next_problem);
  const focus = data.focus || {};
  get("automatic").hidden = !data.running || focus.mode !== "manual";
  if (!selecting) {
    if (nextProblem) selectionTicket = nextProblem.ticket;
    const result = focus.selection_result;
    if (selectionTicket && result?.ticket === selectionTicket) {
      get("selector-message").textContent = result.message;
      if (!nextProblem) selectionTicket = null;
    }
  }
  const root = focus.root || {};
  const goals = Array.isArray(focus.goals) ? focus.goals : [];
  const ids = new Set(goals);
  const history = (data.history || []).filter((entry) => ids.has(entry.id));
  const phases = (data.active || []).filter((entry) => ids.has(entry.id));
  const next = JSON.stringify([focus, data.running, data.status, data.model, history, phases]);
  if (rendered === next) return;
  rendered = next;
  const statuses = new Map(history.map((entry) => [entry.id, entry.status]));
  const pending = new Set(history.filter((entry) => entry.pending_pr).map((entry) => entry.id));
  const pullRequests = new Map(history.map((entry) => [entry.id, entry.pending_pr || entry.url])
    .filter(([, url]) => /^https:\/\/github\.com\/lefttosolve2\/open-math-agents\/pull\/\d+$/.test(url || "")));
  const active = new Map(phases.map((entry) => [entry.id, entry]));
  currentRoot = typeof root.id === "string" ? root.id : "";
  currentStep = root.selected_step || "";
  repeatTicket = focus.retry_ticket || null;
  get("session").textContent = data.focus
    ? [data.model, data.high ? "Razonamiento alto" : "", data.status].filter(Boolean).join(" · ")
    : "Inicia el bot con --enfoque para ver el trabajo del equipo.";
  get("root-title").textContent = root.title || "Esperando un problema";
  get("root-id").textContent = currentRoot;
  get("target-id").hidden = !currentRoot;
  get("problem-link").hidden = !currentRoot;
  get("problem-link").href = currentRoot ? problemUrl(currentRoot) : "/enfoque";
  get("field").textContent = root.specialty || "—";
  get("difficulty").textContent = Number.isInteger(root.difficulty) ? root.difficulty + "/100" : "—";
  get("missing").textContent = Number.isInteger(focus.missing) ? focus.missing : "—";
  get("selection-mode").textContent = focus.mode === "manual"
    ? (repeatTicket && data.running ? "Elegido por ti · reintentos activos" : "Elegido por ti")
    : focus.mode === "automatic" ? "Automática" : "—";
  const rootStatus = data.running ? focus.status : (currentRoot ? "Último problema" : null);
  tone(get("root-status"), rootStatus || "En espera", data.running && focus.goal ? "working" : "waiting");
  get("selected-step").hidden = !currentStep;
  const stepLink = get("selected-step-link");
  stepLink.textContent = currentStep;
  stepLink.href = currentStep ? problemUrl(currentStep) : "/enfoque";
  const manual = Boolean(currentRoot && data.running && focus.mode === "manual");
  const once = manual && !repeatTicket && rootStatus?.startsWith("En pausa");
  get("retry-actions").hidden = !manual || (!repeatTicket && !once);
  get("retry-step").hidden = !once;
  get("retry-step").textContent = currentStep ? "Reintentar este paso" : "Reintentar este problema";
  get("stop-retries").hidden = !repeatTicket;
  const countdown = get("retry-countdown");
  countdown.hidden = !manual || !Number.isFinite(focus.retry_at);
  countdown.dataset.until = focus.retry_at;
  get("branch").textContent = focus.branch || (currentRoot ? "Prueba directa del problema" : "La ruta se mostrará al asignar un problema.");
  const passed = goals.filter((id) => ["verificado", "enviado"].includes(statuses.get(id))).length;
  get("route-counter").textContent = passed + " de " + goals.length + " verificadas";
  get("route-progress").max = goals.length || 1;
  get("route-progress").value = passed;
  get("goals").replaceChildren(...goals.map((id) => {
    const row = element("li", "goal");
    const phase = active.get(id);
    const state = phase ? [phase.phase, "working"] : pending.has(id) ? ["PR abierto", "waiting"]
      : proofStates[statuses.get(id)] || ["En cola", "waiting"];
    const badge = chip(...state);
    const pr = pullRequests.get(id);
    if (pr && !phase && (pending.has(id) || statuses.get(id) === "enviado")) {
      const openPr = link("", pr, "pr-link");
      openPr.append(badge);
      row.append(link(id, problemUrl(id), "mono"), openPr);
    } else {
      row.append(link(id, problemUrl(id), "mono"), badge);
    }
    return row;
  }));
  renderMembers(focus, data.running);
  renderTimeline(focus, data.running ? active.get(focus.goal) : null);
  renderEvents(focus);
  updateTimers();
}

async function refresh() {
  try {
    const response = await fetch("/api/estado", { cache: "no-store", signal: AbortSignal.timeout(5000) });
    if (!response.ok) throw new Error("Estado no disponible");
    render(await response.json());
    tone(get("connection"), "Conectado", "good");
  } catch {
    tone(get("connection"), "Reconectando", "warn");
  } finally {
    setTimeout(refresh, 2000);
  }
}

get("copy").addEventListener("click", async () => {
  if (!currentRoot) return;
  try {
    await navigator.clipboard.writeText(currentRoot);
    get("copy-status").textContent = "ID copiado";
    get("copy").textContent = "Copiado";
    setTimeout(() => { get("copy").textContent = "Copiar ID"; }, 1500);
  } catch {
    get("copy-status").textContent = "Selecciona el ID y cópialo desde el panel.";
  }
});

get("problem-search").addEventListener("submit", async (event) => {
  event.preventDefault();
  if (selecting) return;
  const button = event.currentTarget.querySelector('button[type="submit"]');
  if (button.disabled) return;
  const query = get("problem-query").value.trim();
  button.disabled = true;
  get("selector-message").textContent = "Consultando el catálogo…";
  get("problem-results").replaceChildren();
  try {
    const result = await focusRequest("/api/enfoque/problemas?" + new URLSearchParams({ q: query }));
    renderSearch(result.items);
    get("selector-message").textContent = result.items.length ? "" : "Sin coincidencias abiertas dentro del límite.";
  } catch (error) {
    get("selector-message").textContent = error.message;
  } finally {
    button.disabled = false;
  }
});

get("pick-id").addEventListener("click", () => {
  const id = get("problem-query").value.trim();
  if (id) selectManual(id);
  else get("selector-message").textContent = "Pega un ID o enlace de Left to Solve.";
});

get("automatic").addEventListener("click", () => chooseProblem({ automatic: true }));
get("retry-step").addEventListener("click", () => chooseProblem({ id: currentStep || currentRoot, retry: "once" }));
get("stop-retries").addEventListener("click", () => {
  if (repeatTicket) chooseProblem({ stop_retries: repeatTicket });
});

get("clear-next").addEventListener("click", () => {
  if (nextProblem) chooseProblem({ ticket: nextProblem.ticket });
});

refresh();
setInterval(updateTimers, 1000);
