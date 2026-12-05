"use strict";

const elements = Object.fromEntries([
  "connection", "session-info", "active-count", "capacity-note", "verified-count",
  "submitted-count", "skipped-count", "account-note", "active-items", "history-items",
  "account-controls", "account-agents", "account-choice", "account-apply", "account-message",
  "work-controls", "work-minimum", "work-maximum", "work-prefer-proofs", "work-apply", "work-message",
  "search", "status-filter", "type-filter", "history-footer", "history-count", "more",
].map(id => [id, document.getElementById(id)]));

const outcomes = {
  enviado: ["PR enviado", "submitted"],
  verificado: ["Verificado", "verified"],
  omitido: ["Omitido", "skipped"],
  intentado: ["Intentado", "neutral"],
  "pr-pendiente": ["PR abierto", "skipped"],
};
const receiptUrl = /^https:\/\/lefttosolve\.com\/(?:r\/\d+|api\/submissions\/[0-9a-f]{24})$/;
const dateFormat = new Intl.DateTimeFormat("es-PE", { dateStyle: "medium", timeStyle: "short" });
const pageSize = 30;
let limit = pageSize;
let history = [];
let signature = "";
let accountSession = null;
let accountOptions = "";
let accountRequest = null;
let accountEditing = false;
let workSession = null;
let workEditing = false;
let workRequest = null;

const accountLabels = {
  repartir: "Mitad por cuenta",
  "cuenta-1": "Todos con Cuenta 1",
  "cuenta-2": "Todos con Cuenta 2",
};

function element(tag, className, text) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  if (text !== undefined) node.textContent = text;
  return node;
}

function connection(state, label) {
  const node = elements.connection;
  node.dataset.state = state;
  if (node.textContent !== label) node.textContent = label;
}

function link(url, label, className, host) {
  try {
    const parsed = new URL(url);
    if (!["http:", "https:"].includes(parsed.protocol) || parsed.username || parsed.password) return null;
    if (host && parsed.hostname !== host) return null;
    const node = element("a", className, label);
    node.href = parsed.href;
    node.target = "_blank";
    node.rel = "noopener noreferrer";
    return node;
  } catch {
    return null;
  }
}

function submissionPath(item) {
  const path = item.submission_path ?? item.artifact;
  return typeof path === "string" ? path : "";
}

function submissionType(item) {
  const path = submissionPath(item);
  if (path.startsWith("reductions/")) return "reduction";
  if (path.startsWith("proofs/")) return "proof";
  return "";
}

function problemCell(item, submission) {
  const cell = element("td", "problem-cell");
  const url = "https://lefttosolve.com/p/" + encodeURIComponent(item.id);
  cell.append(link(url, item.id, "problem"));
  const metadata = [];
  const type = submission ? submissionType(submission) : "";
  if (type) metadata.push(type === "reduction" ? "Reducción" : "Prueba");
  else if (submission && ["verificado", "enviado"].includes(submission.status)) metadata.push("Tipo por confirmar");
  if (item.kind === "step") metadata.push("Paso de reducción");
  if (Number.isFinite(item.difficulty)) metadata.push(item.difficulty + "/100");
  if (Number.isFinite(item.points)) metadata.push(item.points + " pt");
  if (metadata.length) cell.append(element("span", "meta", metadata.join(" · ")));
  return cell;
}

function pill(label, tone) {
  const node = element("span", "pill", label);
  node.dataset.tone = tone;
  return node;
}

function emptyRow(message, columns) {
  const row = element("tr");
  const cell = element("td", "empty-cell", message);
  cell.colSpan = columns;
  row.append(cell);
  return row;
}

function phaseTone(phase) {
  if (phase.startsWith("Codex") || phase.startsWith("Lean está")) return "running";
  if (phase.includes("cola") || phase.startsWith("Esperando")) return "queued";
  if (phase.includes("GitHub")) return "submitted";
  return "neutral";
}

function renderActive(items, running, recorded) {
  if (!items.length) {
    elements["active-items"].replaceChildren(emptyRow(
      running ? "El bot está preparando los siguientes objetivos." : "No hay problemas en curso.", 4,
    ));
    return;
  }

  const rows = items.map(item => {
    const row = element("tr");
    const phase = element("td", "phase-cell");
    phase.append(pill(item.phase, phaseTone(item.phase)));
    const time = element("td", "nowrap");
    time.dataset.timer = String(item.time);
    const previous = item.publishing ? recorded.get(item.id) : null;
    row.append(problemCell(item, previous), phase,
      element("td", "nowrap", "Cuenta " + item.account), time);
    return row;
  });
  elements["active-items"].replaceChildren(...rows);
  updateTimers();
}

function updateTimers() {
  const now = Date.now() / 1000;
  for (const node of elements["active-items"].querySelectorAll("[data-timer]")) {
    const seconds = Math.max(0, Math.floor(now - Number(node.dataset.timer)));
    const minutes = Math.floor(seconds / 60);
    node.textContent = minutes ? minutes + " min " + (seconds % 60) + " s" : seconds + " s";
  }
}

function detailsFor(item) {
  const reference = link(item.source, "Fuente publicada");
  const path = submissionPath(item);
  if (!item.reason && !item.summary && !reference && !item.desk_note && !path) return null;
  const details = element("details");
  details.dataset.problem = item.id;
  const content = element("div", "details-content");
  if (path) content.append(element("p", "", path));
  if (item.reason) content.append(element("p", "", item.reason));
  if (item.summary && item.summary !== item.reason) content.append(element("p", "", item.summary));
  if (reference) content.append(reference);
  if (item.desk_note?.status === "enviada") {
    const label = item.desk_note.id ? "Nota #" + item.desk_note.id + " en Left to Solve" : "Nota enviada a Left to Solve";
    content.append(link("https://lefttosolve.com/p/" + encodeURIComponent(item.id), label));
  } else if (item.desk_note?.status === "sin-confirmar") {
    content.append(element("p", "", "Left to Solve no confirmó la nota. Los avances quedaron guardados localmente."));
  }
  details.append(element("summary", "", "Ver detalle"), content);
  return details;
}

function renderHistory() {
  const query = elements.search.value.trim().toLowerCase();
  const status = elements["status-filter"].value;
  const type = elements["type-filter"].value;
  const matching = history.filter(item => {
    const matchesStatus = status === "en-cola" ? item.queued
      : status === "pr-pendiente" ? Boolean(item.pending_pr) : item.status === status;
    const matchesQuery = !query || item.id.toLowerCase().includes(query) || submissionPath(item).toLowerCase().includes(query);
    return matchesQuery && (!status || matchesStatus)
      && (!type || submissionType(item) === type);
  });
  const opened = new Set(
    Array.from(elements["history-items"].querySelectorAll("details[open]"), node => node.dataset.problem),
  );
  const rows = matching.slice(0, limit).map(item => {
    const row = element("tr");
    const result = element("td");
    const receipt = receiptUrl.test(item.url || "")
      ? link(item.url, "Ver recibo en Left to Solve", "pr-link", "lefttosolve.com") : null;
    const direct = item.channel === "site" || receipt !== null;
    let outcome = item.status === "pr-pendiente" ? "" : item.status;
    if (item.pending_pr) outcome = "pr-pendiente";
    const [label, tone] = outcomes[outcome] || ["Registrado", "neutral"];
    if (item.queued) {
      result.append(pill("En cola de envío", "neutral"));
    } else if (direct && outcome === "enviado") {
      result.append(pill("Recibido por API", "submitted"));
    } else {
      result.append(pill(label, tone));
    }
    const submissionLink = receipt || link(item.pending_pr || item.url, "Ver PR en GitHub", "pr-link", "github.com");
    if (submissionLink) result.append(submissionLink);
    const details = detailsFor(item);
    if (details) {
      details.open = opened.has(item.id);
      result.append(details);
    }
    const timestamp = item.updated_at || item.time;
    const date = Number.isFinite(timestamp) ? dateFormat.format(timestamp * 1000) : "–";
    row.append(problemCell(item, item), result, element("td", "nowrap", date));
    return row;
  });
  elements["history-items"].replaceChildren(...(rows.length ? rows : [
    emptyRow(history.length ? "No hay resultados para este filtro." : "Los intentos registrados aparecerán aquí.", 3),
  ]));
  elements["history-footer"].hidden = matching.length === 0;
  elements["history-count"].textContent = rows.length + " de " + matching.length;
  elements.more.hidden = matching.length <= limit;
}

function renderAccounts(data, solving) {
  const control = data.account_control;
  const selector = elements["account-choice"];
  const agents = elements["account-agents"];
  const session = data.running && control?.max_agents ? data.started_at : null;
  elements["account-controls"].hidden = session === null;
  if (accountSession !== session) {
    accountSession = session;
    accountRequest = null;
    accountEditing = false;
    elements["account-message"].textContent = "";
  }
  if (session !== null) {
    agents.min = control.min_agents;
    agents.max = control.max_agents;
    const optionKey = JSON.stringify([control.choices, control.paused]);
    if (optionKey !== accountOptions) {
      const current = selector.value;
      selector.replaceChildren(...Object.entries(control.choices).map(([choice, limits]) => {
        const option = element("option", "", accountLabels[choice]);
        option.value = choice;
        option.disabled = !limits.some((limit, index) => limit && !control.paused.includes(index + 1));
        return option;
      }));
      if (accountEditing && Object.hasOwn(control.choices, current)) selector.value = current;
      accountOptions = optionKey;
    }
    if (!accountEditing) {
      selector.value = control.choice;
      agents.value = Math.max(control.min_agents, control.agents);
    }
    setAccountControlsDisabled(Boolean(accountRequest));
  }
  const limits = control?.choices[control.choice];
  elements["account-note"].textContent = Array.from({ length: data.accounts || 0 }, (_, index) => {
    const account = index + 1;
    const count = solving.filter(item => item.account === account).length;
    const name = "Cuenta " + account + " · ";
    if (control?.paused.includes(account)) return name + "pausada";
    if (!limits) return name + count;
    if (limits[index]) return name + count + "/" + limits[index];
    return name + (count ? count + " terminando" : "sin asignaciones");
  }).join("  /  ");
}

function setAccountControlsDisabled(disabled) {
  for (const id of ["account-agents", "account-choice", "account-apply"]) elements[id].disabled = disabled;
}

async function changeAccounts(event) {
  event.preventDefault();
  if (accountSession === null || accountRequest) return;
  const request = {
    session: accountSession, choice: elements["account-choice"].value,
    agents: elements["account-agents"].valueAsNumber,
  };
  accountRequest = request;
  accountEditing = true;
  setAccountControlsDisabled(true);
  const message = elements["account-message"];
  message.textContent = "Aplicando la configuración…";
  try {
    const response = await fetch("/api/cuentas-codex", {
      method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify(request), signal: AbortSignal.timeout(6000),
    });
    if (!response.ok) {
      const result = await response.json().catch(() => ({}));
      throw new Error(result.error || "El panel no pudo guardar la distribución.");
    }
    if (accountRequest === request) {
      accountEditing = false;
      message.textContent = "Configuración guardada para los próximos intentos.";
    }
  } catch (error) {
    if (accountRequest === request) message.textContent = error.message || "El panel no pudo guardar la configuración.";
  } finally {
    if (accountRequest === request) {
      accountRequest = null;
      setAccountControlsDisabled(false);
    }
  }
}

function renderWorkSelection(data) {
  const selection = data.work_selection;
  const session = data.running && selection ? data.started_at : null;
  elements["work-controls"].hidden = session === null;
  if (workSession !== session) {
    workSession = session;
    workEditing = false;
    workRequest = null;
    elements["work-maximum"].setCustomValidity("");
    elements["work-message"].textContent = "";
    disableWorkControls(false);
  }
  if (session !== null && !workEditing) {
    elements["work-minimum"].value = selection.minimum;
    elements["work-maximum"].value = selection.maximum;
    elements["work-prefer-proofs"].checked = selection.prefer_proofs;
  }
}

function disableWorkControls(disabled) {
  for (const id of ["work-minimum", "work-maximum", "work-prefer-proofs", "work-apply"]) {
    elements[id].disabled = disabled;
  }
}

async function changeWorkSelection(event) {
  event.preventDefault();
  if (workSession === null || workRequest) return;
  const maximum = elements["work-maximum"];
  const request = {
    session: workSession, minimum: elements["work-minimum"].valueAsNumber,
    maximum: maximum.valueAsNumber, prefer_proofs: elements["work-prefer-proofs"].checked,
  };
  if (request.minimum > request.maximum) {
    maximum.setCustomValidity("La dificultad máxima debe ser igual o mayor que la mínima.");
    maximum.reportValidity();
    return;
  }
  workRequest = request;
  workEditing = true;
  disableWorkControls(true);
  const message = elements["work-message"];
  message.textContent = "Guardando la selección…";
  try {
    const response = await fetch("/api/seleccion-tareas", {
      method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify(request), signal: AbortSignal.timeout(6000),
    });
    if (!response.ok) {
      const result = await response.json().catch(() => ({}));
      throw new Error(result.error || "El panel no pudo guardar la selección.");
    }
    if (workRequest === request) {
      workEditing = false;
      message.textContent = "Selección guardada para los próximos intentos.";
    }
  } catch (error) {
    if (workRequest === request) message.textContent = error.message;
  } finally {
    if (workRequest === request) {
      workRequest = null;
      disableWorkControls(false);
    }
  }
}

function render(data) {
  const active = data.active;
  const solving = active.filter(item => !item.publishing);
  const activeIds = new Set(active.map(item => item.id));
  history = data.history.filter(item => !activeIds.has(item.id)).sort(
    (a, b) => (b.updated_at || b.time || 0) - (a.updated_at || a.time || 0),
  );
  const session = [data.model, data.high ? "Razonamiento alto" : "", data.fast ? "Modo rápido" : ""].filter(Boolean);
  elements["session-info"].textContent = session.join(" · ") || "Esperando datos de la ejecución local.";
  elements["active-count"].textContent = solving.length;
  const configured = data.account_control?.agents;
  elements["capacity-note"].textContent = data.capacity < configured
    ? data.capacity + " disponibles de " + configured + " solicitados"
    : data.capacity ? "De " + data.capacity + " objetivos simultáneos" : "Objetivos simultáneos";
  elements["verified-count"].textContent = data.history.filter(item => ["verificado", "enviado"].includes(item.status)).length;
  elements["submitted-count"].textContent = data.history.filter(item => item.status === "enviado").length;
  elements["skipped-count"].textContent = data.history.filter(item => item.status === "omitido").length;
  renderAccounts(data, solving);
  renderWorkSelection(data);
  renderActive(active, data.running, new Map(data.history.map(item => [item.id, item])));
  renderHistory();
}

async function refresh() {
  try {
    const response = await fetch("/api/estado", { cache: "no-store", signal: AbortSignal.timeout(6000) });
    if (!response.ok) throw new Error("Estado no disponible");
    const data = await response.json();
    connection(data.running ? "running" : "idle", data.status || "Esperando al bot");
    const next = JSON.stringify(data);
    if (next !== signature) {
      render(data);
      signature = next;
    }
  } catch {
    connection("error", "Reconectando al panel");
  } finally {
    window.setTimeout(refresh, 3000);
  }
}

for (const key of ["search", "status-filter", "type-filter"]) {
  elements[key].addEventListener(key === "search" ? "input" : "change", () => {
    limit = pageSize;
    renderHistory();
  });
}
elements.more.addEventListener("click", () => {
  limit += pageSize;
  renderHistory();
});
elements["account-controls"].addEventListener("input", () => { accountEditing = true; });
elements["account-controls"].addEventListener("submit", changeAccounts);
elements["work-controls"].addEventListener("input", () => {
  workEditing = true;
  elements["work-maximum"].setCustomValidity("");
});
elements["work-controls"].addEventListener("submit", changeWorkSelection);
window.setInterval(updateTimers, 1000);
refresh();
