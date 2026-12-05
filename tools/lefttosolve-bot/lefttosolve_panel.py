"""Local monitor and controls for the bot."""
from contextlib import contextmanager
from dataclasses import asdict, dataclass
import fcntl
from functools import lru_cache
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import re
import threading
import time
from urllib.parse import parse_qs, urlsplit

MIN_PANEL_AGENTS = 10
MAX_PANEL_AGENTS = 100
MAX_DIFFICULTY = 100


@dataclass(frozen=True)
class WorkSelection:
    minimum: int
    maximum: int
    prefer_proofs: bool = False

    def __post_init__(self):
        if (type(self.minimum) is not int or type(self.maximum) is not int
                or not 1 <= self.minimum <= self.maximum <= MAX_DIFFICULTY):
            raise ValueError(f"Indica un rango válido entre 1 y {MAX_DIFFICULTY}. La mínima debe ser menor o igual que la máxima.")
        if type(self.prefer_proofs) is not bool:
            raise ValueError("Indica si quieres priorizar las pruebas.")

    def allows(self, difficulty):
        return type(difficulty) is int and self.minimum <= difficulty <= self.maximum


class Activity:
    def __init__(self, folder):
        self.folder = folder
        self.lock = threading.Lock()
        self.data = {}

    def save(self):
        path = self.folder / "activity.json"
        temporary = path.with_suffix(".tmp")
        temporary.write_text(json.dumps(self.data, ensure_ascii=False), encoding="utf-8")
        temporary.replace(path)

    @contextmanager
    def session(self, args):
        now = time.time()
        self.data = {
            "running": True, "started_at": now, "status": "Bot en marcha", "active": {},
            "model": args.model, "fast": args.modo_rapido, "high": args.razonamiento_alto,
            "accounts": len(args.codex_profiles), "capacity": len(args.codex_profiles) * args.parallel,
        }
        if getattr(args, "enfoque", False):
            self.data["focus"] = {"members": {}, "events": [], "ceiling": getattr(args, "max_difficulty", 60)}
            self.data["capacity"] = 1
        elif getattr(args, "action", None) == "ejecutar":
            selection = selected_work(self.folder) or WorkSelection(1, args.max_difficulty)
            self.data["work_selection"] = asdict(selection)
            if getattr(args, "reservar_al_verificar", False):
                control = account_control(args)
                self.data["account_control"] = control
                choice, agents = selected_accounts(self.folder, control)
                control.update(choice=choice, agents=agents, choices=account_distributions(self.data["accounts"], agents))
                self.data["capacity"] = agents
        self.save()
        try:
            yield
        except KeyboardInterrupt:
            self.data["status"] = "Detenido por el usuario"
            raise
        except Exception:
            self.data["status"] = "Ejecución detenida por un error"
            raise
        else:
            self.data["status"] = "Ejecución finalizada"
        finally:
            self.data.update(running=False, active={}, ended_at=time.time())
            self.save()

    @contextmanager
    def track(self, item, account, *, publishing=False):
        active = self.data.get("active")
        if active is None:
            yield
            return
        problem_id = item["id"]
        now = time.time()
        record = {
            "id": problem_id, "kind": item["kind"], "difficulty": item["difficulty"],
            "points": item.get("points"), "account": account, "time": now,
            "phase": "Comprobando PR pendientes", "phase_time": now, "publishing": publishing,
        }
        with self.lock:
            active[problem_id] = record
            self.save()
        try:
            yield
        finally:
            with self.lock:
                if active.get(problem_id) is record:
                    active.pop(problem_id)
                    self.save()

    def phase(self, problem_id, phase):
        with self.lock:
            item = self.data.get("active", {}).get(problem_id)
            if item is not None:
                item.update(phase=phase, phase_time=time.time())
                focus = self.data.get("focus")
                if focus is not None and focus.get("goal") == problem_id:
                    timeline = focus.setdefault("timeline", [])
                    if not timeline or timeline[-1]["phase"] != phase:
                        timeline.append({"phase": phase, "time": item["phase_time"]})
                        del timeline[:-24]
                self.save()

    def publication_phase(self, phase):
        with self.lock:
            publishing = [item for item in self.data.get("active", {}).values() if item.get("publishing")]
            if publishing:
                now = time.time()
                for item in publishing:
                    item.update(phase=phase, phase_time=now)
                self.save()

    def account_allocation(self, choice, agents, paused, *, worker_cap=None):
        with self.lock:
            control = self.data["account_control"]
            choices = account_distributions(self.data["accounts"], agents)
            capacity = sum(limit for account, limit in enumerate(choices[choice], 1) if account not in paused)
            if worker_cap is not None:
                capacity = min(capacity, worker_cap)
            if ((control["choice"], control["agents"], control["paused"], self.data["capacity"])
                    == (choice, agents, paused, capacity)):
                return
            previous = control.copy()
            previous_capacity = self.data["capacity"]
            control.update(choice=choice, agents=agents, paused=paused, choices=choices)
            self.data["capacity"] = capacity
            try:
                self.save()
            except OSError:
                control.update(previous)
                self.data["capacity"] = previous_capacity
                raise

    def focus_update(self, **changes):
        with self.lock:
            focus = self.data.get("focus")
            if focus is not None:
                focus.update(changes)
                self.save()

    def work_selection(self, selection, waiting):
        status = "Sin objetivos en el rango elegido · esperando cambios" if waiting else "Bot en marcha"
        changes = {"work_selection": asdict(selection), "status": status}
        with self.lock:
            if all(self.data.get(key) == value for key, value in changes.items()):
                return
            previous = {key: self.data[key] for key in changes}
            self.data.update(changes)
            try:
                self.save()
            except OSError:
                self.data.update(previous)
                raise

    def focus_member(self, name, phase, **details):
        with self.lock:
            focus = self.data.get("focus")
            if focus is not None:
                member = focus["members"].setdefault(name, {})
                if phase == "activo":
                    member.update(started_at=time.time(), ended_at=None)
                elif member.get("phase") == "activo":
                    member["ended_at"] = time.time()
                member.update(phase=phase, **details)
                self.save()

    def focus_reset_members(self):
        with self.lock:
            focus = self.data.get("focus")
            if focus is not None:
                for member in focus["members"].values():
                    member.update(phase="en-espera", account=None, started_at=None, ended_at=None)
                focus["timeline"] = []
                self.save()

    def focus_event(self, role, text, *, goal=None):
        with self.lock:
            focus = self.data.get("focus")
            if focus is not None:
                focus["events"].append({"role": role, "text": text, "goal": goal, "time": time.time()})
                del focus["events"][:-60]
                self.save()


def read_state(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return {}


def account_distributions(accounts, agents):
    if accounts == 1:
        return {"cuenta-1": [agents]}
    half = agents // 2
    return {"repartir": [agents - half, half], "cuenta-1": [agents, 0], "cuenta-2": [0, agents]}


def account_control(args):
    profiles = [str(profile) if profile is not None else None for profile in args.codex_profiles]
    profile_key = hashlib.sha256(json.dumps(profiles).encode()).hexdigest()
    agents = args.parallel * len(profiles)
    return {
        "profile_key": profile_key, "choices": account_distributions(len(profiles), agents),
        "initial": "repartir" if len(profiles) == 2 else "cuenta-1", "initial_agents": agents,
        "min_agents": MIN_PANEL_AGENTS, "max_agents": MAX_PANEL_AGENTS, "paused": [],
    }


def selected_accounts(folder, control):
    initial = control["initial"], control["initial_agents"]
    try:
        saved = read_state(folder / "cuentas-codex.json")
    except (OSError, ValueError):
        return initial
    if not isinstance(saved, dict):
        return initial
    choice = saved.get("choice")
    agents = saved.get("agents", MIN_PANEL_AGENTS)
    if (saved.get("profile_key") == control["profile_key"] and isinstance(choice, str) and choice in control["choices"]
            and type(agents) is int and MIN_PANEL_AGENTS <= agents <= MAX_PANEL_AGENTS):
        return choice, agents
    return initial


def save_account_selection(folder, data):
    if set(data) != {"session", "choice", "agents"} or not isinstance(data["choice"], str):
        raise ValueError("Elige una distribución de cuentas válida.")
    agents = data["agents"]
    if type(agents) is not int or not MIN_PANEL_AGENTS <= agents <= MAX_PANEL_AGENTS:
        raise ValueError(f"Indica un número entero de agentes entre {MIN_PANEL_AGENTS} y {MAX_PANEL_AGENTS}.")
    with (folder / "cuentas-codex.lock").open("a", encoding="utf-8") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        activity = read_state(folder / "activity.json")
        control = activity.get("account_control")
        if (not control or "max_agents" not in control or not activity.get("running") or not bot_has_lock(folder / "lock")
                or data["session"] != activity.get("started_at")):
            raise RuntimeError("La sesión cambió. Abre el monitor del bot actualizado y vuelve a elegir.")
        choice = data["choice"]
        if choice not in control["choices"]:
            raise ValueError("Esa distribución no está disponible para los perfiles de esta ejecución.")
        limits = account_distributions(activity["accounts"], agents)[choice]
        if not any(limit and account not in control["paused"] for account, limit in enumerate(limits, 1)):
            raise ValueError("Las cuentas elegidas están pausadas por un error de Codex.")
        path = folder / "cuentas-codex.json"
        temporary = path.with_suffix(".tmp")
        selection = {"choice": choice, "agents": agents}
        temporary.write_text(json.dumps({"profile_key": control["profile_key"], **selection}) + "\n", encoding="utf-8")
        temporary.replace(path)
        return selection


def selected_work(folder):
    try:
        return WorkSelection(**read_state(folder / "seleccion-tareas.json"))
    except (OSError, TypeError, ValueError):
        return None


def save_work_selection(folder, data):
    if set(data) != {"session", "minimum", "maximum", "prefer_proofs"}:
        raise ValueError("Indica el rango de dificultad y la prioridad de pruebas.")
    selection = WorkSelection(data["minimum"], data["maximum"], data["prefer_proofs"])
    with (folder / "seleccion-tareas.lock").open("a", encoding="utf-8") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        activity = read_state(folder / "activity.json")
        if ("work_selection" not in activity or not activity.get("running") or not bot_has_lock(folder / "lock")
                or data["session"] != activity.get("started_at")):
            raise RuntimeError("La sesión cambió. Abre el monitor del bot actualizado y vuelve a elegir.")
        path = folder / "seleccion-tareas.json"
        temporary = path.with_suffix(".tmp")
        saved = asdict(selection)
        temporary.write_text(json.dumps(saved) + "\n", encoding="utf-8")
        temporary.replace(path)
        return saved


def focus_selection(folder):
    selection = read_state(folder / "enfoque-siguiente.json")
    return selection if isinstance(selection, dict) and isinstance(selection.get("ticket"), str) else None


def save_focus_selection(folder, problem=None, *, only_if_empty=False, stop_retries=None):
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / "enfoque-siguiente.json"
    with (folder / "enfoque-seleccion.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if only_if_empty and (current := focus_selection(folder)):
            return current
        selection = {"ticket": str(time.time_ns())}
        if stop_retries is not None:
            selection.update(mode="stop-retries", stop_retries=stop_retries)
        elif problem is None:
            selection["mode"] = "automatic"
        else:
            selection.update(id=problem["id"], title=problem.get("title") or problem["id"], difficulty=problem.get("difficulty"))
            if problem.get("retry") in ("once", "repeat"):
                selection["retry"] = problem["retry"]
        temporary = path.with_suffix(".tmp")
        temporary.write_text(json.dumps(selection, ensure_ascii=False), encoding="utf-8")
        temporary.replace(path)
        return selection


def clear_focus_selection(folder, ticket):
    with (folder / "enfoque-seleccion.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        current = focus_selection(folder)
        if current and current["ticket"] == ticket:
            (folder / "enfoque-siguiente.json").unlink()
            return True
        return False


def bot_has_lock(path):
    try:
        with path.open("rb") as lock:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    except FileNotFoundError:
        pass
    return False


@lru_cache(maxsize=1024)
def legacy_file_path(file, modified):
    try:
        source = file.read_text(encoding="utf-8")
    except (OSError, UnicodeError):
        return None
    problem_id = file.stem
    stem = re.sub(r"[^A-Za-z0-9]", "_", problem_id)
    reduction = r"OMA\.R_" + re.escape(stem) + r"_R([1-9][0-9]?)"
    namespaces = re.findall(rf"^\s*namespace\s+{reduction}\s*$", source, re.M)
    if len(namespaces) == 1 and re.search(r"^\s*theorem\s+main\s*:", source, re.M):
        return f"reductions/{problem_id}.R{namespaces[0]}.lean"
    if not namespaces and re.search(r"^\s*theorem\s+OMA\.(?:solution|disproof)\s*:", source, re.M):
        return f"proofs/{problem_id}.lean"
    return None


def submission_file_path(folder, entry):
    problem_id = entry.get("id")
    if not isinstance(problem_id, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.'-]{0,239}", problem_id):
        return None
    proof = f"proofs/{problem_id}.lean"
    reduction = rf"reductions/{re.escape(problem_id)}\.R[1-9][0-9]?\.lean"
    for path in (entry.get("submission_path"), entry.get("artifact")):
        if isinstance(path, str) and (path == proof or re.fullmatch(reduction, path)):
            return path
    if entry.get("status") not in ("verificado", "enviado") and not entry.get("proof"):
        return None
    file = folder / "verified" / f"{problem_id}.lean"
    try:
        modified = file.stat().st_mtime_ns
    except OSError:
        return None
    return legacy_file_path(file, modified)


def snapshot(folder):
    activity = read_state(folder / "activity.json")
    history = read_state(folder / "state.json")
    if activity.get("running") and not bot_has_lock(folder / "lock"):
        activity.update(running=False, active={}, status="El bot ya no está activo")
    if control := activity.get("account_control"):
        control.pop("profile_key", None)
    fields = (
        "id", "kind", "difficulty", "points", "account", "time", "updated_at",
        "status", "reason", "summary", "source", "url", "pending_pr", "desk_note", "artifact", "channel",
    )
    activity["active"] = list(activity.get("active", {}).values())
    activity["history"] = []
    for entry in history.values():
        row = {field: entry[field] for field in fields if field in entry}
        if entry.get("status") == "verificado" and isinstance(entry.get("dispatch"), dict):
            row["queued"] = True
        if path := submission_file_path(folder, entry):
            row["submission_path"] = path
        activity["history"].append(row)
    activity["next_problem"] = focus_selection(folder)
    return activity


def handler_for(folder, *, focus=False, search_problems=None, validate_problem_id=None):
    assets = Path(__file__).with_name("panel")
    focus_assets = Path(__file__).with_name("panel-enfoque")
    focus_home = ("text/html; charset=utf-8", focus_assets / "index.html")
    routes = {
        "/": focus_home if focus else ("text/html; charset=utf-8", assets / "index.html"),
        "/monitor": ("text/html; charset=utf-8", assets / "index.html"),
        "/panel.css": ("text/css; charset=utf-8", assets / "panel.css"),
        "/panel.js": ("text/javascript; charset=utf-8", assets / "panel.js"),
        "/enfoque": focus_home,
        "/enfoque.css": ("text/css; charset=utf-8", focus_assets / "enfoque.css"),
        "/enfoque.js": ("text/javascript; charset=utf-8", focus_assets / "enfoque.js"),
    }

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, format, *args):
            pass

        def local_host(self):
            local_hosts = {"localhost", "127.0.0.1"}
            local_hosts.update(f"{host}:{self.server.server_port}" for host in tuple(local_hosts))
            return self.headers.get("Host") in local_hosts

        def send_json(self, status, value):
            self.send_content(status, "application/json; charset=utf-8", json.dumps(value, ensure_ascii=False).encode("utf-8"))

        def focus_ceiling(self):
            info = read_state(folder / "activity.json")
            if info.get("running") and bot_has_lock(folder / "lock"):
                return (info.get("focus") or {}).get("ceiling", 60)
            return 60

        def do_GET(self):
            if not self.local_host():
                self.send_error(403)
                return
            request = urlsplit(self.path)
            path = request.path
            if path == "/api/estado":
                try:
                    state = snapshot(folder)
                except (OSError, ValueError):
                    self.send_error(503, "No se puede leer el estado del bot")
                else:
                    self.send_json(200, state)
            elif path == "/api/enfoque/problemas" and search_problems:
                query = parse_qs(request.query).get("q", [""])[0].strip()
                if len(query) > 240:
                    self.send_json(400, {"error": "La búsqueda admite hasta 240 caracteres."})
                    return
                try:
                    problems = search_problems(query, self.focus_ceiling())
                except (OSError, ValueError) as error:
                    self.send_json(503, {"error": str(error)})
                else:
                    self.send_json(200, {"items": problems})
            elif path in routes:
                mime, asset = routes[path]
                self.send_content(200, mime, asset.read_bytes())
            else:
                self.send_error(404)

        def do_POST(self):
            controls = {"/api/cuentas-codex": save_account_selection, "/api/seleccion-tareas": save_work_selection}
            if self.path != "/api/enfoque/seleccion" and self.path not in controls:
                self.send_error(501, "Operación POST no disponible")
                return
            origin = self.headers.get("Origin")
            if not self.local_host() or origin != f"http://{self.headers['Host']}":
                address = f"http://localhost:{self.server.server_port}"
                self.send_json(403, {"error": f"Abre el panel directamente en {address} para cambiar la selección."})
                return
            if self.path == "/api/enfoque/seleccion" and validate_problem_id is None:
                self.send_json(501, {"error": "Reinicia el servidor local con el comando panel-enfoque actualizado."})
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
                if self.headers.get_content_type() != "application/json" or not 1 <= length <= 2048:
                    raise ValueError
                data = json.loads(self.rfile.read(length))
                if not isinstance(data, dict):
                    raise ValueError
            except (OSError, ValueError):
                self.send_json(400, {"error": "La solicitud de selección no es válida."})
                return
            if save_control := controls.get(self.path):
                try:
                    selection = save_control(folder, data)
                except RuntimeError as error:
                    self.send_json(409, {"error": str(error)})
                except ValueError as error:
                    self.send_json(400, {"error": str(error)})
                except OSError:
                    self.send_json(503, {"error": "No se pudo guardar la configuración."})
                else:
                    self.send_json(200, selection)
                return
            try:
                if set(data) == {"ticket"} and isinstance(data["ticket"], str):
                    if not clear_focus_selection(folder, data["ticket"]):
                        self.send_json(409, {"error": "La selección ya cambió o el bot la tomó."})
                        return
                    selection = None
                elif set(data) in ({"id"}, {"id", "retry"}) and isinstance(data["id"], str):
                    if "retry" in data and data["retry"] not in ("once", "repeat"):
                        raise ValueError("La opción de reintento no es válida.")
                    problem_id = validate_problem_id(data["id"].strip())
                    selection = save_focus_selection(folder, {"id": problem_id, "retry": data.get("retry")})
                elif set(data) == {"stop_retries"} and isinstance(data["stop_retries"], str):
                    selection = save_focus_selection(folder, stop_retries=data["stop_retries"])
                elif data == {"automatic": True} and data["automatic"] is True:
                    selection = save_focus_selection(folder)
                else:
                    raise ValueError("Indica el ID de un problema principal.")
            except OSError as error:
                self.send_json(503, {"error": str(error)})
            except ValueError as error:
                self.send_json(400, {"error": str(error)})
            else:
                self.send_json(200, {"next_problem": selection})

        def send_content(self, status, mime, body):
            self.send_response(status)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            self.send_header("Referrer-Policy", "no-referrer")
            self.send_header(
                "Content-Security-Policy",
                "default-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
            )
            self.end_headers()
            self.wfile.write(body)

    return Handler


def serve_panel(folder, port, *, focus=False, search_problems=None, validate_problem_id=None):
    handler = handler_for(folder, focus=focus, search_problems=search_problems, validate_problem_id=validate_problem_id)
    with ThreadingHTTPServer(("127.0.0.1", port), handler) as server:
        print(f"Panel local: http://localhost:{port} · Ctrl+C para cerrar.", flush=True)
        server.serve_forever()
