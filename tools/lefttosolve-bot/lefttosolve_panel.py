"""Read-only local monitor for the bot's progress and journal."""
from contextlib import contextmanager
import fcntl
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import threading
import time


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
                self.save()


def read_state(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError:
        return {}


def bot_has_lock(path):
    try:
        with path.open("rb") as lock:
            fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    except FileNotFoundError:
        pass
    return False


def snapshot(folder):
    activity = read_state(folder / "activity.json")
    history = read_state(folder / "state.json")
    if activity.get("running") and not bot_has_lock(folder / "lock"):
        activity.update(running=False, active={}, status="El bot ya no está activo")
    fields = (
        "id", "kind", "difficulty", "points", "account", "time", "updated_at",
        "status", "reason", "summary", "source", "url",
    )
    activity["active"] = list(activity.get("active", {}).values())
    activity["history"] = [
        {field: entry[field] for field in fields if field in entry}
        for entry in history.values()
    ]
    return activity


def handler_for(folder):
    assets = Path(__file__).with_name("panel")
    routes = {
        "/": ("text/html; charset=utf-8", assets / "index.html"),
        "/panel.css": ("text/css; charset=utf-8", assets / "panel.css"),
        "/panel.js": ("text/javascript; charset=utf-8", assets / "panel.js"),
    }

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, format, *args):
            pass

        def do_GET(self):
            local_hosts = {"localhost", "127.0.0.1"}
            local_hosts.update(f"{host}:{self.server.server_port}" for host in tuple(local_hosts))
            if self.headers.get("Host") not in local_hosts:
                self.send_error(403)
                return
            path = self.path.split("?", 1)[0]
            if path == "/api/estado":
                mime = "application/json; charset=utf-8"
                try:
                    body = json.dumps(snapshot(folder), ensure_ascii=False).encode("utf-8")
                except (OSError, ValueError):
                    self.send_error(503, "No se puede leer el estado del bot")
                    return
            elif path in routes:
                mime, asset = routes[path]
                body = asset.read_bytes()
            else:
                self.send_error(404)
                return
            self.send_response(200)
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


def serve_panel(folder, port):
    with ThreadingHTTPServer(("127.0.0.1", port), handler_for(folder)) as server:
        print(f"Panel local: http://localhost:{port} · Ctrl+C para cerrar.", flush=True)
        server.serve_forever()
