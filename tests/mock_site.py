#!/usr/bin/env python3
"""A stand-in for the site's queue (app/api/queue), its list of open pull requests (/api/pending?view=earliest) and its
ledger (/api/verdict), for testing tools/site_batch.sh. State in the directory $MOCK_SITE: live ("true"/"false"),
claim.json (the files of the next claim, served once), owed.json (the sweep's files), earliest.json; every request is
logged to requests.log, reports to reports.log, credit states to credits.log, ledger calls to verdicts.log (JSON lines)."""
import json, os, sys, urllib.parse
from http.server import BaseHTTPRequestHandler, HTTPServer

D = os.environ["MOCK_SITE"]
def read(name, default):
    try:
        with open(os.path.join(D, name), encoding="utf-8") as f: return f.read()
    except FileNotFoundError: return default
def log(name, obj):
    with open(os.path.join(D, name), "a", encoding="utf-8") as f: f.write(json.dumps(obj) + "\n")

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body):
        b = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b)))
        self.end_headers(); self.wfile.write(b)
    def do_GET(self):
        u = urllib.parse.urlparse(self.path); q = dict(urllib.parse.parse_qsl(u.query))
        log("requests.log", {"method": "GET", "path": u.path, "q": q})
        if u.path == "/api/queue": return self.send(200, {"live": read("live", "false").strip() == "true"})
        if u.path == "/api/pending" and q.get("view") == "earliest":
            return self.send(200, json.loads(read("earliest.json", '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}')))
        return self.send(404, {"error": "mock: unknown path"})
    def do_POST(self):
        u = urllib.parse.urlparse(self.path)
        n = int(self.headers.get("Content-Length") or 0)
        b = json.loads(self.rfile.read(n) or b"{}")
        log("requests.log", {"method": "POST", "path": u.path, "action": b.get("action"), "oidc": b.get("oidc")})
        if b.get("oidc") != "test-oidc": return self.send(401, {"error": "unauthorized"})
        if u.path == "/api/verdict":
            log("verdicts.log", {"receipt": b.get("receipt"), "mergeSha": b.get("mergeSha"), "status": b.get("status")})
            err = read("verdict_error", "").strip()   # the ledger's refusal, e.g. unknown_problem (409)
            if err: return self.send(409, {"error": err})
            return self.send(200, {"ok": True})
        if u.path != "/api/queue": return self.send(404, {"error": "mock: unknown path"})
        a = b.get("action")
        if a == "claim":
            files = json.loads(read("claim.json", "[]"))
            if os.path.exists(os.path.join(D, "claim.json")): os.rename(os.path.join(D, "claim.json"), os.path.join(D, "claim.served"))
            if files:
                with open(os.path.join(D, "held.json"), "w") as f: json.dump([x["seq"] for x in files], f)
            return self.send(200, {"live": True, "claim": b.get("claim"), "files": files})
        if a == "renew":   # "lapsed" in the state directory: the claim holds nothing any more
            held = [] if os.path.exists(os.path.join(D, "lapsed")) else json.loads(read("held.json", "[]"))
            return self.send(200, {"ok": True, "held": held})
        if a == "report":
            for r in b.get("results", []): log("reports.log", dict(r, claim=b.get("claim")))
            return self.send(200, {"ok": True, "results": [{"seq": r["seq"], "ok": True} for r in b.get("results", [])]})
        if a == "credit":
            for r in b.get("results", []): log("credits.log", r)
            return self.send(200, {"ok": True, "updated": len(b.get("results", []))})
        if a == "owed": return self.send(200, {"ok": True, "files": json.loads(read("owed.json", "[]"))})
        return self.send(400, {"error": "bad_request"})

HTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
