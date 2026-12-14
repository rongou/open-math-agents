#!/usr/bin/env python3
"""A stand-in for the site's queue (app/api/queue), its list of open pull requests (/api/pending?view=earliest) and its
ledger (/api/verdict), for testing tools/site_batch.sh. State in the directory $MOCK_SITE: live ("true"/"false"),
main.json and main_files.json (the index of main: its record and the files on main; main_state and main_sync as
lib/submitstore.ts keeps them, main_state listing the proofs of unknown normLen as unknownLens, main_sync calls logged to
main_sync.log and their bodies to main_sync.bodies; main_state_error: main_state answers 503; main_drop_answer: the chunk
of that seq is applied and answered 500, once; main_state_delay: main_state answers after that many seconds; GET /oidc:
a token endpoint, token_slow "<n> <seconds>": the calls after the first n answered that late), claim.json (the files of
the next claim, served once), notrecorded (receipt numbers a report answers ok: false for, once), omitrows (receipt
numbers a report's answer leaves out of its results, not recorded, once), renewslow (seconds the next renewal takes,
once; this server answers one request at a time), renew503 ("<from> <to>", epoch seconds: renewals then answer 503,
logged to renew503.log), report_releases (a report drops the receipts it recorded from the claim's held), report503 (the next <n> reports, the
file's number, empty: 1, answer 503 and record nothing), nonolocal (a claim's noLocal is not echoed: an older site), claim_local.json (the files of the next claim with needsLocalOnly, served once; nolocalonly: an older site, ignored), owed.json (the sweep's files), earliest.json; every request is logged
to requests.log, reports to reports.log, credit states to credits.log, ledger calls to verdicts.log (JSON lines)."""
import json, os, sys, time, urllib.parse
from http.server import BaseHTTPRequestHandler, HTTPServer

D = os.environ["MOCK_SITE"]
def read(name, default):
    try:
        with open(os.path.join(D, name), encoding="utf-8") as f: return f.read()
    except FileNotFoundError: return default
def log(name, obj):
    with open(os.path.join(D, name), "a", encoding="utf-8") as f: f.write(json.dumps(obj) + "\n")

def iso(t): return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))
def iso_epoch(s):
    import calendar
    return calendar.timegm(time.strptime(s[:19], "%Y-%m-%dT%H:%M:%S"))
def main_state():
    st = {"commit": None, "syncedAt": None, "observedAt": None, "observedCommit": None, "gen": 0, "pending": None, "pendingAt": None, "syncId": None, "seq": 0}
    st.update(json.loads(read("main.json", "{}")))
    if st["observedAt"] and not st["observedCommit"]: st["observedCommit"] = st["commit"]   # (a record written by a test)
    return st
def fresh(st, c, observed):   # as lib/submitstore.ts mainFresh: the record's observation older, or the same second and commit
    o = st.get("observedAt")
    return not o or o < observed or o == observed and st.get("observedCommit") == c

class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body):
        b = json.dumps(body).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(b)))
        self.end_headers(); self.wfile.write(b)
    def do_GET(self):
        u = urllib.parse.urlparse(self.path); q = dict(urllib.parse.parse_qsl(u.query))
        log("requests.log", {"method": "GET", "path": u.path, "q": q})
        if u.path == "/api/queue":   # counts.json (optional): the public counts, e.g. {"queued": 12000}
            body = {"live": read("live", "false").strip() == "true"}
            if os.path.exists(os.path.join(D, "counts.json")): body["counts"] = json.loads(read("counts.json", "{}"))
            return self.send(200, body)
        if u.path == "/oidc":   # a GitHub OIDC token endpoint: token_slow ("<after> <seconds>"): calls after the first <after> answer that late
            k = int(read("token_calls", "0") or 0) + 1
            with open(os.path.join(D, "token_calls"), "w") as f: f.write(str(k))
            w = read("token_slow", "").split()
            if len(w) == 2 and k > int(w[0]): time.sleep(float(w[1]))
            return self.send(200, {"value": "test-oidc"})
        if u.path == "/api/pending" and q.get("view") == "earliest":
            return self.send(200, json.loads(read("earliest.json", '{"asOf": "2099-01-01T00:00:00Z", "earliest": {}}')))
        return self.send(404, {"error": "mock: unknown path"})
    def do_POST(self):
        u = urllib.parse.urlparse(self.path)
        n = int(self.headers.get("Content-Length") or 0)
        b = json.loads(self.rfile.read(n) or b"{}")
        log("requests.log", {"method": "POST", "path": u.path, "action": b.get("action"), "claim": b.get("claim"), "oidc": b.get("oidc"), "n": b.get("n"),
                                 "results": len(b["results"]) if isinstance(b.get("results"), list) else None, "t": time.time(), "noLocal": b.get("noLocal"), "needsLocalOnly": b.get("needsLocalOnly"),
                                 **({"main": b["main"]} if "main" in b else {})})
        if b.get("oidc") != "test-oidc": return self.send(401, {"error": "unauthorized"})
        if u.path == "/api/verdict":
            log("verdicts.log", {"receipt": b.get("receipt"), "mergeSha": b.get("mergeSha"), "status": b.get("status"), "mergedAt": b.get("mergedAt")})
            err = read("verdict_error", "").strip()   # the ledger's refusal, e.g. unknown_problem (409)
            if err: return self.send(409, {"error": err})
            return self.send(200, {"ok": True})
        if u.path != "/api/queue": return self.send(404, {"error": "mock: unknown path"})
        a = b.get("action")
        if a == "claim":
            if os.path.exists(os.path.join(D, "paused")): return self.send(200, {"live": False, "files": []})   # (the site's submitLive off)
            # (needsLocalOnly: only claim_local.json, the files marked needsLocal, served once; echoed unless
            # "nolocalonly" exists: an older site, which serves claim.json as any claim)
            # (the same claim id again, as the site's sub_claim_ids: only what it still holds, as first served)
            if b.get("claim") and read("claimid", "").strip() == b.get("claim"):
                held = [] if os.path.exists(os.path.join(D, "lapsed")) else json.loads(read("held.json", "[]"))
                files = [x for x in json.loads(read("claimfiles.json", "[]")) if x["seq"] in held]
                return self.send(200, {"live": True, "claim": b.get("claim"), "files": files})
            lo = b.get("needsLocalOnly") is True and not os.path.exists(os.path.join(D, "nolocalonly"))
            src = "claim_local.json" if lo else "claim.json"
            files = json.loads(read(src, "[]"))
            if os.path.exists(os.path.join(D, src)): os.rename(os.path.join(D, src), os.path.join(D, src.replace(".json", ".served")))
            if files:
                with open(os.path.join(D, "held.json"), "w") as f: json.dump([x["seq"] for x in files], f)
                with open(os.path.join(D, "claimfiles.json"), "w") as f: json.dump(files, f)
                with open(os.path.join(D, "claimid"), "w") as f: f.write(str(b.get("claim") or ""))
            # (noLocal: echoed, as the site does, unless "nonolocal" exists: an older site that ignores it)
            nl = {"noLocal": True} if b.get("noLocal") is True and not os.path.exists(os.path.join(D, "nonolocal")) else {}
            if lo: nl["needsLocalOnly"] = True
            return self.send(200, {"live": True, "claim": b.get("claim"), "files": files, **nl})
        if a == "renew":   # "lapsed" in the state directory: the claim holds nothing any more
            slow = read("renewslow", "").strip()   # renewslow: seconds the next renewal takes (once)
            if slow:
                os.remove(os.path.join(D, "renewslow")); time.sleep(float(slow))
            w = read("renew503", "").split()   # renew503 "<from> <to>" (epoch seconds): the renewals in that window answer 503
            if len(w) == 2 and float(w[0]) <= time.time() < float(w[1]):
                log("renew503.log", {"t": time.time()}); return self.send(503, {"error": "unavailable"})
            held = [] if os.path.exists(os.path.join(D, "lapsed")) else json.loads(read("held.json", "[]"))
            # (detail: as the site's heldDetail; "nodetail": an older site without it)
            if b.get("detail") is True and not os.path.exists(os.path.join(D, "nodetail")):
                cid = read("claimid", "").strip()
                det = [{"seq": x["seq"], "path": x["path"], "gitBlob": x["gitBlob"], "needsLocal": x.get("needsLocal") is True,
                        "claims": sorted(set(x.get("claims", []) + ([cid] if cid else [])))}
                       for x in json.loads(read("claimfiles.json", "[]")) if x["seq"] in held]
                return self.send(200, {"ok": True, "held": held, "detail": det})
            return self.send(200, {"ok": True, "held": held})
        if a == "report":   # notrecorded (optional): receipt numbers answered ok: false, once (the file is then removed)
            if os.path.exists(os.path.join(D, "report503")):   # (report503: the next <n> reports lost (empty: 1), answered 503, nothing recorded)
                k = read("report503", "").strip(); k = int(k) if k.isdigit() else 1
                if k <= 1: os.remove(os.path.join(D, "report503"))
                else: open(os.path.join(D, "report503"), "w").write(str(k - 1))
                return self.send(503, {"error": "mock: report lost"})
            bad = read("notrecorded", "").split()
            if bad: os.remove(os.path.join(D, "notrecorded"))
            omit = read("omitrows", "").split()
            if omit: os.remove(os.path.join(D, "omitrows"))
            for r in b.get("results", []):
                if str(r["seq"]) not in bad + omit: log("reports.log", dict(r, claim=b.get("claim")))
            if os.path.exists(os.path.join(D, "report_releases")):   # (the claim no longer holds a receipt it reported)
                done = {r["seq"] for r in b.get("results", []) if str(r["seq"]) not in bad + omit}
                held = [x for x in json.loads(read("held.json", "[]")) if x not in done]
                with open(os.path.join(D, "held.json"), "w") as f: json.dump(held, f)
            return self.send(200, {"ok": True, "results": [{"seq": r["seq"], "ok": str(r["seq"]) not in bad} for r in b.get("results", []) if str(r["seq"]) not in omit]})
        if a == "credit":
            for r in b.get("results", []): log("credits.log", r)
            return self.send(200, {"ok": True, "updated": len(b.get("results", []))})
        if a == "owed": return self.send(200, {"ok": True, "files": json.loads(read("owed.json", "[]"))})
        if a == "main_state":
            if os.path.exists(os.path.join(D, "main_state_error")): return self.send(503, {"ok": False, "error": "unavailable"})
            d = read("main_state_delay", "").strip()
            if d: time.sleep(float(d))
            st = main_state()
            if st["commit"] and not st["pending"]:
                files = json.loads(read("main_files.json", "{}"))
                st["unknownLens"] = [{"path": p, "blob": e["blob"]} for p, e in sorted(files.items())
                                     if p.startswith("proofs/") and e.get("normLen") is None][:500]
            return self.send(200, {"ok": True, "state": st})
        if a == "main_sync":   # as lib/submitstore.ts mainSync
            st = main_state()
            files = json.loads(read("main_files.json", "{}"))
            c, base, sid, k = b.get("commit"), b.get("base"), b.get("syncId"), b.get("seq")
            log("main_sync.log", {x: b.get(x) for x in ("commit", "base", "expect", "expectSync", "syncId", "seq", "observedAt", "reset", "more")}
                | {"added": len(b.get("added", [])), "removed": len(b.get("removed", [])), "bytes": n})
            log("main_sync.bodies", b)
            if "gone" in b: return self.send(400, {"error": "bad_request", "hint": "gone"})
            now = time.time()
            es = b.get("expectSync")
            if b.get("reset"):
                ok = st["commit"] is None and st["pending"] is None or st["pending"] is None and es is None and st["commit"] == b.get("expect") or \
                    st["pending"] is not None and st["pendingAt"] is not None and iso_epoch(st["pendingAt"]) < now - 15 * 60 and \
                    es is not None and st["syncId"] == es.get("syncId") and st["seq"] == es.get("seq")
            elif k == 1: ok = st["pending"] is None and bool(base) and st["commit"] == base
            else: ok = st["pending"] == c and st["syncId"] == sid and st["seq"] == k - 1
            # (observations strictly ordered: a sync that does not keep the commit, observed before the record's or in
            # the same second of another commit, is refused)
            observed = min((b.get("observedAt") or "")[:19] + "Z", iso(now))
            if (b.get("reset") or st["commit"] != c) and not fresh(st, c, observed): ok = False
            dup = st["syncId"] == sid and st["seq"] == k and (st["pending"] == c or st["pending"] is None and st["commit"] == c)
            if not ok or dup:
                return self.send(200, {"ok": dup, "result": "ok" if dup else "base_mismatch", "state": st})
            def observe():
                if not (st.get("observedAt") and st["observedAt"] > observed): st.update(observedAt=observed, observedCommit=c)
            if b.get("reset"):
                files = {}; st.update(commit=None, syncedAt=None, gen=st["gen"] + 1); observe()
            elif k == 1 and st["commit"] != c: observe()
            for p in b.get("removed", []): files.pop(p, None)
            for e in b.get("added", []): files[e["path"]] = {x: e[x] for x in ("blob", "normLen", "addedAt")}
            st.update(pending=c, pendingAt=iso(now), syncId=sid, seq=k)
            if not b.get("more"):
                same = not b.get("reset") and k == 1 and base == c and not b.get("added") and not b.get("removed")
                observe()
                st.update(commit=c, syncedAt=iso(now), gen=st["gen"] + (0 if same else 1), pending=None, pendingAt=None)
            with open(os.path.join(D, "main_files.json"), "w") as f: json.dump(files, f)
            with open(os.path.join(D, "main.json"), "w") as f: json.dump(st, f)
            if read("main_drop_answer", "").strip() == str(k):
                os.remove(os.path.join(D, "main_drop_answer")); return self.send(500, {"error": "mock: the answer is lost"})
            return self.send(200, {"ok": True, "result": "ok", "state": st})
        if a == "main_invalidate":   # as lib/submitstore.ts mainInvalidate
            st = main_state()
            log("main_sync.log", {"invalidate": True} | {x: b.get(x) for x in ("commit", "gen", "main", "observedAt")})
            observed = min((b.get("observedAt") or "")[:19] + "Z", iso(time.time()))
            if st["pending"] is None and st["commit"] == b.get("commit") and st["gen"] == b.get("gen") and b.get("main") != b.get("commit") \
                    and fresh(st, b.get("main"), observed):
                st.update(commit=None, syncedAt=None, gen=st["gen"] + 1, observedAt=observed, observedCommit=b.get("main"))
                with open(os.path.join(D, "main.json"), "w") as f: json.dump(st, f)
                return self.send(200, {"ok": True, "result": "ok", "state": st})
            dup = st["commit"] is None and st["pending"] is None and st.get("observedCommit") == b.get("main") and st.get("observedAt") == observed
            return self.send(200, {"ok": dup, "result": "ok" if dup else "base_mismatch", "state": st})
        return self.send(400, {"error": "bad_request"})

# (MOCK_THREADS=1: requests answered at once, each in its own thread: a slow answer does not hold the next one)
from http.server import ThreadingHTTPServer
# (port 0: a free port of the system's choosing, written to the file MOCK_PORT_FILE names once it is bound)
srv = (ThreadingHTTPServer if os.environ.get("MOCK_THREADS") == "1" else HTTPServer)(("127.0.0.1", int(sys.argv[1])), H)
if os.environ.get("MOCK_PORT_FILE"):
    with open(os.environ["MOCK_PORT_FILE"] + ".tmp", "w") as f:
        f.write(str(srv.server_address[1]))
    os.replace(os.environ["MOCK_PORT_FILE"] + ".tmp", os.environ["MOCK_PORT_FILE"])
srv.serve_forever()
