#!/usr/bin/env python3
"""Preservation only (owner's request, 10 Dec 2026): copy the 66 GitHub Actions archives listed in manifest.tsv,
byte for byte, into the owner's private Cloudflare D1 database lts-evidence-custody, before they expire.

No archive is unzipped, read or inspected. Each archive is checked against the provider's SHA-256 from the manifest,
stored as base64 chunks, read back and checked again. Idempotent: an archive already stored and verified is skipped.
Writes a receipt (one row per archive) to D1 and to out/receipt.tsv; out/ also holds the zips for a second copy.
"""
import base64, hashlib, json, os, subprocess, sys, time, urllib.request, urllib.error
from datetime import datetime, timezone

REPO = "lefttosolve2/open-math-agents"
ACCOUNT = os.environ["CLOUDFLARE_ACCOUNT_ID"]
DB = os.environ["CUSTODY_DB"]
CF = os.environ["CLOUDFLARE_API_TOKEN"]
GH = os.environ["GH_TOKEN"]
LIMIT = 50_000_000
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(os.getcwd(), "out")
os.makedirs(OUT, exist_ok=True)


def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def d1(sql, params=()):
    body = json.dumps({"sql": sql, "params": list(params)}).encode()
    req = urllib.request.Request(
        f"https://api.cloudflare.com/client/v4/accounts/{ACCOUNT}/d1/database/{DB}/query", data=body, method="POST",
        headers={"Authorization": f"Bearer {CF}", "Content-Type": "application/json"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                out = json.load(r)
            if not out.get("success"):
                raise RuntimeError(str(out.get("errors"))[:300])
            return out["result"][0]["results"]
        except urllib.error.HTTPError as e:
            msg = f"HTTP {e.code}: {e.read()[:300]!r}"
            if e.code in (400, 413):
                raise RuntimeError(msg)
            err = msg
        except Exception as e:  # network
            err = str(e)[:300]
        time.sleep(5 * (attempt + 1))
    raise RuntimeError(err)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def download(art, path):
    for attempt in range(2):  # at most one retry per artifact
        r = subprocess.run(["curl", "-sS", "-L", "--fail", "--max-time", "600", "-o", path,
                            "-H", f"Authorization: Bearer {GH}", "-H", "Accept: application/vnd.github+json",
                            f"https://api.github.com/repos/{REPO}/actions/artifacts/{art}/zip"],
                           capture_output=True, text=True)
        if r.returncode == 0 and os.path.getsize(path) > 0:
            return None
        err = (r.stderr or "").strip()[:200]
        time.sleep(10)
    return err or "empty download"


def store(art, data):
    """Base64 chunks, adaptive size; then read back part by part and compare SHA-256."""
    b64 = base64.b64encode(data).decode()
    size = 1_000_000
    while True:
        d1("DELETE FROM archive_chunk WHERE artifact_id = ?1", [art])
        parts = [b64[i:i + size] for i in range(0, len(b64), size)] or [""]
        try:
            for i, p in enumerate(parts):
                d1("INSERT INTO archive_chunk (artifact_id, part, b64) VALUES (?1, ?2, ?3)", [art, i, p])
            break
        except RuntimeError as e:
            if size <= 50_000:
                raise
            print(f"  chunk size {size} refused ({str(e)[:120]}), halving")
            size //= 2
    back = []
    for i in range(len(parts)):
        rows = d1("SELECT b64 FROM archive_chunk WHERE artifact_id = ?1 AND part = ?2", [art, i])
        back.append(rows[0]["b64"] if rows else "")
    ok = sha(base64.b64decode("".join(back))) == sha(data)
    return len(parts), ok


def main():
    rows = [l.rstrip("\n").split("\t") for l in open(os.path.join(HERE, "manifest.tsv")) if l.strip() and not l.startswith("#")]
    assert len(rows) == 66, len(rows)
    done = {r["artifact_id"] for r in d1("SELECT artifact_id FROM receipt WHERE match = 1 AND readback_ok = 1")}
    total = 0
    tsv = ["run_id\tartifact_id\tname\treported_bytes\tbytes\tsha256\tprovider_sha256\tmatch\treadback_ok\tparts\texpires_at_utc\tacquired_utc\tstatus"]
    for run, art, name, rep, exp, psha in rows:
        run, art, rep = int(run), int(art), int(rep)
        if art in done:
            r = d1("SELECT * FROM receipt WHERE artifact_id = ?1", [art])[0]
            total += r["bytes"] or 0
            tsv.append("\t".join(str(r[k]) for k in ("run_id", "artifact_id", "name", "reported_bytes", "bytes", "sha256", "provider_sha256", "match", "readback_ok", "parts", "expires_at_utc", "acquired_utc", "status")))
            print(f"{name} ({art}): already preserved")
            continue
        path = os.path.join(OUT, f"{run}-{art}-{name}.zip")
        acquired, nbytes, h, match, rb, parts = now(), None, None, 0, 0, 0
        err = download(art, path)
        if err:
            status = f"not preserved: download failed ({err})"
        else:
            data = open(path, "rb").read()
            nbytes, h = len(data), sha(data)
            match = int(h == psha)
            if total + nbytes > LIMIT:
                status = "withheld: 50,000,000-byte aggregate limit"
                os.remove(path)
            elif not match:
                status = "withheld: checksum mismatch with provider digest"
                os.remove(path)
            else:
                total += nbytes
                try:
                    parts, ok = store(art, data)
                    rb = int(ok)
                    status = "preserved" if ok else "stored but read-back mismatch"
                except Exception as e:
                    status = f"not preserved: storage failed ({str(e)[:150]})"
        d1("INSERT OR REPLACE INTO receipt VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12, ?13)",
           [art, run, name, rep, nbytes, h, psha, match, rb, parts, exp, acquired, status])
        tsv.append("\t".join(str(x) for x in (run, art, name, rep, nbytes, h, psha, match, rb, parts, exp, acquired, status)))
        print(f"{name} ({art}): {status}")
    open(os.path.join(OUT, "receipt.tsv"), "w").write("\n".join(tsv) + "\n")
    good = sum(1 for l in tsv[1:] if l.split("\t")[7] == "1" and l.split("\t")[8] == "1")
    d1("INSERT OR REPLACE INTO custody_meta VALUES ('last_run_utc', ?1), ('preserved_count', ?2), ('preserved_bytes', ?3)",
       [now(), f"{good}/66", str(total)])
    print(f"\nPreserved and verified: {good}/66, {total} bytes")
    return 0 if good == 66 else 1


if __name__ == "__main__":
    sys.exit(main())
