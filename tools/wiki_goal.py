"""Public Lean goal lookup. Read a public goal on stdin, print data only."""
import http.client
import json
import sys


def lookup(goal, problem):
    if not goal or len(goal) > 4096 or len(problem) > 160:
        return []
    body = {"goal": goal}
    if problem:
        body["problem"] = problem
    # Fixed origin, no redirects, no attempt headers or query strings.
    conn = http.client.HTTPSConnection("lefttoask.com", timeout=5)
    try:
        conn.request("POST", "/api/retrieve", json.dumps(body).encode(), {
            "Content-Type": "application/json",
        })
        response = conn.getresponse()
        if response.status != 200:
            return []
        page = json.loads(response.read(65537))
        hits = page.get("results") if isinstance(page, dict) else None
        if not isinstance(hits, list):
            return []
        return [{k: hit[k] for k in ("id", "name", "signature", "missing", "proof", "source")
                 if k in hit} for hit in hits[:3] if isinstance(hit, dict)]
    except (OSError, http.client.HTTPException, ValueError, RecursionError):
        return []
    finally:
        conn.close()


if __name__ == "__main__":
    hits = []
    if not sys.stdin.isatty() and len(sys.argv) <= 2:
        goal = sys.stdin.buffer.read(16385).decode("utf-8", errors="replace")
        hits = lookup(goal.strip(), sys.argv[1] if len(sys.argv) == 2 else "")
    print(json.dumps({"verified": False, "results": hits}, ensure_ascii=False))
