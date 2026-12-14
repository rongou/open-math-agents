"""Recover one complete addition pinned independently by the accepted PR read."""
import hashlib
import json
import re
import sys


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def bounded_json(stream):
    data = stream.read(1_048_577)
    if len(data) > 1_048_576:
        raise ValueError("response too large")
    return json.loads(data, object_pairs_hook=unique)


def pinned(repo, number, head, path, metadata):
    if (not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repo)
            or not re.fullmatch(r"[1-9][0-9]{0,8}", number)
            or not re.fullmatch(r"[a-f0-9]{40}", head) or head == "0" * 40
            or not re.fullmatch(r"(proofs|statements|reductions)/[A-Za-z0-9_][A-Za-z0-9_.-]{0,239}\.lean", path)
            or not isinstance(metadata, dict) or metadata.get("errors") not in (None, [])):
        return None
    project = metadata["data"]["repository"]
    pr, commit = project["pullRequest"], project["object"]
    entry = commit["file"]
    if (project["nameWithOwner"] != repo or type(pr["number"]) is not int or pr["number"] != int(number)
            or pr["headRefOid"] != head or pr["baseRefName"] != "main" or pr["state"] != "OPEN"
            or pr["isDraft"] is not False or commit["oid"] != head
            or entry["path"] != path or entry["type"] != "blob"
            or type(entry["mode"]) is not int or entry["mode"] != 0o100644
            or type(entry["size"]) is not int or not 1 <= entry["size"] <= 131072
            or not re.fullmatch(r"[a-f0-9]{40}", entry["oid"])):
        return None
    return entry


def addition(metadata):
    """Extract one complete addition. This alone never authorizes a file read."""
    pr = metadata["data"]["repository"]["pullRequest"]
    files = pr["files"]
    if (type(pr["changedFiles"]) is not int or pr["changedFiles"] != 1
            or type(files["totalCount"]) is not int or files["totalCount"] != 1
            or files["pageInfo"]["hasNextPage"] is not False
            or not isinstance(files["nodes"], list) or len(files["nodes"]) != 1):
        return None
    row = files["nodes"][0]
    if (row["changeType"] != "ADDED" or type(row["deletions"]) is not int
            or row["deletions"] != 0 or type(row["additions"]) is not int or not 1 <= row["additions"] <= 4096):
        return None
    return row


def addition_key(repo, number, head, metadata):
    """Match both live PR reads before using a path missing from the verdict."""
    project = metadata["data"]["repository"]
    pr = project["pullRequest"]
    if ("errors" in metadata and metadata["errors"] != [] or project["nameWithOwner"] != repo
            or pr["url"] != f"https://github.com/{repo}/pull/{number}"
            or type(pr["number"]) is not int or pr["number"] != int(number)
            or pr["headRefOid"] != head or head == "0" * 40
            or pr["state"] != "OPEN" or pr["isDraft"] is not False or pr["baseRefName"] != "main"):
        return None
    row = addition(metadata)
    if row and re.fullmatch(r"proofs/[A-Za-z0-9_][A-Za-z0-9_.-]{0,239}\.lean", row["path"]):
        return f'{row["path"]} {row["additions"]}'
    return None


def projected(repo, number, head, metadata):
    """Only one added file, corroborated by the immutable commit's tree and Git hash."""
    row = addition(metadata)
    if not row:
        return None
    entry = pinned(repo, number, head, row["path"], metadata)
    if not entry:
        return None
    blob = entry["object"]
    if (blob["isBinary"] is not False or blob["isTruncated"] is not False
            or blob["oid"] != entry["oid"] or type(blob["byteSize"]) is not int or blob["byteSize"] != entry["size"]
            or not isinstance(blob["text"], str)):
        return None
    body = blob["text"].encode("utf-8")
    if (len(body) != entry["size"] or not body.endswith(b"\n") or b"\0" in body or b"\r" in body
            or body.count(b"\n") != row["additions"]
            or hashlib.sha1(f"blob {len(body)}\0".encode("ascii") + body).hexdigest() != entry["oid"]):
        return None
    return row["path"], body


def recover(repo, number, head, path, metadata, files):
    entry = pinned(repo, number, head, path, metadata)
    if not entry or not isinstance(files, list) or len(files) != 1:
        return None
    row = files[0]
    if (row["filename"] != path or row["status"] != "added" or "previous_filename" in row
            or entry["oid"] != row["sha"]):
        return None
    encoded = path.replace("/", "%2F")
    if row["contents_url"] not in (f"https://api.github.com/repos/{repo}/contents/{p}?ref={head}"
                                   for p in (path, encoded)):
        return None
    for action in ("blob", "raw"):
        if row[action + "_url"] not in (f"https://github.com/{repo}/{action}/{head}/{p}" for p in (path, encoded)):
            return None

    # Only an entire LF-terminated, single-hunk addition. Never apply the
    # patch to a checkout or normalize text to obtain a matching digest.
    n, patch = row["additions"], row["patch"]
    if (type(n) is not int or not 1 <= n <= 4096 or type(row["changes"]) is not int or row["changes"] != n
            or type(row["deletions"]) is not int or row["deletions"] != 0 or not isinstance(patch, str)
            or len(patch) > entry["size"] + n + 64 or "\r" in patch or "\0" in patch):
        return None
    header, *lines = patch.split("\n")
    if (header != "@@ -0,0 +1" + (f",{n}" if n > 1 else "") + " @@"
            or len(lines) != n or any(not line.startswith("+") for line in lines)):
        return None
    body = ("\n".join(line[1:] for line in lines) + "\n").encode("utf-8")
    if len(body) != entry["size"]:
        return None
    oid = hashlib.sha1(f"blob {len(body)}\0".encode("ascii") + body).hexdigest()
    return body if oid == entry["oid"] else None


def pending_hint(database, repo, number, head):
    """Offer one safe path, never a verdict or an input to the checker."""
    import sqlite3
    from contextlib import closing
    from pathlib import Path

    if not re.fullmatch(r"[1-9][0-9]{0,8}", number) or not re.fullmatch(r"[a-f0-9]{40}", head):
        return None
    path = Path(database)
    if path.is_symlink() or not path.is_file():
        return None
    try:
        with closing(sqlite3.connect(path.absolute().as_uri() + "?mode=ro", uri=True, timeout=0)) as db:
            db.execute("PRAGMA trusted_schema=OFF")
            found = db.execute("""
                SELECT l.body, f.problem, f.kind FROM live l
                JOIN meta m ON m.name='repo' AND m.value=?
                LEFT JOIN file_titles f ON f.pr=l.pr AND f.head=?
                WHERE l.pr=? AND length(l.body) <= 8192
            """, (repo, head, int(number))).fetchone()
    except sqlite3.Error:
        return None
    if not found:
        return None
    body, problem, kind = found
    row = json.loads(body, object_pairs_hook=unique)
    if type(row["number"]) is not int or row["number"] != int(number) or row["head"] != head:
        return None
    if problem is None:
        # The publisher skips file lookups for canonical titles.
        title = re.fullmatch(r"(proof|disproof|step|reduction|reduce|statement|formalize) *: *(.+)",
                             row["title"], re.I | re.ASCII)
        if not title:
            return None
        kind, problem = title[1].lower(), title[2]
    folder = {"proof": "proofs", "disproof": "proofs", "step": "proofs",
              "reduction": "reductions", "reduce": "reductions",
              "statement": "statements", "formalize": "statements"}.get(kind)
    if folder and re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]{0,199}", problem):
        return f"{folder}/{problem}.lean"
    return None


def main():
    try:
        if sys.argv[1] == "--hint":
            hint = pending_hint(*sys.argv[2:])
            if not hint:
                return 1
            print(hint)
            return 0
        if sys.argv[1] == "--addition-key" and len(sys.argv) == 5:
            key = addition_key(*sys.argv[2:], bounded_json(sys.stdin.buffer))
            if not key:
                return 1
            print(key)
            return 0
        if sys.argv[1] == "--projection":
            path, body = projected(*sys.argv[2:5], bounded_json(sys.stdin.buffer))
            if len(sys.argv) == 5:
                json.dump([dict(filename=path, status="added")], sys.stdout)
                sys.stdout.flush()
                return 0
            if sys.argv[5:] != [path] or sys.stdout.buffer.write(body) != len(body):
                return 1
            sys.stdout.buffer.flush()
            return 0
        with open("files.json", "rb") as source:
            body = recover(*sys.argv[1:], bounded_json(sys.stdin.buffer), bounded_json(source))
        if body is None or sys.stdout.buffer.write(body) != len(body):
            return 1
        sys.stdout.buffer.flush()
        return 0
    except (OSError, IndexError, KeyError, TypeError, ValueError, RecursionError):
        return 1


if __name__ == "__main__":
    sys.exit(main())
