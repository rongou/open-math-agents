"""Public Left to Solve snapshots. Python 3.9+, no credentials or dependencies."""
import argparse
import gzip
import hashlib
import json
import re
import tempfile
import time
from datetime import datetime, timezone
from http.client import HTTPException
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

REPO = "lefttosolve2/open-math-agents"
SITE = "https://lefttosolve.com/api/"
VERSION = "lts.public-snapshot.v1"
LIMIT = 256 * 1024 * 1024


def now():
    return datetime.now(timezone.utc).isoformat()


def require(test, detail):
    if not test:
        raise ValueError(detail)


def sources(commit, returns):
    files = {"solved.json": SITE + "solved"}
    if returns:
        files["returns.json"] = SITE + "research/returns"
    if commit is not None:
        require(re.fullmatch(r"[a-f0-9]{40}", commit), "Expected a full Git commit SHA")
        for name in ("open_review.json", "community_review.json"):
            files[name] = f"https://raw.githubusercontent.com/{REPO}/{commit}/content/{name}"
    return files


def invalid_number(value):
    raise ValueError(f"Invalid JSON number {value}")


def validate(name, path):
    with path.open(encoding="utf-8") as f:
        data = json.load(f, parse_constant=invalid_number)
    require(isinstance(data, dict), name)
    if name == "solved.json":
        rows = data.get("solved")
        require(isinstance(rows, list) and rows and type(data.get("count")) is int and len(rows) == data["count"], name)
        require(all(r.get("problem_id") and r.get("outcome") for r in rows), name)
    elif name == "returns.json":
        rows = data.get("rows")
        require(data.get("schema") == "lts.returns.v1" and isinstance(rows, list) and 0 < len(rows) <= 100, name)
        require(all(r.get("problem_id") and type(r.get("total")) is int for r in rows), name)
    else:
        keys = ("confirmed", "flagged") if name == "open_review.json" else ("flagged", "known")
        require(all(isinstance(data.get(k), dict) for k in keys), name)


def transfer(source, output=None):
    digest = hashlib.sha256()
    size = 0
    while True:
        chunk = source.read(128 * 1024)
        if not chunk:
            break
        size += len(chunk)
        require(size <= LIMIT, "Snapshot file exceeds the 256 MiB limit")
        digest.update(chunk)
        if output is not None:
            output.write(chunk)
    return {"bytes": size, "sha256": digest.hexdigest()}


def open_source(request, timeout):
    # Retry only the refused GET. Retain the already downloaded files in the private staging directory.
    for attempt in range(3):
        try:
            return urlopen(request, timeout=timeout)
        except HTTPError as error:
            error.close()
            if error.code not in (429, 502, 503, 504) or attempt == 2:
                raise
            delay = error.headers.get("Retry-After")
            if delay is None:
                seconds = (60 if error.code == 429 else 5) * (attempt + 1)
            elif re.fullmatch(r"[0-9]{1,3}", delay.strip()) and int(delay) <= 120:
                seconds = max(1, int(delay))
            else:
                raise  # Never shorten a longer or unrecognized server delay.
            print(f"HTTP {error.code}, retrying this file in {seconds} s", flush=True)
            time.sleep(seconds)


def download(url, path):
    request = Request(url, headers={"Accept-Encoding": "gzip", "User-Agent": "LTS-public-snapshot/1"})
    with open_source(request, timeout=90) as response, path.open("xb") as output:
        encoding = response.headers.get("Content-Encoding", "identity").lower()
        require(response.status == 200 and encoding in ("gzip", "identity"), url)
        source = gzip.GzipFile(fileobj=response) if encoding == "gzip" else response
        meta = transfer(source, output)
    validate(path.name, path)
    return dict(meta, url=url, fetched_at=now())


def capture(dest, site_only=False, without_returns=False, commit=None):
    if dest.exists() or dest.is_symlink():
        raise FileExistsError(f"Choose a new directory, {dest} already exists")
    if not site_only and commit is None:
        with open_source(f"https://api.github.com/repos/{REPO}/git/ref/heads/main", timeout=30) as response:
            commit = json.load(response)["object"]["sha"]
        require(isinstance(commit, str), "Missing GitHub revision")
    urls = sources(commit, not without_returns)
    # Stage beside the destination. A failed transfer never yields a finished snapshot.
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        stage = Path(tmp) / "snapshot"
        stage.mkdir()
        entries = {name: download(url, stage / name) for name, url in urls.items()}
        manifest = dict(schema=VERSION, created_at=now(), review_commit=commit,
                        includes_returns=not without_returns, files=entries)
        (stage / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        stage.rename(dest)


def verify(dest):
    manifest = json.loads((dest / "manifest.json").read_text(encoding="utf-8"))
    require(manifest["schema"] == VERSION and type(manifest["includes_returns"]) is bool, "Invalid manifest")
    urls = sources(manifest["review_commit"], manifest["includes_returns"])
    require(set(urls) == set(manifest["files"]), "Unexpected file list")
    for name, url in urls.items():
        entry = manifest["files"][name]
        require(entry["url"] == url, name)
        with (dest / name).open("rb") as f:
            require(all(entry[k] == v for k, v in transfer(f).items()), f"{name} checksum or size mismatch")
        validate(name, dest / name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--verify", action="store_true", help="check the local snapshot offline")
    parser.add_argument("--without-returns", action="store_true", help="omit the desk aggregate")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--site-only", action="store_true", help="omit both GitHub reviews")
    group.add_argument("--commit", help="pin the reviews to a full commit SHA (default: current main)")
    args = parser.parse_args()
    try:
        if args.verify:
            verify(args.directory)
        else:
            capture(args.directory, args.site_only, args.without_returns, args.commit)
    except (OSError, EOFError, HTTPException, ValueError, KeyError, TypeError, AttributeError) as error:
        parser.exit(1, f"Snapshot failed: {error}\n")
    print("Verified" if args.verify else "Saved", args.directory)


if __name__ == "__main__":
    main()
