"""Prepare and publish checked requests without retaining review checkouts."""
import base64
from contextlib import contextmanager
from dataclasses import dataclass
from datetime import datetime, timezone
import fcntl
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import uuid

sys.path.insert(0, str(Path(__file__).resolve().parent))
import group_receipt
from merger_turn import first_writer_blocker, writer_blockers, writer_turn_clear
import publication_guard
import writer_paths
from writer_admission import OID, PATH, literal, restore_completed, restore_request, store, waiting, write

MAIN = 'refs/heads/main'
OWNER = 'refs/heads/merger-writer-owner'
JOURNAL = group_receipt.REF
REFS = (MAIN, JOURNAL, OWNER)
SCAN_LIMIT = 512  # The admission limit's maximum, including same-file siblings.
SWITCH_SECONDS = 150


@dataclass(frozen=True)
class Revision:
    pr: int
    head: str


def git(repo, *args, data=None, timeout=25):
    return subprocess.check_output(['git', '-C', str(repo), *args], input=data, text=True, timeout=timeout).strip()


def remote_tips(repo, *, require_owner=True):
    tips = dict.fromkeys(REFS)
    for line in git(repo, 'ls-remote', '--refs', '--heads', 'origin', *REFS).splitlines():
        oid, ref = line.split('\t')
        if ref not in tips or tips[ref] is not None or not OID.fullmatch(oid):
            raise ValueError('invalid remote publication refs')
        tips[ref] = oid
    if not tips[MAIN] or (require_owner and not tips[OWNER]):
        raise ValueError('main or publisher ownership ref is missing')
    return tips


def owner_commit(repo, previous):
    tree = git(repo, 'mktree', data='')
    parents = ['-p', previous] if previous else []
    return git(repo, *group_receipt.IDENTITY, 'commit-tree', tree, *parents,
               '-m', f'Merger writer {uuid.uuid4()}')


def library_module(path):
    # check.sh stages each flat filename under its library and replaces punctuation with underscores.
    match = re.fullmatch(rb"(statements|reductions)/([A-Za-z0-9_'-][A-Za-z0-9_.'-]*)\.lean", path)
    if match:
        return match[1], re.sub(rb'[^A-Za-z0-9]', b'_', match[2])
    return None


def library_records(repo, *args):
    raw = subprocess.check_output(['git', '-C', repo, *args, '--', 'statements', 'reductions'], timeout=25)
    return raw.split(b'\0')[:-1]


@lru_cache(maxsize=1)
def unique_library_modules(repo, main):
    seen, ambiguous = set(), set()
    for entry in library_records(repo, 'ls-tree', '-rz', main):
        meta, path = entry.split(b'\t', 1)
        if meta.split()[0] not in (b'100644', b'100755'):
            return set()  # A symlink could change meaning when its target appears.
        if not path.endswith(b'.lean'):
            continue
        key = library_module(path)
        if key is None:
            return set()
        if key in seen:
            ambiguous.add(key)
        seen.add(key)
    return seen - ambiguous


@lru_cache(maxsize=128)
def independent_library_additions(repo, checked_base, main):
    """New unambiguous source paths, or None when a checked import may have changed."""
    if checked_base == main:
        return frozenset()
    changes = library_records(repo, 'diff', '--no-renames', '--name-status', '-z', checked_base, main)
    if not changes:
        return frozenset()
    if any(status != b'A' for status in changes[::2]):
        return None
    # A previously compiled import closure cannot depend on a then-absent module.
    # Require every added name to resolve to exactly one source on the new tip.
    unique = unique_library_modules(repo, main)
    additions = frozenset(changes[1::2])
    if all(library_module(path) in unique for path in additions):
        return additions
    return None


def inputs_match(repo, main, row):
    """Retain the same lint policy and recheck the exact file at current main."""
    if git(repo, 'rev-parse', f'{main}:tools') != row['policy_tree']:
        return False
    if git(repo, 'rev-parse', f"{row['head']}:{row['path']}") != row['blob']:
        return False
    # The worker checkout identified these inputs at checked_base. Catalog or
    # proposal changes require a fresh ordinary review.
    if git(repo, 'diff', '--name-only', row['checked_base'], main, '--', 'data', 'content/proposals'):
        return False
    path = repo / row['path']
    if path.is_symlink() or path.parent.is_symlink():
        return False
    # A sparse worktree omits historical proofs. Its filesystem cannot tell
    # whether a proof already exists, or which bytes a replacement must beat.
    entry = git(repo, 'ls-tree', main, '--', row['path'])
    incumbent_oid = None
    if row['mode'] == 'new':
        if entry or path.exists():
            return False
    else:
        meta, _, filename = entry.partition('\t')
        match = re.fullmatch(r'100(?:644|755) blob ([0-9a-f]{40})', meta)
        if not match or filename != row['path']:
            return False
        incumbent_oid = match[1]
    original = path.read_bytes() if path.is_file() else None
    path.parent.mkdir(exist_ok=True)
    try:
        with path.open('wb') as out:
            subprocess.run(['git', '-C', repo, 'cat-file', 'blob', row['blob']], stdout=out, check=True, timeout=8)
        if incumbent_oid:
            with TemporaryDirectory(dir=repo.parent) as tmp:
                incumbent = Path(tmp) / 'old.lean'
                with incumbent.open('wb') as old:
                    subprocess.run(['git', '-C', repo, 'cat-file', 'blob', incumbent_oid],
                                   stdout=old, check=True, timeout=8)
                lengths = subprocess.check_output([sys.executable, '-I', 'tools/prooflen.py', incumbent, path],
                                                  cwd=repo, text=True, timeout=8)
            if lengths.split()[:1] != ['shorter']:
                return False
        result = subprocess.run([sys.executable, '-I', 'tools/lint.py', row['path'], 'data/catalog.json'], cwd=repo,
                                capture_output=True, text=True, timeout=12)
        lint = json.loads(result.stdout)
        if result.returncode or lint.get('ok') is not True or lint.get('file') != row['path']:
            return False
        prerequisite = lint.get('prerequisite')
        if prerequisite:
            additions = independent_library_additions(repo, row['checked_base'], main)
            if additions is None or os.fsencode(prerequisite) in additions:
                return False
        return True
    finally:
        if original is None:
            path.unlink(missing_ok=True)
        else:
            path.write_bytes(original)


def review_inputs(row):
    return (row['id'], row['pr'], row['head'], row['checked_base'], row['policy_tree'],
            row['blob'], row['path'], row['mode'])


def prepare(repo, github_repo, tips, rows, read, turn_clear, titles, scratch, returned=None, validated_inputs=None):
    """Plan an independently checked chain. Keep excluded rows available."""
    main = tips[MAIN]
    if (not 1 <= len(rows) <= 64 or git(repo, 'rev-parse', 'HEAD') != main
            or git(repo, '--no-optional-locks', 'status', '--porcelain', '--', 'tools', 'data',
                   'content/proposals', 'proofs', 'statements', 'reductions', timeout=90)):
        raise ValueError('publisher requires a clean checkout of the proposed main tip')
    held = publication_guard.hold_list(repo, main)
    by_pr = {}
    paths = set()
    for row in rows:
        if (type(row['pr']) is not int or not 0 < row['pr'] < 10**9
                or not all(OID.fullmatch(row[key]) for key in ('head', 'checked_base', 'policy_tree', 'blob'))
                or not PATH.fullmatch(row['path']) or row['mode'] not in ('new', 'replace')
                or row['mode'] == 'replace' and not row['path'].startswith('proofs/')):
            raise ValueError('invalid pending review')
        if row['pr'] not in by_pr and row['path'] not in paths and turn_clear(row):
            by_pr[row['pr']] = row
            paths.add(row['path'])
    if not by_pr:
        return None
    members = [Revision(pr, row['head']) for pr, row in by_pr.items()]
    selected = publication_guard.planning_subset(github_repo, main, members, read, held)
    if selected is not None and returned is not None:
        selected_prs = {member.pr for member in selected}
        returned.extend(row for pr, row in by_pr.items() if pr not in selected_prs)
    if not selected:
        return None
    spool, results = scratch / 'requests', scratch / 'results'
    spool.mkdir()
    names = {}
    # Retain only successful file checks from the previous selection on this
    # immutable main. Spool growth still rebuilds and verifies the whole chain.
    previous = validated_inputs.copy() if validated_inputs is not None else set()
    if validated_inputs is not None:
        validated_inputs.clear()
    for member in selected:
        row = by_pr[member.pr]
        key = (main, review_inputs(row))
        try:
            if key not in previous and not inputs_match(repo, main, row):
                if returned is not None:
                    returned.append(row)
                continue
        except (OSError, ValueError, subprocess.SubprocessError):
            continue
        if validated_inputs is not None:
            validated_inputs.add(key)
        name = f"1.{member.pr}.1"
        message = f"{titles.get(member.pr) or row['path']} (#{member.pr})".encode()
        (spool / name).write_text(f"{member.pr}\t{member.head}\t{row['path']}\t{row['mode']}\t1\t"
                                  f"{base64.b64encode(message).decode('ascii')}\t-\n")
        names[name] = row
    if not names:
        return None
    with results.open('w') as out:
        built = subprocess.run([sys.executable, '-I', repo / 'tools/group_commits.py', main, spool, *names],
                               cwd=repo.parent, stdout=out, timeout=45)
    if built.returncode:
        raise RuntimeError('verified group construction failed')
    records = [line.split('\t') for line in results.read_text().splitlines()]
    if [record[0] for record in records] != list(names) or any(r[1] not in ('OK', 'RULE') for r in records):
        raise ValueError('incomplete merge chain')
    merged = [(names[name], oid) for name, status, oid in records if status == 'OK']
    if returned is not None:
        returned.extend(names[name] for name, status, _ in records if status == 'RULE')
    if not merged:
        return None
    tip = merged[-1][1]
    receipt = group_receipt.prepare_chain(str(repo), spool, results, main, tip, tips[JOURNAL])
    plan = dict(main_before=main, main_after=tip, journal_before=tips[JOURNAL], journal_after=receipt,
                owner_before=tips[OWNER], owner_after=owner_commit(repo, tips[OWNER]),
                members=[dict(id=row['id'], head=row['head'], merge=oid) for row, oid in merged])
    return plan, [row for row, _ in merged]


def current_plan():
    answer = store('SELECT row_to_json(a) FROM merger_handoff.attempt a;')
    return json.loads(answer) if answer else None


def reconcile(repo, plan, tips):
    """Confirm only an observed receipt and first-parent main chain."""
    main, journal = tips[MAIN], tips[JOURNAL]
    if not journal or journal == plan['journal_before']:
        return False
    for ref, expected, observed in ((MAIN, plan['main_after'], main), (JOURNAL, plan['journal_after'], journal)):
        if observed != expected:
            fetch_refs(repo, [ref], depth=512, timeout=25)
            chain = git(repo, 'log', '--first-parent', '--max-count=512', '--format=%H', observed)
            if expected not in chain.splitlines():
                return False
    return store(f"SET synchronous_commit = on;\nSELECT merger_handoff.confirm({literal(plan['main_after'])}, "
                 f"{literal(plan['journal_after'])});") == 't'


def publish(repo, github_repo, plan, rows, root, read, turn_clear, transport=None, deferred=None):
    """Publish under the same lock as every ordinary main update."""
    before = {MAIN: plan['main_before'], JOURNAL: plan['journal_before'], OWNER: plan['owner_before']}
    after = {MAIN: plan['main_after'], JOURNAL: plan['journal_after'], OWNER: plan['owner_after']}
    if ((root / 'budget_low').exists() or (root / 'writer-stop').exists()
            or not git(repo, 'ls-tree', before[MAIN], '--', 'tools/merge_by_git')
            or store('SELECT merger_handoff.cooled_down();') != 't'
            or remote_tips(repo) != before or not all(turn_clear(row) for row in rows)):
        return False
    members = [Revision(row['pr'], row['head']) for row in rows]
    held = publication_guard.hold_list(repo, before[MAIN])
    if not publication_guard.eligible_chain(github_repo, before[MAIN], members, read, held, deferred):
        return False
    if (root / 'budget_low').exists() or (root / 'writer-stop').exists():
        return False
    wire = literal(json.dumps(plan, separators=(',', ':')))
    if store(f'SET synchronous_commit = on;\nSELECT merger_handoff.stage({wire}::jsonb);') != 't':
        return False
    # The staged attempt survives a lost reply. Reconcile it before opening
    # any subsequent transport, including after a runner handover.
    transport = transport or (lambda *args: git(repo, *args, timeout=35))
    try:
        transport('-c', 'push.negotiate=true', 'push', '--quiet', '--atomic',
                  *(f'--force-with-lease={ref}:{before[ref] or ""}' for ref in REFS), 'origin',
                  *(f'{after[ref]}:{ref}' for ref in REFS))
    except subprocess.SubprocessError:
        pass
    return reconcile(repo, plan, remote_tips(repo))


@contextmanager
def exclusive(path):
    # Publication is opportunistic. A live ordinary writer keeps the lock.
    with path.open('a') as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            yield False
        else:
            yield True


def control(root, deadline):
    directory = root / 'base/.github'
    if not (root / 'base/tools/merge_by_git').is_file():
        return None
    try:
        mode, slots, expiry, *width = (directory / 'merger-dedicated-writer').read_text().split()
        if mode == 'use' and re.fullmatch(r'pr-[1-9][0-9]*', expiry):
            expiry = (root / f'writer-{expiry}.until').read_text().strip()
        order, order_end = (directory / 'merger-review-order').read_text().split()
    except (FileNotFoundError, ValueError):
        return None
    cap = width[0] if width else '32'
    if (mode != 'use' or order != 'use' or len(width) > 1 or cap not in ('32', '48', '64')
            or not re.fullmatch(r'[1-9][0-9]?', slots)
            or not all(re.fullmatch(r'[1-9][0-9]{9}', stamp) for stamp in (expiry, order_end))):
        return None
    until = min(int(expiry), int(order_end), deadline)
    return (int(cap), until) if time.time() < until else None


def admission(root, until=None):
    grant = root / 'writer-publisher-ready'
    if until is None:
        grant.unlink(missing_ok=True)
    stamp = 'NULL' if until is None else f'to_timestamp({int(until)})'
    if store(f'SELECT merger_handoff.admission({stamp});') != 't':
        raise RuntimeError('could not update durable admission')
    if until is not None:
        write(grant, str(min(int(time.time()) + 70, until)) + '\n')


def fence(repo, tips):
    before = tips[OWNER]
    if before:
        fetch_refs(repo, [OWNER])
    replacement = owner_commit(repo, before)
    try:
        git(repo, 'push', '--quiet', f'--force-with-lease={OWNER}:{before or ""}', 'origin', f'{replacement}:{OWNER}')
    except subprocess.SubprocessError:
        pass
    if remote_tips(repo, require_owner=False)[OWNER] != replacement:
        raise RuntimeError('could not fence the previous publisher')
    return replacement


def fetch_refs(repo, refs, *, depth=1, timeout=35):
    # Give Git and its transport a chance to release shallow.lock on timeout.
    # SIGKILL of just the parent can strand both the lock and a descendant.
    command = ['git', '-C', str(repo), 'fetch', '--quiet', '--no-tags', '--no-write-fetch-head',
               f'--depth={depth}', 'origin', *refs]
    result = subprocess.run(['timeout', '-k', '5', str(timeout), *command], stderr=subprocess.PIPE,
                            text=True, errors='replace', env=dict(os.environ, LC_ALL='C'))
    if result.stderr:
        sys.stderr.write(result.stderr)
    if result.returncode in (124, 137, -9):
        raise subprocess.TimeoutExpired(command, timeout)
    result.check_returncode()


def local_commits(repo, oids):
    ordered = sorted(oids)
    if not ordered:
        return set()
    if any(not OID.fullmatch(oid) for oid in ordered):
        raise ValueError('invalid publication object')
    records = git(repo, '--no-lazy-fetch', 'cat-file', '--batch-check=%(objectname) %(objecttype)',
                  data='\n'.join(ordered) + '\n').splitlines()
    return {oid for oid, record in zip(ordered, records, strict=True) if record == f'{oid} commit'}


def fetch_inputs(repo, tip_refs, refs):
    # A pull ref can disappear between review and fetch. Git names it precisely.
    # Retry all its neighbours together once before using the bounded fallback.
    for _ in range(2):
        requested = tip_refs + sorted(refs)
        if not requested:
            return
        try:
            fetch_refs(repo, requested)
            return
        except subprocess.CalledProcessError as err:
            if not refs or (repo / '.git/shallow.lock').exists():
                raise
            missing = re.search(r"^fatal: couldn't find remote ref (refs/pull/[1-9][0-9]*/head)$",
                                err.stderr or '', re.MULTILINE)
            if not missing or missing[1] not in refs:
                break
            refs = refs - {missing[1]}
    if tip_refs:
        fetch_refs(repo, tip_refs)
    for item in sorted(refs)[:4]:
        try:
            fetch_refs(repo, [item])
        except subprocess.CalledProcessError:
            if (repo / '.git/shallow.lock').exists():
                raise


def import_review_objects(repo, root, missing):
    """Copy exact commits from local checkouts in one shallow pack before going to GitHub.

    Only the temporary bare repository borrows object stores. No worker refs,
    configuration, hooks or paths from review rows enter the publisher.
    """
    if not missing or len(missing) > 129 or not all(OID.fullmatch(oid) for oid in missing):
        return set()
    root = root.resolve()
    stores = []
    for name in ['base', *(f'base_{i}' for i in range(1, 57))]:
        objects = root / name / '.git' / 'objects'
        if (objects.is_dir() and objects.resolve() == objects
                and not (objects / 'info/alternates').is_symlink()
                and not (objects / 'info/alternates').exists()):
            stores.append(objects)
    if not stores or any(c in str(root) for c in '\r\n'):
        return set()
    with TemporaryDirectory(dir=repo.parent, prefix='review-pack-') as tmp:
        stage = Path(tmp)
        git(stage, 'init', '--bare', '--quiet', '--template=', timeout=3)
        (stage / 'objects/info/alternates').write_text(''.join(f'{path}\n' for path in stores))
        found = local_commits(stage, missing)
        if not found:
            return set()
        refs = []
        for oid in sorted(found):
            ref = f'refs/heads/{oid}'
            (stage / ref).write_text(oid + '\n')
            refs.append(ref)
        (stage / 'shallow').write_text(''.join(f'{oid}\n' for oid in sorted(found)))
        result = subprocess.run([
            'timeout', '-k', '2', '12', 'git', '--no-lazy-fetch', '-C', repo,
            '-c', 'protocol.allow=never', '-c', 'protocol.file.allow=always',
            'fetch', '--quiet', '--depth=1', '--no-tags', '--no-write-fetch-head',
            '--no-recurse-submodules', stage.as_uri(), *refs], capture_output=True)
        if result.returncode:
            return set()
    return local_commits(repo, found)


def checkout_inputs(repo, tips, candidates, root=None):
    required = {oid for oid in tips.values() if oid}
    for row in candidates:
        required.update((row['head'], row['checked_base']))
    present = local_commits(repo, required)
    # The checked revisions and main are immutable inputs to preparation only.
    # Both planning and the final locked push still require live GitHub evidence.
    reusable = {tips[MAIN]} | {row[k] for row in candidates for k in ('head', 'checked_base')}
    if root is not None and reusable - present:
        try:
            copied = import_review_objects(repo, root, reusable - present)
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError):
            copied = set()
        if copied:
            print(f'durable writer: local objects {len(copied)}/{len(reusable - present)}', flush=True)
            present.update(copied)
    tip_refs = [ref for ref in REFS if tips[ref] and tips[ref] not in present]
    refs = set()
    for row in candidates:
        if row['head'] not in present:
            refs.add(f"refs/pull/{row['pr']}/head")
        if row['checked_base'] not in present:
            refs.add(row['checked_base'])
    if tip_refs or refs:
        fetch_inputs(repo, tip_refs, refs)
        present.update(local_commits(repo, required - present))
    if any(oid and oid not in present for oid in tips.values()):
        raise RuntimeError('publication refs changed during fetch')
    if git(repo, 'rev-parse', 'HEAD', '--symbolic-full-name', 'HEAD').splitlines() != [tips[MAIN], 'HEAD']:
        # SIGKILL of the Git parent can leave its index locked. Give the whole
        # process group SIGTERM and time to release locks before escalating.
        command = ['git', '-C', str(repo), 'switch', '--quiet', '--detach', tips[MAIN]]
        result = subprocess.run(['timeout', '-k', '10', str(SWITCH_SECONDS), *command])
        if result.returncode in (124, 137, -9):
            raise subprocess.TimeoutExpired(command, SWITCH_SECONDS)
        result.check_returncode()
    return [row for row in candidates if row['head'] in present and row['checked_base'] in present]


def return_to_review(root, rows):
    if not rows:
        return
    for row in rows:
        restore_request(root, row)
    ids = ','.join(str(int(row['id'])) for row in rows)
    if store(f'SET synchronous_commit = on;\nSELECT merger_handoff.return_to_review(ARRAY[{ids}]::bigint[]);') != 't':
        raise RuntimeError('writer still owns these reviews')
    print(f'{datetime.now(timezone.utc):%H:%M:%S} durable writer: returned {len(rows)} checked reviews', flush=True)


def scan_candidates(rows, width, blockers, deferred, presence=None, trace=None):
    seen_paths, eligible = set(), []
    scanned = blocked = 0
    presence = presence or {}
    for row in rows[:SCAN_LIMIT]:
        scanned += 1
        if row['path'] in seen_paths:
            continue
        # A younger sibling cannot take the place of a deferred first row.
        seen_paths.add(row['path'])
        retry = Revision(row['pr'], row['head']) in deferred
        blocker = first_writer_blocker(blockers, row['pr'], row['path'], presence)
        if trace is not None:
            before = first_writer_blocker(blockers, row['pr'], row['path'], {}, use_checked_problem=False)
            trace.append(dict(pr=row['pr'], head=row['head'], path=row['path'],
                              result='retry' if retry else 'order' if blocker else 'selected',
                              before=before._asdict() if before else None,
                              after=blocker._asdict() if blocker else None))
        if retry or blocker:
            blocked += 1
            continue
        eligible.append(row)
        if len(eligible) == width:
            return eligible, scanned, blocked, 'full'
    return eligible, scanned, blocked, 'scan-limit' if scanned < len(rows) else 'queue-exhausted'


def writer_spacing(command, *args, timeout):
    # The publisher owns its reservation and holds the main lock during both checks.
    return subprocess.run(['bash', '-c', 'source "$1" && shift && "$@"', '_',
                           Path(__file__).resolve().with_name('merger_spacing.sh'), command, *args],
                          timeout=timeout, env=dict(os.environ, OMA_WRITER_SPACING='1', OMA_WRITER_RECONCILING='1'))


def pacing_ready():
    return writer_spacing('writer_pacing_ready', timeout=5).returncode == 0


def locked_transport(repo, *args):
    writer_spacing('writer_transport', 'timeout', '-k', '3', '35', 'git', '-C', repo, *args,
                   timeout=45).check_returncode()


class Publisher:
    def __init__(self, root, order_directory, repo, github_repo, deadline, main_lock, read, pacing, transport):
        self.root, self.order_directory, self.repo = root, order_directory, repo
        self.github_repo, self.deadline, self.main_lock = github_repo, deadline, main_lock
        self.read, self.pacing, self.transport = read, pacing, transport
        self.owner = None
        self.possible_owner = None
        self.reconciliation = False
        self.prepared = None
        self.validated_inputs = set()
        self.deferred = {}
        self.last_scan = None
        self.path_presence = {}
        self.last_selection = None

    def tick(self):
        root, repo = self.root, self.repo
        next_push = root / 'writer-next-push'
        config = control(root, self.deadline)
        paused = (root / 'budget_low').exists()
        rows = waiting()
        plan = current_plan()
        if (root / 'writer-stop').exists() or (repo.parent / 'fetch-lock-seen').exists():
            config = None
        if config is None or paused or plan:
            next_push.unlink(missing_ok=True)
            admission(root)
            rows = waiting()  # Offers may have committed before admission closed.
        if not (config or rows or plan or self.owner):
            (root / 'writer-has-claims').unlink(missing_ok=True)
            if store('SELECT merger_handoff.cooled_down();') == 't':
                (root / 'writer-block-main').unlink(missing_ok=True)
            return
        tips = remote_tips(repo, require_owner=False)
        if plan:
            # A restart blocks ordinary publication until this attempt is
            # reconciled or fenced. The local clock also covers a lost reply.
            (root / 'writer-block-main').touch()
            with exclusive(self.main_lock) as locked:
                if not locked:
                    return
                if reconcile(repo, plan, tips):
                    self.owner = tips[OWNER]
                    restore_completed(root)
                else:
                    if tips[OWNER] in (plan['owner_before'], plan['owner_after']):
                        if self.owner and self.owner != tips[OWNER]:
                            raise RuntimeError('publisher lost ownership')
                        self.owner = fence(repo, tips)
                        tips = remote_tips(repo)
                        if reconcile(repo, plan, tips):
                            restore_completed(root)
                            self.reconciliation = True
                            return
                    elif self.owner not in (None, tips[OWNER], plan['owner_before']):
                        raise RuntimeError('publisher lost ownership')
                    else:
                        self.owner = tips[OWNER]
                    if store(f"SELECT merger_handoff.release_fenced({literal(self.owner)}, "
                             f"{literal(tips[JOURNAL]) if tips[JOURNAL] else 'NULL'});") != 't':
                        return
                self.reconciliation = True
            return
        if self.possible_owner and tips[OWNER] == self.possible_owner:
            # The commit may have been confirmed even if the reply was lost.
            if store('SELECT merger_handoff.cooled_down();') != 't':
                return
            restore_completed(root)
            self.owner = self.possible_owner
        self.possible_owner = None
        if self.reconciliation and store('SELECT merger_handoff.cooled_down();') != 't':
            return
        self.reconciliation = False
        (root / 'writer-block-main').unlink(missing_ok=True)
        if config is None:
            return_to_review(root, rows)
            (root / 'writer-has-claims').unlink(missing_ok=True)
            self.owner = None
            self.prepared = None
            self.validated_inputs.clear()
            return
        if paused:
            return
        width, until = config
        if self.owner and self.owner != tips[OWNER]:
            raise RuntimeError('publisher lost ownership')
        if self.owner is None:
            self.owner = fence(repo, tips)
            tips[OWNER] = self.owner
        (root / 'writer-has-claims').touch()
        admission(root, until)
        if not rows:
            next_push.unlink(missing_ok=True)
            return
        blockers = writer_blockers(root, self.order_directory, rows)
        now = time.monotonic()
        self.deferred = {member: expires for member, expires in self.deferred.items() if expires > now}
        eligible, _, blocked, _ = scan_candidates(rows, width, blockers, self.deferred, self.path_presence)
        if blocked and len(eligible) < width:
            writer_paths.refresh(self.github_repo, blockers, rows[:SCAN_LIMIT], self.path_presence)
        trace = []
        eligible, scanned, blocked, stop = scan_candidates(rows, width, blockers, self.deferred, self.path_presence, trace)
        if trace != self.last_selection:
            write(root / 'writer-selection.json', json.dumps(dict(at=int(time.time()), rows=trace)) + '\n')
            self.last_selection = trace
        scan = (len(eligible), width, scanned, blocked, stop)
        if scan != self.last_scan:
            print(f'durable writer: selection {len(eligible)}/{width}, scanned={scanned} '
                  f'blocked={blocked}, stop={stop}', flush=True)
            self.last_scan = scan
        key = (tips, [review_inputs(row) for row in eligible])
        if self.prepared and self.prepared[0] == key:
            prepared = self.prepared[1]
        elif eligible:
            fetched = checkout_inputs(repo, tips, eligible, root)
            returned = [row for row in eligible if row not in fetched]
            with TemporaryDirectory(dir=repo.parent) as directory:
                prepared = prepare(repo, self.github_repo, tips, fetched, self.read, lambda _: True, {},
                                   Path(directory), returned, self.validated_inputs) if fetched else None
            return_to_review(root, returned)
            self.prepared = (key, prepared) if prepared else None
            if prepared:
                print(f'durable writer: prepared {len(prepared[1])}/{len(eligible)} selected reviews', flush=True)
        else:
            prepared = None
        if not prepared:
            next_push.unlink(missing_ok=True)
            return
        plan, members = prepared
        # Give a ready group a brief opportunity to claim the next window.
        # A stalled publisher's reservation expires without intervention.
        write(next_push, f'{min(until, int(time.time()) + 16)}\n')
        with exclusive(self.main_lock) as writer, exclusive(root / 'writer-dispatch.lock') as dispatch:
            if (not writer or not dispatch or not self.pacing() or config != control(root, self.deadline)
                    or (root / 'writer-stop').exists()):
                return
            # A new ordinary admission cannot reserve a path between this
            # snapshot and the transport. Older DB claims are checked by stage().
            blockers = writer_blockers(root, self.order_directory, waiting())
            deferred = []
            with publication_attempt(root):
                self.prepared = None  # Rebuild if a final exact-head read refused a member.
                self.possible_owner = plan['owner_after']
                if publish(repo, self.github_repo, plan, members, root, self.read,
                           lambda row: writer_turn_clear(blockers, row['pr'], row['path'], self.path_presence),
                           self.transport, deferred):
                    self.owner = plan['owner_after']
                    self.possible_owner = None
                    restore_completed(root)
                    stamp = datetime.now(timezone.utc).strftime('%H:%M:%S')
                    print(f'{stamp} durable writer: {len(members)} merges confirmed at {plan["main_after"]}', flush=True)
            if deferred:
                retry_at = time.monotonic() + 30
                self.deferred.update(dict.fromkeys(deferred, retry_at))
                print(f'durable writer: deferred {len(deferred)} members after final eligibility check', flush=True)
            next_push.unlink(missing_ok=True)


@contextmanager
def publication_attempt(root):
    flag = root / 'writer-block-main'
    flag.touch()
    try:
        yield
    finally:
        # A lost SQL reply may have staged the attempt. Check while still
        # holding the writer lock before opening ordinary publication.
        if not current_plan():
            flag.unlink()


def replace_locked_checkout(root, repo, deadline):
    # This publisher is synchronous and owns its checkout. A leftover lock
    # between ticks may still belong to a Git child. Leave that copy intact.
    marker = repo.parent / 'fetch-lock-seen'
    if marker.exists():
        return False
    lock = next((name for name in ('shallow.lock', 'index.lock') if (repo / '.git' / name).exists()), None)
    if not lock:
        return False
    plan = current_plan()
    if not plan and not control(root, deadline):
        return False
    if plan:
        (root / 'writer-block-main').touch()
    admission(root)
    marker.touch()
    print(f'durable writer: private Git {lock} persisted between ticks; restarting publisher', flush=True)
    return True


if __name__ == '__main__':
    root, order_dir, repo, github_repo, deadline = sys.argv[1:]
    root, repo = Path(root), Path(repo)
    write(root / 'writer-selection.json', json.dumps(dict(at=int(time.time()), rows=[])) + '\n')
    publisher = Publisher(root, Path(order_dir), repo, github_repo, int(deadline), Path('/tmp/oma-git-merge-main.lock'),
                          lambda members: publication_guard.github_state(github_repo, members, allow_missing=True),
                          pacing_ready, lambda *args: locked_transport(repo, *args))
    while time.time() < publisher.deadline:
        try:
            if replace_locked_checkout(root, repo, publisher.deadline):
                break
            publisher.tick()
        except subprocess.TimeoutExpired as error:
            (root / 'writer-publisher-ready').unlink(missing_ok=True)
            # Report only known verbs. Commands and remote URLs may contain credentials.
            verbs = ('switch', 'status', 'fetch', 'ls-remote', 'cat-file', 'ls-tree', 'diff', 'log', 'push')
            verb = next((v for v in verbs if isinstance(error.cmd, (list, tuple)) and v in error.cmd), 'subprocess')
            print(f'durable writer deferred (timeout: {verb} after {error.timeout}s)', flush=True)
        except (OSError, ValueError, KeyError, TypeError, RuntimeError, subprocess.SubprocessError) as error:
            (root / 'writer-publisher-ready').unlink(missing_ok=True)
            print(f'durable writer deferred ({type(error).__name__})', flush=True)
        if (root / 'writer-stop').exists():
            break
        time.sleep(5)
