"""Exercise the dedicated publisher against a disposable remote."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

TOOLS = Path(__file__).resolve().parents[1] / 'tools'
sys.path.insert(0, str(TOOLS))
import writer_publish as writer
from merger_turn import WriterTurn


class PublisherTest(unittest.TestCase):
    github = 'fixture/repository'

    def setUp(self):
        temporary = TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.repo = self.root / 'base'
        self.remote = self.root / 'remote.git'
        writer.git(self.root, 'init', '-q', '-b', 'main', self.repo)
        writer.git(self.root, 'init', '-q', '--bare', '-b', 'main', self.remote)
        self.git('config', 'user.name', 'Writer test')
        self.git('config', 'user.email', 'writer@example.test')
        self.git('remote', 'add', 'origin', self.remote.as_uri())
        (self.repo / 'tools').mkdir()
        for name in ('lint.py', 'prooflen.py', 'group_commits.py'):
            shutil.copy(TOOLS / name, self.repo / 'tools' / name)
        (self.repo / 'tools/merge_by_git').touch()
        (self.repo / 'data').mkdir()
        (self.repo / 'data/catalog.json').write_text(json.dumps({'problems': [
            dict(id=f'known{pr}', kind='known', module='Example', decl='Example.target') for pr in (1, 2, 3)]}))
        self.git('add', '.')
        self.git('commit', '-qm', 'main')
        self.main = self.git('rev-parse', 'HEAD')
        tree = self.git('mktree', data='')
        owner = self.git('commit-tree', tree, '-m', 'owner')
        self.git('push', '-q', 'origin', f'{self.main}:{writer.MAIN}', f'{owner}:{writer.OWNER}')
        self.tips = writer.remote_tips(self.repo)
        self.rows = []
        for pr in (1, 2, 3):
            self.git('switch', '-q', '--detach', self.main)
            path = f'proofs/known{pr}.lean'
            file = self.repo / path
            file.parent.mkdir(exist_ok=True)
            file.write_text('import Example\n\ntheorem OMA.solution : type_of% @Example.target := by\n  exact?\n')
            self.git('add', path)
            self.git('commit', '-qm', f'proof {pr}')
            head = self.git('rev-parse', 'HEAD')
            self.rows.append(dict(id=pr, pr=pr, head=head, path=path, mode='new', checked_base=self.main,
                                  policy_tree=self.git('rev-parse', f'{self.main}:tools'),
                                  blob=self.git('rev-parse', f'{head}:{path}')))
        self.git('switch', '-q', 'main')

    def setup_handoff(self):
        shared = self.root / 'base/.github'
        shared.mkdir()
        (self.root / 'done').mkdir()
        (self.root / 'review-rows').mkdir()
        order = self.root / 'order'
        order.mkdir()
        deadline = int(time.time()) + 300
        (shared / 'merger-dedicated-writer').write_text(f'use 8 {deadline} 32\n')
        (shared / 'merger-review-order').write_text(f'use {deadline}\n')
        private = self.root / 'publisher/base'
        shutil.copytree(self.repo, private)
        for row in self.rows:
            row['queue_row'] = f"{100+row['pr']}\t{row['head']}\t1\turl\ttime\tsuccess\tcheck-proof #{row['pr']}"
            self.git('push', '-q', 'origin', f"{row['head']}:refs/pull/{row['pr']}/head")
        return private, order, deadline

    def git(self, *args, **kwargs):
        return writer.git(self.repo, *args, **kwargs)

    def read(self, members, missing=None):
        state = {f'p{member.pr}': dict(number=member.pr, state='OPEN', isDraft=False,
                                      baseRefName='main', headRefOid=member.head) for member in members}
        reply = dict(data=dict(repository=dict(nameWithOwner=self.github,
                         ref=dict(name='main', target=dict(oid=self.main)), **state)))
        if missing is not None and f'p{missing}' in state:
            reply['data']['repository'][f'p{missing}'] = None
            reply['errors'] = [dict(type='NOT_FOUND', path=['repository', f'p{missing}'])]
        return reply

    def test_sparse_validation_checks_pinned_incumbents_and_restores_the_worktree(self):
        row = self.rows[0]
        path = self.repo / row['path']
        path.parent.mkdir(exist_ok=True)
        path.write_text(self.git('show', f"{row['head']}:{row['path']}") + '\n' + '  skip\n' * 100)
        self.git('add', row['path'])
        self.git('commit', '-qm', 'incumbent proof')
        main = self.git('rev-parse', 'HEAD')
        self.git('sparse-checkout', 'set', '--no-cone', '/*', '!/proofs/')
        self.assertFalse(path.exists())
        self.assertFalse(writer.inputs_match(self.repo, main, row))  # Existing file offered as new.
        self.assertTrue(writer.inputs_match(self.repo, main, dict(row, mode='replace')))
        same = dict(row, mode='replace', head=main, blob=self.git('rev-parse', f"{main}:{row['path']}"))
        self.assertFalse(writer.inputs_match(self.repo, main, same))
        self.assertTrue(writer.inputs_match(self.repo, main, self.rows[1]))
        self.assertFalse(path.exists())
        self.assertEqual(self.git('--no-optional-locks', 'status', '--porcelain'), '')

    def prepare(self):
        return writer.prepare(self.repo, self.github, self.tips, self.rows,
                              lambda members: self.read(members, missing=1), lambda row: True, {}, self.root)

    def test_publisher_rechecks_the_shared_push_gap_at_transport(self):
        private, _, _ = self.setup_handoff()
        config = self.repo / '.github/merger-push-gap'
        (private / '.github/merger-push-gap').write_text('90\n')
        (self.root / 'writer-block-main').touch()
        (self.root / 'writer-next-push').write_text(f'{int(time.time()) + 60}\n')
        config.write_text('90\n')
        clock = self.root / 'writer-clock'
        clock.write_text(f'{int(time.time()) - 120}\n')
        ref = 'refs/heads/pacing-test'
        with patch.dict(os.environ, GITHUB_WORKSPACE=str(self.root), OMA_WRITER_CLOCK=str(clock)):
            self.assertTrue(writer.pacing_ready())
            config.write_text('300\n')
            self.assertFalse(writer.pacing_ready())
            with self.assertRaises(subprocess.CalledProcessError) as refusal:
                writer.locked_transport(private, 'push', '-q', 'origin', f'{self.main}:{ref}')
            self.assertEqual(refusal.exception.returncode, 75)
            self.assertEqual(self.git('ls-remote', 'origin', ref), '')
            clock.write_text(f'{int(time.time()) - 300}\n')
            self.assertTrue(writer.pacing_ready())
            writer.locked_transport(private, 'push', '-q', 'origin', f'{self.main}:{ref}')
            self.assertEqual(self.git('ls-remote', 'origin', ref), f'{self.main}\t{ref}')
            self.assertFalse(writer.pacing_ready())

    def commit_fixture(self):
        self.git('add', '-A')
        self.git('commit', '-qm', 'change fixture')
        return self.git('rev-parse', 'HEAD')

    def test_checked_proof_survives_an_independent_library_addition(self):
        (self.repo / 'data/extra.json').write_text(json.dumps({'problems': [{'id': 'mo-target'}]}))
        before_statement = self.commit_fixture()
        statement = self.repo / 'statements/mo-target.lean'
        statement.parent.mkdir()
        statement.write_text('import Mathlib\nnamespace OMA.S_mo_target\n'
                             'theorem main : ∀ n : Nat, n + 0 = n := by sorry\nend OMA.S_mo_target\n')
        checked = self.commit_fixture()
        path = 'proofs/mo-target.lean'
        proof = self.repo / path
        proof.parent.mkdir(exist_ok=True)
        proof.write_text('import OMAStatements.S_mo_target\n\n'
                         'theorem OMA.solution : type_of% @OMA.S_mo_target.main := by\n  intro n\n  rfl\n')
        head = self.commit_fixture()
        row = dict(path=path, head=head, blob=self.git('rev-parse', f'{head}:{path}'), mode='new',
                   checked_base=checked, policy_tree=self.git('rev-parse', f'{checked}:tools'))
        self.git('switch', '-q', '--detach', checked)
        (self.repo / 'reductions').mkdir()
        (self.repo / 'reductions/mo-target.lean').write_text('import Mathlib\n')
        (self.repo / 'statements/another.lean').write_text('import Mathlib\n')
        current = self.commit_fixture()
        self.assertTrue(writer.inputs_match(self.repo, current, row))
        self.assertFalse(writer.inputs_match(self.repo, current, dict(row, checked_base=before_statement)))
        (self.repo / 'statements/mo_target.lean').write_text('import Mathlib\n')
        self.assertFalse(writer.inputs_match(self.repo, self.commit_fixture(), row))
        self.assertFalse(proof.exists())

    def test_changed_or_ambiguous_library_sources_require_review(self):
        library = self.repo / 'statements'
        library.mkdir()
        original = library / 'target.lean'
        original.write_text('import Mathlib\n')
        checked = self.commit_fixture()
        for change in ('edit', 'remove', 'rename', 'two aliases', 'symlink'):
            with self.subTest(change=change):
                self.git('switch', '-q', '--detach', checked)
                if change == 'edit':
                    original.write_text('import Mathlib\n-- updated\n')
                elif change == 'remove':
                    original.unlink()
                elif change == 'rename':
                    original.rename(library / 'renamed.lean')
                elif change == 'two aliases':
                    (library / 'next-item.lean').write_text('import Mathlib\n')
                    (library / 'next_item.lean').write_text('import Mathlib\n')
                else:
                    (library / 'alias.lean').symlink_to(original.name)
                self.assertIsNone(writer.independent_library_additions(self.repo, checked, self.commit_fixture()))

    def test_rebuilt_chain_is_verified_then_atomically_published(self):
        plan, rows = self.prepare()
        self.assertEqual([row['pr'] for row in rows], [2, 3])
        self.assertEqual(writer.remote_tips(self.repo), self.tips)
        self.assertFalse((self.repo / 'proofs/known2.lean').exists())
        with patch.object(writer, 'store', return_value='f') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, rows, self.root, self.read, lambda row: True))
            store.assert_called_once_with('SELECT merger_handoff.cooled_down();')
        with patch.object(writer, 'store', return_value='t') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, rows, self.root,
                                            lambda members: self.read(members, missing=2), lambda row: True))
            store.assert_called_once_with('SELECT merger_handoff.cooled_down();')
        with patch.object(writer, 'store', return_value='t') as store:
            self.assertTrue(writer.publish(self.repo, self.github, plan, rows, self.root, self.read, lambda row: True))
            self.assertEqual(store.call_count, 3)
        remote = writer.remote_tips(self.repo)
        self.assertEqual(remote, {writer.MAIN: plan['main_after'], writer.JOURNAL: plan['journal_after'],
                                  writer.OWNER: plan['owner_after']})
        before = self.main
        for row, member in zip(rows, plan['members'], strict=True):
            self.assertEqual(self.git('show', '-s', '--format=%P', member['merge']), f"{before} {row['head']}")
            self.assertEqual(self.git('diff', '--name-only', before, member['merge']), row['path'])
            self.assertEqual(self.git('rev-parse', f"{member['merge']}:{row['path']}"), row['blob'])
            before = member['merge']

    def test_growing_group_reuses_only_positive_checks_for_identical_inputs(self):
        validated = set()

        def selected(rows, missing=None):
            with TemporaryDirectory(dir=self.root) as directory:
                result = writer.prepare(self.repo, self.github, self.tips, rows,
                                        lambda members: self.read(members, missing), lambda _: True,
                                        {}, Path(directory), validated_inputs=validated)
            return [row['pr'] for row in result[1]] if result else []

        with patch.object(writer, 'inputs_match', wraps=writer.inputs_match) as checks:
            self.assertEqual(selected(self.rows[:1]), [1])
            self.assertEqual(selected(self.rows), [1, 2, 3])
            self.assertEqual(checks.call_count, 3)
            self.assertEqual(selected(self.rows, missing=2), [1, 3])
            self.assertEqual(checks.call_count, 3)
            changed = dict(self.rows[0], blob='a' * 40)
            self.assertEqual(selected([changed, self.rows[2]]), [3])
            self.assertEqual(selected([changed, self.rows[2]]), [3])
            self.assertEqual(checks.call_count, 5)
            self.git('commit', '--allow-empty', '-qm', 'move main')
            self.tips[writer.MAIN] = self.main = self.git('rev-parse', 'HEAD')
            self.assertEqual(selected(self.rows), [1, 2, 3])
            self.assertEqual(checks.call_count, 8)

    def test_private_transfer_survives_loss_of_source_and_still_needs_live_evidence(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        tips = {**self.tips, writer.OWNER: None}
        # No writes to the remote, including when a freshly read revision moved.
        with patch.object(writer, 'fetch_refs', side_effect=AssertionError('unexpected network')):
            self.assertEqual(writer.checkout_inputs(cold, tips, self.rows, self.root), self.rows)
        self.assertFalse((cold / '.git/objects/info/alternates').exists())
        self.assertFalse(list(self.root.glob('review-pack-*')))
        self.assertEqual(writer.git(cold, 'for-each-ref', '--format=%(refname)', 'refs/heads'), 'refs/heads/main')
        self.repo.rename(self.root / 'offline')
        for r in self.rows:
            self.assertEqual(writer.git(cold, '--no-lazy-fetch', 'rev-parse', r['head'] + ':' + r['path']), r['blob'])
            self.assertEqual(writer.git(cold, '--no-lazy-fetch', 'cat-file', '-t', r['blob']), 'blob')
        self.assertFalse(writer.publication_guard.eligible_chain(self.github, self.main,
            [writer.Revision(r['pr'], r['head']) for r in self.rows], lambda m: self.read(m, missing=2), set()))

    def test_mixed_slots_only_request_missing_inputs(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        slot = self.root / 'base_2'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), slot)
        writer.fetch_refs(slot, ['refs/pull/2/head'])
        self.repo.rename(self.root / 'unrelated')
        (self.root / 'base_1').symlink_to(self.root / 'unrelated')
        tips = {**self.tips, writer.OWNER: None}
        with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as remote:
            self.assertEqual(writer.checkout_inputs(cold, tips, self.rows, self.root), self.rows)
            remote.assert_called_once_with(cold, ['refs/pull/1/head', 'refs/pull/3/head'])

    def test_private_transfer_failure_uses_original_remote_path(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        with patch.object(writer, 'import_review_objects', side_effect=OSError('busy')), \
                patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as remote:
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows, self.root), self.rows)
            self.assertEqual(remote.call_count, 1)
        self.assertEqual(writer.import_review_objects(cold, self.root, {'../bad'}), set())

    def test_fetches_only_missing_commits_and_keeps_exact_heads(self):
        self.setup_handoff()
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as fetch:
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows[:2]), self.rows[:2])
            self.assertEqual(fetch.call_count, 1)
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows[:2]), self.rows[:2])
            self.assertEqual(fetch.call_count, 1)
            # The remaining advertised PR branch moved since the review.
            self.git('push', '-q', '--force', 'origin', f"{self.rows[0]['head']}:refs/pull/3/head")
            self.assertEqual(writer.checkout_inputs(cold, self.tips, self.rows), self.rows[:2])
            self.assertEqual(fetch.call_count, 2)

    def test_one_vanished_pull_ref_does_not_split_the_remaining_fetch(self):
        self.setup_handoff()
        rows = []
        refs = []
        for pr in range(10, 42):
            head = self.git('commit-tree', f'{self.main}^{{tree}}', '-p', self.main, '-m', f'PR {pr}')
            rows.append(dict(pr=pr, head=head, checked_base=self.main))
            if pr != 10:
                refs.append(f'{head}:refs/pull/{pr}/head')
        self.git('push', '-q', 'origin', *refs)
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', '--single-branch', self.remote.as_uri(), cold)
        with patch.object(writer, 'fetch_refs', wraps=writer.fetch_refs) as fetch:
            self.assertEqual(writer.checkout_inputs(cold, self.tips, rows), rows[1:])
        self.assertEqual(fetch.call_count, 2)
        self.assertEqual(set(fetch.call_args_list[0].args[1]) - set(fetch.call_args_list[1].args[1]),
                         {'refs/pull/10/head'})

    def test_interrupted_checkout_releases_its_index_and_can_retry(self):
        private, _, _ = self.setup_handoff()
        # Make the worktree need a switch, with every required object already local.
        writer.git(private, 'switch', '-q', '--detach', self.rows[0]['head'])
        bindir = self.root / 'slow-switch'
        bindir.mkdir()
        wrapper = bindir / 'git'
        real_git = shutil.which('git')
        wrapper.write_text('#!/bin/sh\n'
                           'if [ "$3" = switch ]; then\n'
                           '  marker="$2/.git/index.lock"\n'
                           '  trap \'rm -f "$marker"; exit 143\' TERM\n'
                           '  echo started > "$2/switch-started"\n'
                           '  touch "$marker"\n'
                           '  sleep 20\n'
                           'fi\n'
                           f'exec "{real_git}" "$@"\n')
        wrapper.chmod(0o755)
        with patch.dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ['PATH']), patch.object(writer, 'SWITCH_SECONDS', 2):
            with self.assertRaises(subprocess.TimeoutExpired):
                writer.checkout_inputs(private, self.tips, self.rows)
        self.assertTrue((private / 'switch-started').is_file())
        self.assertFalse((private / '.git/index.lock').exists())
        self.assertEqual(writer.checkout_inputs(private, self.tips, self.rows), self.rows)
        self.assertEqual(writer.git(private, 'rev-parse', 'HEAD'), self.main)

    def test_interrupted_shallow_fetch_can_retry(self):
        cold = self.root / 'cold'
        writer.git(self.root, 'clone', '-q', '--depth=1', self.remote.as_uri(), cold)
        self.git('commit', '--allow-empty', '-qm', 'advance main')
        self.git('push', '-q', 'origin', 'HEAD:refs/heads/main')
        # Stall the real server during pack transfer, after the client locks
        # its shallow file. Bound the fixture even if a broken client orphans it.
        hook = self.root / 'wait-test-pack'
        hook.write_text("""#!/bin/sh
count=0
while test ! -e "$FETCH_RESUME" && test "$count" -lt 100; do
    if test -f "$FETCH_LOCK"; then touch "$FETCH_OBSERVED"; fi
    count=$((count + 1))
    sleep 0.1
done
exec "$@"
""")
        hook.chmod(0o755)
        writer.git(cold, 'config', 'remote.origin.uploadpack',
                   'git -c uploadpack.packObjectsHook=wait-test-pack upload-pack')
        lock = cold / '.git/shallow.lock'
        observed, resume = self.root / 'observed', self.root / 'resume'
        with patch.dict(os.environ, PATH=str(self.root) + os.pathsep + os.environ['PATH'],
                        FETCH_LOCK=str(lock), FETCH_OBSERVED=str(observed), FETCH_RESUME=str(resume)):
            try:
                with self.assertRaises(subprocess.TimeoutExpired):
                    writer.fetch_refs(cold, [writer.MAIN], timeout=3)
            finally:
                resume.touch()
            self.assertTrue(observed.exists())
            self.assertFalse(lock.exists())
            writer.fetch_refs(cold, [writer.MAIN])
            self.assertEqual(writer.git(cold, 'cat-file', '-t', self.git('rev-parse', 'HEAD')), 'commit')

    def test_locked_checkout_stops_admission_and_returns_unstaged_reviews(self):
        private, order, deadline = self.setup_handoff()
        lock = private / '.git/shallow.lock'
        lock.write_text('owned by previous fetch\n')
        with self.assertRaises(subprocess.CalledProcessError):
            writer.fetch_refs(private, [writer.MAIN])
        grant = self.root / 'writer-publisher-ready'
        grant.write_text(str(deadline))
        publisher = writer.Publisher(self.root, order, private, self.github, deadline,
                                     self.root / 'main.lock', self.read, lambda: True, None)
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value=None),
              patch.object(writer, 'waiting', return_value=self.rows),
              patch.object(writer, 'return_to_review') as returned):
            self.assertTrue(writer.replace_locked_checkout(self.root, private, deadline))
            self.assertFalse(grant.exists())
            self.assertFalse(writer.replace_locked_checkout(self.root, private, deadline))
            publisher.tick()
            returned.assert_called_once_with(self.root, self.rows)
        self.assertEqual(lock.read_text(), 'owned by previous fetch\n')
        self.assertEqual(writer.remote_tips(private), self.tips)

    def test_locked_checkout_keeps_a_staged_push_fenced_after_expiry(self):
        private, _, _ = self.setup_handoff()
        (private / '.git/shallow.lock').touch()
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value={'main_after': self.main})):
            self.assertTrue(writer.replace_locked_checkout(self.root, private, 0))
        self.assertTrue((self.root / 'writer-block-main').exists())

    def test_index_lock_before_the_first_push_closes_admission(self):
        private, _, deadline = self.setup_handoff()
        grant = self.root / 'writer-publisher-ready'
        grant.write_text(str(deadline))
        lock = private / '.git/index.lock'
        lock.touch()
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value=None)):
            self.assertTrue(writer.replace_locked_checkout(self.root, private, deadline))
            self.assertFalse(writer.replace_locked_checkout(self.root, private, deadline))
        self.assertFalse(grant.exists())
        self.assertTrue(lock.exists())
        self.assertEqual(writer.remote_tips(private), self.tips)

    def test_unknown_older_turn_and_diff_cannot_authorize_a_plan(self):
        self.assertIsNone(writer.prepare(self.repo, self.github, self.tips, self.rows, self.read,
                                         lambda row: False, {}, self.root))
        (self.repo / 'data/catalog.json').write_text('{}')
        with self.assertRaisesRegex(ValueError, 'clean checkout'):
            self.prepare()

    def test_one_hour_control_obeys_merge_expiry_order_and_runner_deadline(self):
        _, _, deadline = self.setup_handoff()
        shared = self.root / 'base/.github'
        flag = shared / 'merger-dedicated-writer'
        flag.write_text('use 16 pr-37 32\n')
        cache = self.root / 'writer-pr-37.until'
        self.assertIsNone(writer.control(self.root, deadline))
        cache.write_text(f'{deadline + 60}\n')
        self.assertEqual(writer.control(self.root, deadline - 10), (32, deadline - 10))
        self.assertEqual(writer.control(self.root, deadline + 90), (32, deadline))
        cache.write_text(f'{deadline - 30}\n')
        self.assertEqual(writer.control(self.root, deadline), (32, deadline - 30))
        with patch.object(writer.time, 'time', return_value=deadline - 30):
            self.assertIsNone(writer.control(self.root, deadline))
        flag.unlink()
        self.assertIsNone(writer.control(self.root, deadline))

    def test_disabling_git_writer_stops_durable_admission_and_publication(self):
        _, _, deadline = self.setup_handoff()
        self.assertEqual(writer.control(self.root, deadline), (32, deadline))
        self.git('rm', '-q', 'tools/merge_by_git')
        self.git('commit', '-qm', 'disable git writer')
        self.tips[writer.MAIN] = self.main = self.git('rev-parse', 'HEAD')
        self.assertIsNone(writer.control(self.root, deadline))
        plan = {f'{name}_{phase}': self.tips[ref] for name, ref in
                (('main', writer.MAIN), ('journal', writer.JOURNAL), ('owner', writer.OWNER))
                for phase in ('before', 'after')}
        with patch.object(writer, 'store') as store:
            self.assertFalse(writer.publish(self.repo, self.github, plan, self.rows, self.root,
                                            self.read, lambda row: True))
        store.assert_not_called()

    def test_ordinary_turn_blocks_only_its_own_file(self):
        _, order, _ = self.setup_handoff()
        older = order / '0001.lock'
        older.touch()
        older.with_suffix('.lock.row').write_text('80.1\n')
        older.with_suffix('.lock.path').write_text('proofs/known2.lean\n')
        pr_dir = self.root / 'review-rows/.pr'
        pr_dir.mkdir()
        (pr_dir / '80.1').write_text('1\n')
        (pr_dir.parent / '80.1').write_text(f"80\t{'a'*40}\t1\turl\ttime\tsuccess\tcheck-proof #1\n")
        blockers = writer.writer_blockers(self.root, order, [])
        self.assertFalse(writer.writer_turn_clear(blockers, 2, 'proofs/known2.lean'))
        self.assertTrue(writer.writer_turn_clear(blockers, 2, 'proofs/known3.lean'))
        self.assertEqual(writer.scan_candidates(self.rows, 2, blockers, set()),
                         ([self.rows[0], self.rows[2]], 3, 1, 'full'))
        older.with_suffix('.lock.path').unlink()
        blockers = writer.writer_blockers(self.root, order, [])
        self.assertFalse(writer.writer_turn_clear(blockers, 2, 'proofs/known3.lean'))

    def test_scan_fills_past_blocked_files_and_preserves_first_sibling(self):
        rows = [dict(pr=n, head=f'{n:040x}', path=f'proofs/{n}.lean') for n in range(1, 66)]
        blocked = [WriterTurn(0, row['path']) for row in rows[:31]]
        deferred = {writer.Revision(rows[31]['pr'], rows[31]['head'])}
        rows.insert(32, dict(pr=100, head='a' * 40, path=rows[31]['path']))
        self.assertEqual(writer.scan_candidates(rows, 32, blocked, deferred),
                         (rows[33:65], 65, 32, 'full'))
        self.assertEqual(writer.scan_candidates(rows[:36], 32, blocked, deferred),
                         (rows[33:36], 36, 32, 'queue-exhausted'))
        with patch.object(writer, 'SCAN_LIMIT', 35):
            self.assertEqual(writer.scan_candidates(rows, 32, blocked, deferred),
                             (rows[33:35], 35, 32, 'scan-limit'))

    def test_unknown_older_reviews_only_reserve_files_their_exact_heads_can_contain(self):
        _, order, _ = self.setup_handoff()
        prior = self.rows[0]
        journal = self.root / 'review-rows'
        row = f"51\t{prior['head']}\t1\turl\ttime\tsuccess\tlegacy"
        (journal / '51.1').write_text(row + '\n')
        lease = order / '0001.lock'
        lease.touch()
        Path(str(lease) + '.row').write_text('51.1\n')
        lookup = {}
        def read(repo, pairs):
            self.assertEqual(repo, self.github)
            return {(head, path): bool(self.git('ls-tree', head, '--', path)) for head, path in pairs}
        for source in ('live', 'saved'):
            turns = writer.writer_blockers(self.root, order, [])
            self.assertEqual(turns, [WriterTurn(0, '', '51.1', prior['head'], source)])
            self.assertFalse(writer.writer_turn_clear(turns, 12, self.rows[1]['path']))
            writer.writer_paths.refresh(self.github, turns, self.rows, lookup, read)
            trace = []
            selected, _, blocked, _ = writer.scan_candidates(self.rows, 32, turns, set(), lookup, trace)
            self.assertEqual(selected, self.rows[1:])
            self.assertEqual(blocked, 1)
            self.assertTrue(all(r['before']['key'] == '51.1' for r in trace))
            self.assertEqual([r['result'] for r in trace], ['order', 'selected', 'selected'])
            self.assertFalse(writer.writer_turn_clear(turns, 12, prior['path'], lookup))
            lease.unlink(missing_ok=True)
        pending = [dict(queue_row=row)]
        self.assertEqual(writer.writer_blockers(self.root, order, pending), [])
        # A new predecessor appearing at the final locked check cannot reuse evidence for an older head.
        self.assertFalse(writer.writer_turn_clear([WriterTurn(0, '', '52.1', self.rows[2]['head'])],
                                                  12, self.rows[1]['path'], lookup))

    def test_live_batch_verdict_releases_other_problems_before_the_exact_file_is_known(self):
        _, order, _ = self.setup_handoff()
        lease = order / '0001.lock'
        lease.write_text(json.dumps(dict(verdict='accepted', problem='mo-first')))
        Path(str(lease) + '.row').write_text('51.1\n')
        (self.root / 'review-rows' / '51.1').write_text(f"51\t{'a'*40}\t1\turl\ttime\tsuccess\tlegacy\n")
        turns = writer.writer_blockers(self.root, order, [])
        others = [dict(pr=n, head=f'{n:040x}', path=f'proofs/other-{n}.lean') for n in range(1, 64)]
        siblings = [dict(pr=64+i, head='b'*40, path=f'{folder}/mo-first.lean')
                    for i, folder in enumerate(('proofs', 'statements', 'reductions'))]
        trace = []
        selected, _, blocked, _ = writer.scan_candidates(others+siblings, 100, turns, set(), trace=trace)
        self.assertEqual((selected, blocked), (others, 3))
        self.assertTrue(all(r['before'] and not r['after'] for r in trace[:63]))
        writer.writer_paths.refresh(self.github, turns, others, {}, lambda *_: self.fail('unnecessary GitHub read'))
        # Re-read live leases just as the final publication does. A different
        # or unreadable acceptance cannot inherit the earlier worker's scope.
        lease.write_text('{"verdict":"accepted","problem":')
        turns = writer.writer_blockers(self.root, order, [])
        self.assertFalse(any(writer.writer_turn_clear(turns, r['pr'], r['path']) for r in others))
        Path(str(lease) + '.path').write_text('proofs/mo-first.lean\n')
        turns = writer.writer_blockers(self.root, order, [])
        self.assertFalse(writer.writer_turn_clear(turns, 100, siblings[0]['path']))
        self.assertTrue(writer.writer_turn_clear(turns, 100, siblings[1]['path']))

    def test_absence_needs_the_requested_repository_commit_and_an_explicit_path_response(self):
        head, path = self.rows[0]['head'], self.rows[1]['path']
        head_data = {'__typename': 'Commit', 'oid': head}
        data = dict(nameWithOwner=self.github, h0=head_data, f0=None)
        parse = lambda response: writer.writer_paths.parse_files(self.github, [(head, path)], {head:'h0'}, response)
        self.assertEqual(parse({'data': {'repository': data}}), {(head,path):False})
        for invalid in (dict(data,nameWithOwner='other/repo'), dict(data,h0=None),
                        dict(data,h0={'__typename':'Commit','oid':'0'*40}), dict(data,f0={}),
                        {k:v for k,v in data.items() if k!='f0'}):
            self.assertEqual(parse({'data':{'repository':invalid}}), {})
        self.assertEqual(parse({'data':{'repository':data},'errors':[{'type':'RATE_LIMITED'}]}), {})
        self.assertEqual(parse({'data':{'repository':dict(data,f0={'oid':'a'*40})}}), {(head,path):True})

    def test_failed_final_members_leave_other_files_publishable(self):
        private, order, deadline = self.setup_handoff()
        calls = []

        def read(members):
            calls.append([member.pr for member in members])
            if len(calls) == 2:
                changed = self.read(members, missing=1)
                changed['data']['repository']['p2']['headRefOid'] = 'a' * 40
                return changed
            return self.read(members)

        publisher = writer.Publisher(self.root, order, private, self.github, deadline,
                                     self.root / 'main.lock', read, lambda: True, None)
        with (patch.object(writer, 'store', return_value='t'),
              patch.object(writer, 'current_plan', return_value=None),
              patch.object(writer, 'waiting', return_value=self.rows),
              patch.object(writer, 'restore_completed')):
            publisher.tick()
            fenced = writer.remote_tips(private)
            self.assertEqual(fenced[writer.MAIN], self.main)
            self.assertIsNone(fenced[writer.JOURNAL])
            self.assertEqual({member.pr for member in publisher.deferred}, {1, 2})
            publisher.tick()
        self.assertEqual(calls, [[1, 2, 3], [1, 2, 3], [3], [3]])
        after = writer.remote_tips(private)
        self.assertEqual(writer.git(private, 'diff', '--name-only', self.main, after[writer.MAIN]),
                         self.rows[2]['path'])

    @unittest.skipUnless(os.environ.get('OMA_TEST_WRITER_LIFECYCLE_DB') == '1', 'requires isolated Postgres fixture')
    def test_process_replacement_after_lost_push_and_confirmation_reply(self):
        private, order, deadline = self.setup_handoff()
        from writer_admission import offer, review_state, snapshot

        def transport(*args):
            # While metadata and transport run, ordinary admission must wait.
            with writer.exclusive(self.root / 'writer-dispatch.lock') as acquired:
                self.assertFalse(acquired)
            writer.git(private, *args)
            raise subprocess.TimeoutExpired('git push', 35)

        def publisher(send, checkout=private):
            return writer.Publisher(self.root, order, checkout, self.github, deadline, self.root / 'main.lock',
                                    self.read, lambda: True, send)

        original = publisher(transport)
        original.tick()
        self.assertTrue((self.root / 'writer-publisher-ready').is_file())
        for row in self.rows:
            self.assertEqual(offer(row, 8), 'acknowledged')

        real_store = writer.store

        def missed_reply(sql):
            if 'merger_handoff.confirm(' in sql:
                raise RuntimeError('database reply unavailable')
            return real_store(sql)

        with patch.object(writer, 'store', side_effect=missed_reply):
            with self.assertRaisesRegex(RuntimeError, 'database reply unavailable'):
                original.tick()
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertIsNotNone(writer.current_plan())
        self.assertFalse(list((self.root / 'done').glob('pr.*')))

        # The successor inspects the actual Git receipts before permitting a
        # second attempt or any ordinary writer to reuse the cooldown.
        lock = private / '.git/index.lock'
        lock.touch()
        with self.assertRaises(subprocess.CalledProcessError):
            writer.git(private, 'switch', '--quiet', '--detach', self.main)
        self.assertTrue(writer.replace_locked_checkout(self.root, private, deadline))
        self.assertTrue(lock.exists())
        replacement = self.root / 'replacement/base'
        shutil.copytree(self.repo, replacement)
        successor = publisher(lambda *_: self.fail('recovery opened transport'), replacement)
        successor.tick()
        self.assertIsNone(writer.current_plan())
        self.assertEqual(real_store('SELECT merger_handoff.cooled_down();'), 'f')
        self.assertTrue((self.root / 'writer-block-main').exists())
        self.assertEqual(len(list((self.root / 'done').glob('pr.*'))), 3)
        for row in self.rows:
            self.assertEqual(review_state(row['pr'], row['head']), 'merged')
        self.assertEqual(real_store('SELECT count(*) FROM merger_handoff.credit;'), '3')

        cold = self.root / 'cold-runner'
        (cold / 'done').mkdir(parents=True)
        (cold / 'review-rows').mkdir()
        snapshot(cold, restore=True)
        self.assertEqual(len(list((cold / 'done').glob('pr.*'))), 3)
        self.assertFalse(list((cold / 'review-rows').iterdir()))

        extra = self.rows[0] | {'pr': 5, 'queue_row': self.rows[0]['queue_row'].replace('101\t', '105\t', 1)}
        writer.admission(self.root, deadline)
        self.assertEqual(offer(extra, 8), 'acknowledged')
        real_store("UPDATE merger_handoff.publisher SET settled_at = now() - interval '2 minutes', attempted_at = NULL;")
        (self.root / 'base/.github/merger-dedicated-writer').unlink()
        successor.tick()
        self.assertFalse((self.root / 'writer-publisher-ready').exists())
        self.assertFalse((self.root / 'writer-block-main').exists())
        self.assertEqual(review_state(5, extra['head'], extra['path']), 'ordinary')
        self.assertEqual((self.root / 'review-rows/105.1').read_text(), extra['queue_row'] + '\n')
        snapshot(cold, restore=True)
        self.assertEqual((cold / 'review-rows/105.1').read_text(), extra['queue_row'] + '\n')
        self.assertEqual((cold / 'writer-turns/105.1').read_text(), f"5\t{extra['path']}\n")
        from writer_admission import verify_teardown
        from merger_turn import checkpoint

        saved = self.root / 'stopped-checkpoint'
        saved.mkdir()
        (saved / 'queue.tsv').touch()
        (saved / 'done.list').write_text(''.join(f'{p.name}\n' for p in (cold / 'done').iterdir()))
        checkpoint(cold / 'review-rows', saved)
        self.assertIn('credits have not settled', verify_teardown(saved))
        real_store('UPDATE merger_handoff.credit SET acknowledged_at = now();')
        (saved / 'writer-turns.tsv').write_text('')
        self.assertIn('filing-order claim for PR #5', verify_teardown(saved))
        checkpoint(cold / 'review-rows', saved)
        self.assertIsNone(verify_teardown(saved))


if __name__ == '__main__':
    unittest.main()
