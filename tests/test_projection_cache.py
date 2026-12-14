"""Offline selector test using the real ledger format and synthetic Lean bytes."""
import json, os, runpy, subprocess, tempfile, unittest
from pathlib import Path
src = Path(__file__).resolve().parents[1]
tools = src / 'tools'
fixture = runpy.run_path(str(src / 'tests/test_review_patch.py'))
hint = runpy.run_path(str(tools / 'review_patch.py'))['pending_hint']
index = runpy.run_path(str(tools / 'pending_index.py'))
head, body, path = (fixture[k] for k in ('HEAD','BODY','PATH'))


class Hint(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cache = self.root / 'pending-index-v1.sqlite'
        self.db = index['open_index'](self.cache, 'o/r')
        self.addCleanup(self.db.close)
        self.db.execute('INSERT INTO live VALUES (7, "", 7, ?)', (json.dumps(dict(number=7, head=head, title='New')),))
        self.db.execute('INSERT INTO file_titles VALUES (7, ?, "New", "proof")', (head,))
        self.db.commit()
        self.args = (self.cache, 'o/r','7',head)

    def test_db(self):
        self.assertEqual(hint(*self.args), path)
        self.assertIsNone(hint(self.cache, 'wrong/repo', '7', head))
        self.assertIsNone(hint(self.cache, 'o/r', '7', 'b'*40))
        self.assertIsNone(hint(self.cache, 'o/r', '8', head))
        self.db.execute('BEGIN EXCLUSIVE')
        self.assertIsNone(hint(*self.args))
        self.db.rollback()
        for kind, name, expected in [('proof','../New',None),('reduction','N.R1','reductions/N.R1.lean'),
                                     ('step','N.R1.H1','proofs/N.R1.H1.lean'),('xx','X',None)]:
            self.db.execute('UPDATE file_titles SET kind=?,problem=?',(kind,name))
            self.db.commit()
            self.assertEqual(hint(*self.args),expected)
        self.db.execute('UPDATE file_titles SET head=?',('b'*40,))
        self.db.commit()
        self.assertIsNone(hint(*self.args))
        for title, expected in [('Proof: New',path),('Reduction: New.R1','reductions/New.R1.lean'),
                                ('Proof: New/../../bad',None),('Statement: New','statements/New.lean')]:
            self.db.execute('UPDATE live SET body=?',(json.dumps(dict(number=7,head=head,title=title)),))
            self.db.commit()
            self.assertEqual(hint(*self.args),expected)

    def test_selector(self):
        root = self.root
        (root/'base/.github').mkdir(parents=True)
        (root/'base/.github/pending-incremental').touch()
        data,row = fixture['fixture']()
        repo = data['data']['repository']
        repo['pullRequest'].update(changedFiles=1, files=dict(totalCount=1, pageInfo=dict(hasNextPage=False),
            nodes=[dict(path=path, changeType='ADDED',additions=body.count(b'\n'),deletions=0)]))
        entry = repo['object']['file']
        entry.update(object=dict(oid=row['sha'],byteSize=len(body),isBinary=False,isTruncated=False,text=body.decode()))
        reader = (tools/'verdict_one.sh').read_text()
        setup = fixture['SETUP'].replace('GITHUB_WORKSPACE="$PWD"','GITHUB_WORKSPACE="$PWD/.."')
        script = setup + reader[reader.index('projected_addition() {'):reader.index('GITREF=0 REST_FILES')] + """
if projected_addition; then
  PROJECTED_FILES=1
else
  echo miss > route
  exit 0
fi
echo hit > route
""" + reader[reader.index('  if git --no-lazy-fetch -C base cat-file blob'):reader.index('  WRITER_ADMISSION=$(writer_admission_mode)')]
        def run(hit, *, slot=1, grant='use', failed='1', enabled='1', verdict='accepted'):
            w = root / f'work_{slot}'
            (w/'artifact').mkdir(parents=True,exist_ok=True)
            (w/'base').mkdir(exist_ok=True)
            (w/'base/tools').unlink(missing_ok=True)
            (w/'base/tools').symlink_to(tools)
            (w/'artifact/verdict.json').write_text(json.dumps(dict(verdict=verdict,reason='')))
            (w/'metadata').write_text(json.dumps(data))
            (w/'calls').write_text('')
            env=dict(PATH=os.environ['PATH'],HEAD_SHA=head,FPATH=path,GRANT=grant,HEAD_FETCH_FAILED=failed,
                     MERGER_REVIEW_PATCH=enabled,MODE='new',REST_FILES='0',CONTENTS_RC='1')
            result=subprocess.run(['bash','-c',script],env=env,cwd=w,capture_output=True)
            self.assertEqual(result.returncode,0,result.stderr)
            calls=(w/'calls').read_text()
            self.assertEqual(calls.count('api graphql '),int(grant!='off' and verdict=='accepted'))
            self.assertEqual((w/'route').read_text().strip(),'hit' if hit else 'miss')
            if hit:
                self.assertIn('path=proofs/New.lean',calls)
                self.assertNotIn('/contents/',calls)
                self.assertEqual(body,(w/'checked.lean').read_bytes())
        run(True); run(True,slot=16); run(False,slot=17); run(False,failed='0')
        run(False,grant='off'); run(False,grant='shadow'); run(False,enabled='0'); run(False,verdict='rejected')
        entry['object']['text']='wrong'
        run(False)
        entry['object']['text']=body.decode()
        self.db.execute('DELETE FROM file_titles'); self.db.commit()
        run(False)


if __name__ == '__main__':
    unittest.main()
