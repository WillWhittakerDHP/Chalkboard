"""Disposable git origin, delivery key placeholders and fake Office installer. No network or sudo."""
import fcntl
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

worker = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'sbin/cascade-scheduler'))
deploy = worker['deploy']
env = deploy.__globals__


class Scheduler(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        self.repo = base/'source'
        self.repo.mkdir()
        for name in ('deploy','client','server/src/db/migrations','shared'):
            (self.repo/name).mkdir(parents=True)
        home = base/'office'
        (home/'release').mkdir(parents=True)
        self.home = home
        env.update(HOME=home, DELIVERY=base, REMOTE=self.repo.as_uri(), LOCK=base/'lock', OFFICE_LOCK=base/'install.lock')
        for name in ('key','known_hosts'):
            (base/name).touch()
        self.git('init','-q','-b','main')
        self.git('config','uploadpack.allowFilter','true')
        self.git('config','uploadpack.allowAnySHA1InWant','true')
        for name in ('client/app.js','server/src/db/query.sql','server/src/db/migrations/x_baseline_data.sql',
                     'client/.env.local','shared/private.key','client/.npmrc','server/token.json',
                     'server/x.dump','package.json','deploy/office-build.py'):
            (self.repo/name).write_text('fixture')
        self.installer = self.repo/'deploy/office-host'
        self.installer.write_text(f'''set -eu
test "$4" = --upgrade
echo "$2  $1" | sha256sum -c -
test "$(tar tzf "$1" | grep -v added.cjs | sort | paste -sd,)" = client/app.js,deploy/office-build.py,deploy/office-host,package.json
echo "$3" > "{home}/upgraded"
printf '{{"revision":"%s"}}' "$3" > "{home}/release/release.json"
''')
        env['INSTALLERS'] = (hashlib.sha256(self.installer.read_bytes()).hexdigest(),)
        self.previous = self.commit()
        (home/'owner').write_text(self.previous)
        (home/'release/release.json').write_text(json.dumps({'revision':self.previous}))
        (self.repo/'client/app.js').write_text('updated')
        self.tip = self.commit()

    def git(self,*args):
        return subprocess.check_output(['git',*args],cwd=self.repo,text=True).strip()

    def commit(self):
        self.git('add','.')
        self.git('-c','user.name=Fixture','-c','user.email=test@example.invalid','commit','-qm','fixture')
        return self.git('rev-parse','HEAD')

    def test_feedback(self):
        read = worker['feedback']
        a, b = '00000000-0000-0000-0000-000000000002', '00000000-0000-0000-0000-000000000001'
        def row(id, text):
            return json.dumps(dict(id=id, comment=text, created_at='2026-01-01T00:00:00+00:00',
                                   status='new', reporter_email='not for the connector')).encode() + b'\n'
        with patch.object(subprocess, 'run') as psql:
            psql.return_value = subprocess.CompletedProcess([], 0, b'')
            self.assertEqual(read('5'), dict(ok=True, comments=[], next_cursor=None))
            argv, opts = psql.call_args.args[0], psql.call_args.kwargs
            self.assertEqual(argv[:10], ['/usr/lib/postgresql/16/bin/psql', '-XqAtw', '-h', '/run/dhp-office-db',
                                          '-p', '5434', '-U', 'dhp-office', '-d', 'dhp_office'])
            self.assertEqual(opts['user'], 'dhp-office')
            self.assertIn('default_transaction_read_only=on', opts['env']['PGOPTIONS'])
            self.assertIn(b'BEGIN READ ONLY;', opts['input'])
            self.assertIn(b'FROM ONLY public.beta_feedback', opts['input'])
            self.assertNotIn(b'reporter', opts['input'])
            self.assertEqual(opts['stderr'], subprocess.DEVNULL)
            psql.return_value.stdout = row(a, 'a' * 4097) + row(b, 'earlier')
            page = read('1')
            self.assertEqual(page['next_cursor'], a + ':4096')
            self.assertEqual(page['comments'][0]['comment'], 'a' * 4096)
            self.assertTrue(page['comments'][0]['continued'])
            self.assertNotIn('reporter_email', page['comments'][0])
            psql.return_value.stdout = row(a, 'rest\nπ') + row(b, 'earlier')
            page = read('1', page['next_cursor'])
            self.assertEqual(page['next_cursor'], b)
            self.assertEqual(page['comments'][0]['offset'], 4096)
            self.assertEqual(page['comments'][0]['comment'], 'rest\nπ')
            self.assertEqual(psql.call_args.kwargs['input'], opts['input'])
            self.assertIn('first=' + a, psql.call_args.args[0])
            self.assertIn('skip=4096', psql.call_args.args[0])
            psql.return_value.stdout = row(b, 'earlier')
            with self.assertRaisesRegex(ValueError, 'expired'):
                read('1', a)
            psql.return_value.returncode = 1
            with self.assertRaisesRegex(ValueError, '^Office feedback unavailable$'):
                read('1')

    def test_feedback_refused_before_connection(self):
        read = worker['feedback']
        with patch.object(subprocess, 'run') as psql:
            for args in [('0',), ('11',), ('1;',), ('3', '--version'), ('2', '0' * 36), ('1', "'; SELECT 1")]:
                with self.assertRaises(ValueError):
                    read(*args)
            with env['OFFICE_LOCK'].open('a') as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                with self.assertRaisesRegex(ValueError, 'in progress'):
                    read('1')
            (self.home/'upgrade-pending').touch()
            with self.assertRaisesRegex(ValueError, 'pending'):
                read('1')
            psql.assert_not_called()

    def test_private_projection(self):
        import zlib

        snapshot = bytearray(260563)
        def block(start, rows):
            data = zlib.compress(('\n'.join('\t'.join(row) for row in rows)+'\n\\.\n\n').encode())
            snapshot[start-4:start+len(data)] = len(data).to_bytes(4,'little')+data
        block(204654, [['id', 'Test Ave', r'\N', 'City', 'DC', '', 'time','time','place','lat','lon']]*33)
        block(255323, [['id','Test','Person','test@example.invalid','phone',
                        'client' if i<26 else 'agent','login','time','time'] for i in range(68)])
        with self.assertRaises(ValueError):
            worker['historical_records'](snapshot)
        archive = self.repo/'office.tgz'
        records = self.repo/'office.tgz.records'
        def read(root, command, *args):
            if command == 'cat-file':
                self.assertEqual(args, ('blob', self.tip + ':differential_scheduler_backup.dump'))
                return snapshot
            return self.git(command, *args).encode()
        with patch.dict(env, RESTORE_TREE=self.git('rev-parse', self.tip+'^{tree}'),
                        SNAPSHOT_SHA256=hashlib.sha256(snapshot).hexdigest(), git=read):
            options = worker['restore_options']
            self.assertEqual(options(self.repo, self.tip, True, archive), [])
            self.assertEqual(options(self.repo, self.previous, False, archive), [])
            self.assertFalse(records.exists())
            self.assertEqual(options(self.repo, self.tip, False, archive), ['--restore-identities'])
            self.assertEqual(records.stat().st_mode & 0o777, 0o600)
            contact = ['Test','Person','test@example.invalid']
            self.assertEqual(json.loads(records.read_bytes()), dict(buyer=[contact]*26, agent=[contact]*42,
                             homes=[['Test Ave',None,'City','DC','']]*33))
            with self.assertRaises(FileExistsError):
                options(self.repo, self.tip, False, archive)

    def test_upgrade(self):
        deploy(self.tip)
        self.assertEqual(worker['state']()['revision'],self.tip)

    def test_changed_installer(self):
        self.installer.write_text('exit 0')
        with self.assertRaisesRegex(ValueError,'installer changed'):
            deploy(self.commit())

    def test_stale(self):
        with self.assertRaisesRegex(ValueError,'tip'):
            deploy(self.previous)

    def test_symlink(self):
        (self.repo/'client/link').symlink_to('app.js')
        with self.assertRaisesRegex(ValueError,'Unsafe'):
            deploy(self.commit())

    def test_locked(self):
        with env['LOCK'].open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                deploy(self.tip)

    def test_side_branch(self):
        self.git('checkout','-q','-b','integrate/other')
        (self.repo/'client/app.js').write_text('side')
        with self.assertRaisesRegex(ValueError,'tip'):
            deploy(self.commit())

    def accepted(self, old, new, status='accepted'):
        """The installer's record of a swap, as deploy/office-host leaves it."""
        work = self.home/f'upgrade.{new[:8]}'
        work.mkdir()
        (work/'pairs').write_text(f'{old} build.a dhp_office\n{new} build.b dhp_before\n')
        (work/'status').write_text(status+'\n')

    def test_rollback(self):
        self.assertFalse(worker['before_this']()['possible'])
        deploy(self.tip)
        self.accepted(self.previous, self.tip)
        found = worker['before_this']()
        self.assertEqual((found['live'], found['target'], found['possible']), (self.tip, self.previous, True))
        (self.repo/'client/app.js').write_text('later, on main and not deployed')
        later = self.commit()
        with self.assertRaisesRegex(ValueError,'before the live one only'):
            deploy(later, back=True)
        deploy(self.previous, back=True)
        self.assertEqual(worker['state']()['revision'], self.previous)
        deploy(later)
        self.assertEqual(worker['state']()['revision'], later)

    def test_rollback_over_migration(self):
        for change in ('added.cjs', 'x_baseline_data.sql'):
            (self.repo/'server/src/db/migrations'/change).write_text('changed '+change)
            live, new = worker['state']()['revision'], self.commit()
            deploy(new)
            self.accepted(live, new)
            found = worker['before_this']()
            self.assertFalse(found['possible'])
            self.assertIn(change, found['why'])
            self.assertIn('discard every booking', found['why'])
            with self.assertRaisesRegex(ValueError,'migration'):
                deploy(live, back=True)
            self.assertEqual((self.home/'upgraded').read_text().strip(), new)
            self.assertEqual(worker['state']()['revision'], new)

    def test_rollback_other_installer(self):
        reviewed = self.installer.read_text()
        self.installer.write_text('exit 0\n')
        older = self.commit()
        (self.home/'release/release.json').write_text(json.dumps({'revision': older}))
        (self.home/'owner').write_text(older)
        self.installer.write_text(reviewed)
        deploy(live := self.commit())
        self.accepted(older, live)
        found = worker['before_this']()
        self.assertEqual((found['target'], found['possible']), (older, False))
        self.assertIn('installer', found['why'])

    def test_rollback_with_the_earlier_reviewed_installer(self):
        deploy(self.tip)
        earlier = self.installer.read_text()
        self.installer.write_text(earlier + '# the next one\n')
        env['INSTALLERS'] = worker['INSTALLERS'] = (hashlib.sha256(self.installer.read_bytes()).hexdigest(), *env['INSTALLERS'])
        new = self.commit()
        deploy(new)
        self.accepted(self.tip, new)
        self.assertTrue(worker['before_this']()['possible'])
        deploy(self.tip, back=True)
        self.assertEqual(worker['state']()['revision'], self.tip)
        self.installer.write_text(earlier)
        with self.assertRaisesRegex(ValueError, 'installer changed'):       # an upgrade takes the newest alone
            deploy(self.commit())

    def test_misleading_names(self):
        """Refs that end in, or are called like, the branch stand elsewhere."""
        self.git('branch','a/refs/heads/main',self.previous)
        self.git('tag','refs/heads/main',self.previous)
        self.git('tag','main',self.previous)
        self.git('tag',self.tip[:12],self.previous)
        deploy(self.tip)
        self.assertEqual(worker['state']()['revision'], self.tip)

    def test_rollback_unfinished_record(self):
        deploy(self.tip)
        self.accepted(self.previous, self.tip, status='candidate')
        self.assertIsNone(worker['before_this']()['target'])

    def test_pending(self):
        (self.home/'upgrade-pending').touch()
        with self.assertRaisesRegex(ValueError,'pending'):
            deploy(self.tip)

    def test_unrelated(self):
        self.git('checkout','-q','--orphan','replacement')
        self.git('branch','-M','main')
        with self.assertRaises(subprocess.CalledProcessError):
            deploy(self.commit())


if __name__ == '__main__':
    unittest.main()
