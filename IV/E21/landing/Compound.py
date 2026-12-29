"""Additional acknowledgement/revision schedules in landing_test's local fixture."""
from pathlib import Path
import unittest
src=Path(__file__).resolve().with_name('landing_test.py')
env={'__file__':str(src),'__name__':'fixture'}
exec(compile(src.read_text().replace('dir="/var/tmp"','dir="/tmp"'),str(src),'exec'),env)
class Acknowledgement(env['World']):
    def probe(self, lost=False, advance=False, move=True):
        c,base=self.change()
        def apply(h):
            if move:
                self.git('update-ref','refs/heads/main',next(iter(self.checked)),at=self.remote)
            if advance:self.advance()
            self.hooks['GET','main']=lambda h:(200,dict(object=dict(sha=base)))
            return (502,{'message':'Bad gateway'}) if lost else (200,{})
        self.hooks['PATCH','main']=apply
        r=self.land(c,base)
        checked=next(iter(self.checked))
        self.assertEqual(r['commit'],checked)
        actual=self.at('main')
        if move:
            self.git('merge-base','--is-ancestor',checked,actual,at=self.remote)
        else:self.assertEqual(actual,base)
        print('lost',lost,'advance',advance,'moved',move,'record',r['state'],r['outcome'],'main has checked commit',move,flush=True)
        if not move:self.assertEqual(r['state'],'refused')
        if move and not lost:self.assertEqual(r['state'],'landed')
        if move and lost and r['state']!='landed':
            self.hooks.clear()
            retry=self.land(c,base)
            print('retry',retry['state'],retry['outcome'],flush=True)
            self.assertEqual(retry['state'],'landed')
    def test_descendant(self):self.probe(advance=True)
    def test_unchanged(self):self.probe(move=False)
    def test_lost_and_stale(self):self.probe(lost=True)
    def test_lost_stale_descendant(self):self.probe(lost=True,advance=True)
if __name__=='__main__':unittest.main()
