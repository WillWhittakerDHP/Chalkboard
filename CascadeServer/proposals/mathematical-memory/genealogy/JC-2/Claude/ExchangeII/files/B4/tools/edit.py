"""Edited copies of real modules (proofs through the shared lemmas).  Writes edited/ and build/; the view is only read."""
import os,re,subprocess
S='/tmp/claude-0/s/285422884652/scratchpad/'; V=S+'view/'; B4=S+'lines/B4/'; O=B4+'edited/'; B=B4+'build/'
sh=open(B4+'Shared.lean').read()
def part(a,b): return sh[sh.index(a):sh.index(b)]
new={
'CascadeMemory/Inquiry/Issues/Constancy.lean':'import Mathlib.Order.UpperLower.Basic\nimport Mathlib.Tactic\n\n/-! # One value on each cell, pairs, and smallest failures -/\n\nset_option autoImplicit false\nnamespace Cascade.Inquiry.Issues.Constancy\n\n'+part('section Constancy','/-! ## Short lists')+'end Cascade.Inquiry.Issues.Constancy\n',
'CascadeMemory/State/Observation/ShortLists.lean':'import Mathlib.Data.Set.Card\nimport Mathlib.Data.Sym.Card\nimport Mathlib.Tactic\n\n/-! # Short lists of operations -/\n\nset_option autoImplicit false\nnamespace Cascade.State.Observation.ShortLists\n\n'+part('section Lists','/-- **One list for all.**')+part('theorem ncard_unordered_le','/-! ## Greedy covers -/')+'end Cascade.State.Observation.ShortLists\n',
'CascadeMemory/Choice/Transversal/GreedyAllowance.lean':'import Mathlib.Analysis.SpecialFunctions.Log.Basic\nimport Mathlib.Tactic\n\n/-! # The allowance of a greedy cover -/\n\nset_option autoImplicit false\nnamespace Cascade.Choice.Transversal\n\n'+part('/-- The allowance for `n` items','end B4\n')+'end Cascade.Choice.Transversal\n'}
buf={}
def get(f):
  if f not in buf: buf[f]=open(V+f).read()
  return buf[f]
def sub(f,a,b):
  s=get(f); assert s.count(a)==1,(f,s.count(a),a[:70]); buf[f]=s.replace(a,b)
def block(f,start,end,b):
  s=get(f); assert s.count(start)==1,(f,start); i=s.index(start); j=s.index(end,i+len(start)); buf[f]=s[:i]+b+s[j:]
def proof(f,head,end,b):   # keep the statement: `head` is its last line
  block(f,head,end,b)
I='CascadeMemory/Inquiry/'; T='CascadeMemory/Choice/Transversal/'
f=I+'Issues/MentionSome.lean'
sub(f,'import CascadeMemory.Withdrawal.Core\n','import CascadeMemory.Withdrawal.Core\nimport CascadeMemory.Inquiry.Issues.Constancy\n')
block(f,"    Cascade.Observation.Resolves Γ o q ↔ ∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q := by\n",'\n\n',"""    Cascade.Observation.Resolves Γ o q ↔ ∀ c, Γ ∩ o ⁻¹' {c} ∈ partIssue q :=
  (Constancy.cells_const_iff (P := fun x c => o x = c)).trans
    ⟨fun h x hx y hy e => h _ x hx y hy e rfl, fun h _ x hx y hy e e' => h x hx y hy (e.trans e'.symm)⟩ |>.symm""")
f=I+'Schema/Resolves.lean'
block(f,'theorem allResolve_iff_resolves_of_exact','theorem covers_iff_image',"""/-- `AllResolve` without the names of the answers. -/
theorem allResolve_iff : AllResolve Adm P ans ↔
    ∀ o, ∀ x ∈ {w | Adm w}, ∀ y ∈ {w | Adm w}, P x o → P y o → ans x = ans y :=
  ⟨fun h o x hx y hy hp hq => h o _ _ ⟨x, hx, rfl, hp⟩ ⟨y, hy, rfl, hq⟩,
    by rintro h o _ _ ⟨x, hx, rfl, hp⟩ ⟨y, hy, rfl, hq⟩; exact h o x hx y hy hp hq⟩

theorem allResolve_iff_resolves_of_exact (obs : W → O)
    (hsel : ∀ w, Adm w → P w (obs w)) (huniq : ∀ w, Adm w → ∀ o, P w o → o = obs w) :
    AllResolve Adm P ans ↔ Resolves {w | Adm w} obs ans :=
  (allResolve_iff ..).trans ⟨fun h x hx y hy e => h _ x hx y hy (hsel x hx) (e ▸ hsel y hy),
    fun h o x hx y hy hp hq => h x hx y hy ((huniq x hx o hp).symm.trans (huniq y hy o hq))⟩

""")
f=I+'Schema/Silence.lean'
sub(f,'import Inquiry.Resolution\n','import Inquiry.Resolution\nimport CascadeMemory.Inquiry.Issues.Constancy\n')
block(f,'    AllResolve Adm P ans ↔ ∀ o, {w | Adm w ∧ P w o} ∈ partIssue ans := by\n','\n\n','''    AllResolve Adm P ans ↔ ∀ o, {w | Adm w ∧ P w o} ∈ partIssue ans :=
  (allResolve_iff ..).trans Issues.Constancy.cells_const_iff.symm''')
f=I+'Schema/Residual.lean'
block(f,'''  unfold Needed
  rw [resolves_pair_iff_allResolve_cells, and_comm]''','\n\n','''  rw [Needed, resolves_pair_iff_allResolve_cells, and_comm, ← not_forall]
  exact and_congr_right' (not_congr ⟨fun h b x hx y hy => h x hx.1 y hy.1,
    fun h x hx y hy e => h (s y) x ⟨hx, e⟩ y ⟨hy, rfl⟩ e⟩)''')
f=T+'SufficiencyQueries.lean'
s=get(f)
i=s.index('theorem isUpperSet_iff_exists_sufficient {F'); j=s.index('theorem isUpperSet_iff_exists_sufficient_tests'); k=s.index('\n\n',s.index('exact sufficient_mono',j))+2
buf[f]=s[:i]+s[j:k]+'''theorem isUpperSet_iff_exists_sufficient {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : Option ι → X → O),
      F = {B | Sufficient (partIssue q) t ({none} ∪ some '' B) Set.univ} := by
  constructor
  · rw [isUpperSet_iff_exists_sufficient_tests]
    rintro ⟨X, O, q, t, rfl⟩
    exact ⟨X, Option O, q, fun i x => i.map (t · x), Set.ext fun B => by simp [sufficient_partIssue_iff]⟩
  · rintro ⟨X, O, q, t, rfl⟩ B B' h hB
    exact sufficient_mono (mentionSome_down fun x a => q x = a)
      (Set.union_subset_union_right _ (Set.image_mono h)) hB

'''+s[k:]
f=T+'Covers.lean'
sub(f,'import Mathlib.NumberTheory.Harmonic.Bounds\n','import CascadeMemory.Choice.Transversal.GreedyAllowance\n')
C=open(B4+'Compare.lean').read()
g=C[C.index('/-- **Greedy length**'):C.index('theorem greedy_length_le_of_sufficient')]
g=g.replace('greedy_length_le {α ι : Type*}','Greedy.length_le_allowance {α ι : Type*}')
block(f,'theorem Greedy.length_le {α ι','\n\n',g+'''theorem Greedy.length_le {α ι : Type*} {S : ι → Set α} {B : Finset ι} {l : List ι} {P : Finset α}
    (hl : Greedy S P l) (hB : ∀ a ∈ P, ∃ j ∈ B, a ∈ S j) :
    (l.length : ℝ) ≤ (1 + Real.log P.card) * B.card :=
  (hl.length_le_allowance hB).trans (allowance_le _ _)''')
block(f,'''      ∀ u, ∃ j ∈ B, u ∈ S j := by
  rw [sufficient_partIssue_iff]''','\n\n','''      ∀ u, ∃ j ∈ B, u ∈ S j := by
  rw [sufficient_partIssue_iff]
  constructor
  · intro h u
    simpa using h none trivial (some u) trivial (by simp)
  · rintro h (_ | u) - (_ | v) - hn
    exacts [(hn rfl).elim, by simpa using h v, by simpa using h u, (hn rfl).elim]''')
f='CascadeMemory/State/Observation/ForgettingWords.lean'
sub(f,'import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions\n','import CascadeMemory.Inquiry.DisturbingTests.AdaptivePlans\nimport CascadeMemory.State.Observation.ShortLists\n')
sub(f,'''The same holds when only the class of the state under a function `f` is wanted, at the end of the word and ever after,
with the fourth power for the cube (`exists_forgetting_class_iff`).  This is the case, without readings, of settling the
present lastingly by a fixed list of tests (`Model.exists_lasting_partIssue_length_le`).''','''The same holds, with the same cube, when only the class of the state under a function `f` is wanted, at the end of the
word and ever after (`exists_forgetting_class_iff`): the letters act on the classes.''')
s=get(f); i=s.index('theorem exists_forgetting_class_iff')
buf[f]=s[:i]+'''private theorem bound_le_cube (n : ℕ) : (n - 1) * n.choose 2 ≤ n ^ 3 :=
  (Nat.mul_le_mul (Nat.sub_le ..) (Nat.choose_le_pow ..)).trans (by rw [pow_succ' n 2])

theorem exists_forgetting_class_iff [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') :=
  ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩,
    fun h => (ShortLists.exists_reset_class f h).imp fun _ h => ⟨h.1.trans (bound_le_cube _), h.2⟩⟩

theorem exists_forgetting_word_iff [Finite S] (act : A → S → S) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 3 ∧ ∀ s s', after act w s = after act w s') ↔
      ∀ s s', ∃ w : List A, after act w s = after act w s' :=
  ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩,
    fun h => (ShortLists.exists_reset h).imp fun _ h => ⟨h.1.trans (bound_le_cube _), h.2⟩⟩

end Cascade.State.Observation.ResetWords
'''
n=lambda s:len([l for l in s.splitlines() if l.strip()])
tot=0
for f,s in {**new,**buf}.items():
  os.makedirs(os.path.dirname(O+f),exist_ok=True); open(O+f,'w').write(s)
  a=n(open(V+f).read()) if os.path.exists(V+f) else 0; print(f'{a:4d} -> {n(s):4d} {n(s)-a:+4d}  {f}'); tot+=n(s)-a
print('net nonblank lines',tot)
W={x[:-5].replace('/','.') for x in {**new,**buf}}
for d,_,fs in os.walk(S+'olean/CascadeMemory'):
  for x in fs:
    if x.endswith('.olean'):
      p=os.path.join(d,x); m=os.path.relpath(p,S+'olean'); q=B+m
      if m[:-6].replace('/','.') not in W and not os.path.lexists(q): os.makedirs(os.path.dirname(q),exist_ok=True); os.symlink(p,q)
order=list(new)+[I+'Issues/MentionSome.lean',I+'Schema/Resolves.lean',I+'Schema/Silence.lean',I+'Schema/Residual.lean',T+'SufficiencyQueries.lean',T+'Covers.lean','CascadeMemory/State/Observation/ForgettingWords.lean']
for f in order:
  o=B+f[:-5]+'.olean'; os.makedirs(os.path.dirname(o),exist_ok=True)
  r=subprocess.run([S+'bin/leanv','-R',O,'-o',o,O+f],env=dict(os.environ,EXTRA=B[:-1]),capture_output=True,text=True,timeout=300)
  print('ok  ' if r.returncode==0 else 'FAIL',f); 
  if r.returncode: print((r.stdout+r.stderr)[:2500])
