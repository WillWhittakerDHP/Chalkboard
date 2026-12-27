import Cascade.Assembly.JoinTree
import CascadeMemory.Assembly.FieldLocality.CutImage
import CascadeMemory.Assembly.FieldLocality.TreeCut

/-!
# Three merges the compression of 22 December 2026 took back

Calibration copy, not corpus material.  The whole-corpus run of `consolidate.py apply` found three supported merges, into
`Tree.amalg_cut`, `Tree.fieldEq_cut` and `Tree.amalg_at`, and took all three back.  The statements agree.  The proofs
below go from `Tree.cut_image` through the abstract characterization and do not reach the adopted theorems, which the
scan checks.  Merging would have replaced a second route by an alias.  The three theorems left the corpus on 23 December
2026; their text here is that of `Assembly/FieldLocality/TreeCut.lean`, blob `c0fa109baa`, against today's `cut_image_at`.
-/

namespace Calibration.Compression.TreeCut
open Cascade.Assembly Cascade.TreeFamily Cascade.Assembly.TreeCut

variable {α : Type}

theorem amalg_cut_of_cut_image (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) :=
  CutImage.amalg_of_image_eq_join _ {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y}
    (Tree.cut_image vals F G)

theorem fieldEq_cut_of_cut_image (vals : List α) (F G : Forest α) (i o : α × Labels α → Prop) :
    FieldEq (Tree.cut ⟨vals, F.append G⟩ F.len) i o :=
  (fieldEq_iff_amalg _).2 (amalg_cut_of_cut_image vals F G) i o

theorem amalg_at_of_cut_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u)
    (hne : p ≠ []) : Amalg ((T.reroot p).cut u.kids.len) := by
  obtain ⟨c', t', -, h⟩ := cut_image_at T hp hne
  exact CutImage.amalg_of_image_eq_join _ _ _ h

/-- The statements are those of the adopted theorems, which reach the same conclusions another way. -/
example : @amalg_cut_of_cut_image = @Tree.amalg_cut := rfl
example : @amalg_at_of_cut_image_at = @Tree.amalg_at := rfl

open Lean in
/-- Every constant reachable from `root` through statements and proof terms. -/
def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet.toList do
        unless seen.contains c do todo := todo.push c
  return seen

open Lean Elab Command in
elab "#scan " root:ident forbidden:ident* : command => do
  let r := reach (← getEnv) (← liftCoreM <| realizeGlobalConstNoOverload root)
  for f in forbidden do
    if r.contains (← liftCoreM <| realizeGlobalConstNoOverload f) then throwErrorAt f "{root.getId} reaches it"
  logInfo m!"{root.getId}: {r.size} constants reached, none of the forbidden"

#scan amalg_cut_of_cut_image Tree.amalg_cut Tree.fieldEq_cut Tree.amalg_at
#scan fieldEq_cut_of_cut_image Tree.amalg_cut Tree.fieldEq_cut Tree.amalg_at
#scan amalg_at_of_cut_image_at Tree.amalg_cut Tree.fieldEq_cut Tree.amalg_at

/-- The scan finds a forbidden constant where there is one. -/
example : True := by
  run_tac do unless (reach (← Lean.getEnv) ``Tree.fieldEq_cut).contains ``Tree.amalg_cut do throwError "control failed"
  trivial

#print axioms amalg_cut_of_cut_image
#print axioms fieldEq_cut_of_cut_image
#print axioms amalg_at_of_cut_image_at

end Calibration.Compression.TreeCut
