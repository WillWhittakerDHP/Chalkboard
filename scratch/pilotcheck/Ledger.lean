import CascadeMemory.Withdrawal.Ledgers.EntryLedgerDepth

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

theorem claim_c2944 (S : State P D) {w w' : List (Op P D)} (h : ∀ o, o ∈ w ↔ o ∈ w') (p : P) (d : D) :
    status (runOps act S w) p d = status (runOps act S w') p d := by
  simp only [status_runOps_closed, h]

theorem claim_c9331 (S : State P D) {w w' : List (Op P D)} (h : ∀ o, o ∈ w ↔ o ∈ w') :
    inForce (runOps act S w) = inForce (runOps act S w') := by
  ext p
  rw [mem_inForce_runOps, mem_inForce_runOps]
  simp only [h]

theorem runOps_act_closed (S : State P D) (w : List (Op P D)) :
    runOps act S w = (S.filter fun e => decide (Op.withdraw (P := P) e.doc ∉ w)).map
      (fun e => if Op.accept e.content e.doc ∈ w then { e with accepted := true } else e) := by
  induction w generalizing S with
  | nil => simp [runOps_nil]
  | cons o w ih =>
    rw [runOps_cons, ih]
    cases o with
    | withdraw d0 =>
      simp only [act, withdraw, List.filter_filter]
      congr 1
      · funext e
        simp
      · apply List.filter_congr
        intro e _
        by_cases hd : e.doc = d0 <;> simp [hd]
    | accept p0 d0 =>
      simp only [act, accept, acceptWhere, List.filter_map, List.map_map]
      congr 1
      · funext e
        rcases e with ⟨p, d, b⟩
        by_cases hp : p = p0 <;> by_cases hd : d = d0 <;> simp [hp, hd]
      · apply List.filter_congr
        intro e _
        rcases e with ⟨p, d, b⟩
        by_cases hp : p = p0 <;> by_cases hd : d = d0 <;> simp [hp, hd]

theorem claim_c162e (S : State P D) {w w' : List (Op P D)} (h : ∀ o, o ∈ w ↔ o ∈ w') :
    runOps act S w = runOps act S w' := by
  rw [runOps_act_closed, runOps_act_closed]
  simp only [h]

theorem claim_c38ff (S : State P D) (w : List (Op P D)) (p : P) :
    p ∈ inForce (runOps act S w) ↔ reach S p {d | Op.withdraw d ∈ w} {d | Op.accept p d ∈ w} := by
  rw [mem_inForce_iff_status, reach]
  apply exists_congr
  intro d
  rw [status_runOps_closed]
  simp only [Set.mem_ofPred_eq]
  by_cases h1 : Op.withdraw d ∈ w
  · simp [h1]
  · cases hs : status S p d <;> by_cases h2 : Op.accept p d ∈ w <;> simp [h1, h2]

theorem claim_c5af2 (S : State P D) (w : List (Op P D)) (p : P) (d : D) (b : Bool) :
    ({ content := p, doc := d, accepted := b } : Entry P D) ∈ runOps act S w ↔
      Op.withdraw d ∉ w ∧
        (if Op.accept p d ∈ w then
          b = true ∧ ∃ b', ({ content := p, doc := d, accepted := b' } : Entry P D) ∈ S
        else ({ content := p, doc := d, accepted := b } : Entry P D) ∈ S) := by
  induction w generalizing S with
  | nil => simp [runOps_nil]
  | cons o w ih =>
    rw [runOps_cons, ih]
    cases o with
    | withdraw d0 =>
      simp only [act, mem_withdraw]
      by_cases hd : d = d0
      · subst hd
        simp
      · simp [hd]
    | accept p0 d0 =>
      simp only [act, accept, mem_acceptWhere]
      by_cases hp : p = p0 <;> by_cases hd : d = d0 <;> simp [hp, hd]

end Cascade.Withdrawal.Ledgers.EntryLedger
