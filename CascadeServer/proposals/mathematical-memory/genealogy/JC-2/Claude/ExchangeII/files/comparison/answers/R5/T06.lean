import CascadeMemory.Support.Separation.Gluing
import Organization.Supplier

set_option autoImplicit false

namespace Task

open Cascade G Frontier Frontier.Problem Reference _root_.Inquiry

def evalG (cs : List G) (refs : List GV) (dom : GV → List ℕ) (b w : Option ℕ) : Outcome × ℕ :=
  let σ := (certifiedFixing cs).1
  let cs' := reduceG σ cs
  let r := closureCoreW σ cs' (partOf cs') (.ans :: (cs'.flatMap G.vars ++ refs)) dom b w
  (r.1, r.2.1 + r.2.2.1)

theorem notMemA (D : Decider) (I : InputA) (q : Question) {u : GV} (hu : u ∉ Supplied.allVars2 I D q) :
    Supplied.gdom I u ≠ [] := by
  cases u with
  | ref d =>
    by_cases hd : d < I.nDesc
    · exact absurd (by simp [Supplied.allVars2, Supplied.refVars, hd]) hu
    · simp [Supplied.gdom, InputA.refDom, InputA.candOf, hd]
  | ex b => simp [Supplied.gdom]
  | val a b => simp [Supplied.gdom]
  | ans => simp [Supplied.gdom]
  | aux k => simp [Supplied.gdom]

theorem undeclA (I : InputA) (I0 : Input) (hg : I0.gdom = Supplied.gdom I) (hnd : I0.nDesc = I.nDesc)
    {u : GV} (h : ∀ d, u = .ref d → ¬ d < I.nDesc) : Supplied.gdom I u ≠ [] := by
  rw [← hg]
  exact gdom_ne_nil_of_undeclared I0 (fun d e => hnd ▸ h d e)

theorem fixOKA (I : InputA) (I0 : Input) (hg : I0.gdom = Supplied.gdom I) (cs : List G) :
    FixOK (Supplied.gdom I) (certifiedFixing cs).1 ∧ ∀ c ∈ cs, monoOK (certifiedFixing cs).1 true c = true := by
  rw [← hg]
  exact certifiedFixing_ok I0 cs

theorem reduce_iffA (D : Decider) (I : InputA) (q : Question) (σ : Fixing) (hσ : FixOK (Supplied.gdom I) σ)
    (hm : ∀ c ∈ Supplied.constraintsG2 I D q, monoOK σ true c = true) (x : Nat) :
    (∃ w, Sol (Supplied.allVars2 I D q) (Supplied.gdom I) (Supplied.constraintsG2 I D q) w ∧ w .ans = x) ↔
      ∃ w, Sol (unfixed σ (Supplied.allVars2 I D q)) (Supplied.gdom I)
        (reduceG σ (Supplied.constraintsG2 I D q)) w ∧ w .ans = x := by
  rw [fix_iff (Supplied.gdom I) (Supplied.allVars2 I D q) (Supplied.constraintsG2 I D q) σ hσ
    (Supplied.allVars2_cover I D q) hm x]
  unfold reduceG
  simp only [sol_dropTT]

theorem reduce_varsA (D : Decider) (I : InputA) (q : Question) (σ : Fixing) :
    ∀ c ∈ reduceG σ (Supplied.constraintsG2 I D q), ∀ u ∈ c.vars, u ∈ unfixed σ (Supplied.allVars2 I D q) := by
  intro c hc u hu
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  obtain ⟨hu0, hσu⟩ := vars_fixG σ c0 u hu
  exact List.mem_filter.mpr ⟨Supplied.allVars2_cover I D q c0 hc0 u hu0, by simp [hσu]⟩

theorem noAdmA (A : Atoms) (I : InputA) (q : Question) :
    semanticAnswerA A I q = .noAdmissible ↔ ¬ ∃ W, AdmissibleA A I W := by
  classical
  have key : ∀ p : Poss, Verdict.ofPoss p = .noAdmissible ↔ p.yes = false ∧ p.no = false ∧ p.inap = false := by
    rintro ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> simp [Verdict.ofPoss]
  rw [semanticAnswerA, key]
  simp only [possSemA]
  constructor
  · rintro ⟨h1, h2, h3⟩ ⟨W, hW⟩
    replace h1 := of_decide_eq_false h1
    replace h2 := of_decide_eq_false h2
    replace h3 := of_decide_eq_false h3
    cases e : answerOfA A I q W
    · exact h1 ⟨W, hW, e⟩
    · exact h2 ⟨W, hW, e⟩
    · exact h3 ⟨W, hW, e⟩
  · intro h
    exact ⟨decide_eq_false fun ⟨W, hW, _⟩ => h ⟨W, hW⟩, decide_eq_false fun ⟨W, hW, _⟩ => h ⟨W, hW⟩,
      decide_eq_false fun ⟨W, hW, _⟩ => h ⟨W, hW⟩⟩

theorem possSemA_has (A : Atoms) (I : InputA) (q : Question) (a : Ans) :
    (possSemA A I q).has a = true ↔ PossibleAnsA A I q a := by
  cases a <;> simp [possSemA, Poss.has]

theorem solveBlockW_none (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool) :
    solveBlockW dom cs need pref keep out none none = solveBlock dom cs need pref keep out none := by
  unfold solveBlockW solveBlock
  simp only [Problem.runW_none]

theorem coreW_none (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV) (dom : GV → List Nat) :
    closureCoreW σ cs P V dom none none = closureCore σ cs P V dom none := by
  unfold closureCoreW closureCore
  simp only [solveBlockW_none, Option.map_none]

theorem closureCore_soundA {A : Atoms} {D : Decider} (hD : D.Decides A) (I : InputA) (q : Question)
    (I0 : Input) (hg : I0.gdom = Supplied.gdom I) (hnd : I0.nDesc = I.nDesc)
    (σ : Fixing) (hσ : FixOK (Supplied.gdom I) σ) (hm : ∀ c ∈ Supplied.constraintsG2 I D q, monoOK σ true c = true)
    (P : GV → Bool) (hsep : Separated P (reduceG σ (Supplied.constraintsG2 I D q))) (hP : P .ans = true)
    (V : List GV) (hVc : ∀ c ∈ reduceG σ (Supplied.constraintsG2 I D q), ∀ u ∈ c.vars, u ∈ V)
    (hVa : GV.ans ∈ V) (hVf : ∀ u ∈ V, σ u = none) (hVr : ∀ d < I.nDesc, GV.ref d ∈ V)
    (b : Option Nat) {v : Verdict}
    (h : (closureCore σ (reduceG σ (Supplied.constraintsG2 I D q)) P V (Supplied.gdom I) b).1 = .verdict v) :
    v = semanticAnswerA A I q := by
  classical
  set cs := reduceG σ (Supplied.constraintsG2 I D q) with hcs
  set V1 := unfixed σ (Supplied.allVars2 I D q) with hV1
  have hcovV1 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V1 := reduce_varsA D I q σ
  have hansV1 : GV.ans ∈ V1 :=
    List.mem_filter.mpr ⟨by simp [Supplied.allVars2], by simp [hσ.ans]⟩
  -- the semantic answer through the reduced problem and the split
  have hsplit := fun x => sol_split V1 (Supplied.gdom I) cs P hsep .ans hP x
  have hposs : ∀ a, PossibleAnsA A I q a ↔
      (∃ w, Sol (V1.filter P) (Supplied.gdom I) (cs.filter (inside P)) w ∧ w .ans = a.code) ∧
      (∃ w, Sol (V1.filter (fun u => !P u)) (Supplied.gdom I) (cs.filter (fun c => !inside P c)) w) := by
    intro a
    rw [← Supplied.ground2_iff_semantic I D hD q (Supplied.allVars2 I D q) (fun u hu => hu) a]
    have := reduce_iffA D I q σ hσ hm a.code
    simp only [Sol] at this hsplit
    rw [show (∃ w, (∀ u ∈ Supplied.allVars2 I D q, w u ∈ (Supplied.gdom I) u) ∧ (∀ c ∈ Supplied.constraintsG2 I D q, c.eval w = true) ∧
        w .ans = a.code) ↔ ∃ w, ((∀ u ∈ Supplied.allVars2 I D q, w u ∈ (Supplied.gdom I) u) ∧
          (∀ c ∈ Supplied.constraintsG2 I D q, c.eval w = true)) ∧ w .ans = a.code from
      ⟨fun ⟨w, h1, h2, h3⟩ => ⟨w, ⟨h1, h2⟩, h3⟩, fun ⟨w, ⟨h1, h2⟩, h3⟩ => ⟨w, h1, h2, h3⟩⟩]
    rw [this, ← hcs, hsplit a.code]
    simp only [Sol]
  -- coverage of the blocks by `V` and by `V1`
  have hcovIn : ∀ (L : List GV), (∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L) →
      ∀ c ∈ cs.filter (inside P), ∀ u ∈ c.vars, u ∈ L.filter P := by
    intro L hL c hc' u hu
    have hc'' := List.mem_filter.mp hc'
    exact List.mem_filter.mpr ⟨hL c hc''.1 u hu, List.all_eq_true.mp hc''.2 u hu⟩
  have hcovOut : ∀ (L : List GV), (∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ L) →
      ∀ c ∈ cs.filter (fun c => !inside P c), ∀ u ∈ c.vars, u ∈ L.filter (fun u => !P u) := by
    intro L hL c hc' u hu
    have hc'' := List.mem_filter.mp hc'
    have hout : ∀ u ∈ c.vars, P u = false := by
      rcases hsep c hc''.1 with h1 | h1
      · have hi : inside P c = false := by simpa using hc''.2
        have : inside P c = true := List.all_eq_true.mpr h1
        rw [hi] at this; cases this
      · exact h1
    exact List.mem_filter.mpr ⟨hL c hc''.1 u hu, by simp [hout u hu]⟩
  -- `V` and `V1` differ only in variables with nonempty domains
  have hdiff1 : ∀ (Q : GV → Bool) u, u ∈ V.filter Q → u ∉ V1.filter Q → (Supplied.gdom I) u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    apply notMemA D I q
    intro hA
    exact hn (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hA, by simp [hVf u hu'.1]⟩, hu'.2⟩)
  have hdiff2 : ∀ (Q : GV → Bool) u, u ∈ V1.filter Q → u ∉ V.filter Q → (Supplied.gdom I) u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    apply undeclA I I0 hg hnd
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hu'.2⟩)
  -- extra variables a block search may add have nonempty domains
  have hextra : ∀ (Q : GV → Bool) u, (Q u && (σ u).isNone) = true → u ∉ V.filter Q → (Supplied.gdom I) u ≠ [] := by
    intro Q u hk hn
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    apply undeclA I I0 hg hnd
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hk.1⟩)
  unfold closureCore at h
  simp only at h
  generalize eA : solveBlock (Supplied.gdom I) (cs.filter (inside P)) (V.filter P) _ (fun u => P u && (σ u).isNone)
    (· == .ans) b = rA at h
  cases rA with
  | exhausted i ops => simp at h
  | done F S opsA mxA =>
    obtain ⟨vsA, hsubA, hextA, posA, lastA, hposA, hrunA⟩ :=
      solveBlock_spec (Supplied.gdom I) _ _ _ _ _ b (hcovIn V hVc) eA
    -- possible answers of the answer block
    have hpA : ∀ a, (Reference.possOf F S).has a = true ↔
        ∃ w, Sol (V1.filter P) (Supplied.gdom I) (cs.filter (inside P)) w ∧ w .ans = a.code := by
      intro a
      have hansVP : GV.ans ∈ V.filter P := List.mem_filter.mpr ⟨hVa, hP⟩
      have hansA : GV.ans ∈ (blockProblem (Supplied.gdom I) (cs.filter (inside P)) vsA (· == .ans)).vars :=
        hsubA _ hansVP
      rw [Reference.possOf_has hposA hrunA rfl hansA a]
      have e1 := sol_list_iff (Supplied.gdom I) (cs.filter (inside P)) (V.filter P) vsA (hcovIn V hVc) hsubA
        (fun u hu hn => by
          rcases hextA u hu with h1 | h1
          · exact absurd h1 hn
          · exact hextra P u h1 hn)
        .ans hansVP a.code
      have e2 := sol_lists_iff (Supplied.gdom I) (cs.filter (inside P)) (V.filter P) (V1.filter P)
        (hcovIn V hVc) (hcovIn V1 hcovV1) (hdiff1 P) (hdiff2 P) .ans hansVP
        (List.mem_filter.mpr ⟨hansV1, hP⟩) a.code
      rw [← e2, ← e1]
      simp only [Sol, blockProblem]
      constructor
      · rintro ⟨w, h1, h2, h3⟩; exact ⟨w, ⟨h1, h2⟩, h3⟩
      · rintro ⟨w, ⟨h1, h2⟩, h3⟩; exact ⟨w, h1, h2, h3⟩
    simp only at h
    split at h
    · -- no answer of the answer block is possible: the family is empty
      rename_i hnone
      simp only [Outcome.verdict.injEq] at h
      obtain ⟨rfl, -⟩ := h
      symm
      rw [noAdmA]
      rintro ⟨W, hW⟩
      have ha := (hposs (answerOfA A I q W)).mp ⟨W, hW, rfl⟩
      have := (hpA (answerOfA A I q W)).mpr ha.1
      have hn : ((Reference.possOf F S).yes = false ∧ (Reference.possOf F S).no = false) ∧
          (Reference.possOf F S).inap = false := by
        simpa using hnone
      obtain ⟨⟨hy, hn'⟩, hi⟩ := hn
      cases e : answerOfA A I q W <;> rw [e] at this <;> simp only [Poss.has] at this
      · rw [hy] at this; cases this
      · rw [hn'] at this; cases this
      · rw [hi] at this; cases this
    · rename_i hsome
      generalize eR : solveBlock (Supplied.gdom I) (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u)) _
        (fun u => !P u && (σ u).isNone) (fun _ => false) b = rR at h
      cases rR with
      | exhausted i ops => simp at h
      | done F' S' opsR mxR =>
        obtain ⟨vsR, hsubR, hextR, posR, lastR, hposR, hrunR⟩ :=
          solveBlock_spec (Supplied.gdom I) _ _ _ _ _ b (hcovOut V hVc) eR
        have hsat : S' ≠ [] ↔ ∃ w, Sol (V1.filter (fun u => !P u)) (Supplied.gdom I)
            (cs.filter (fun c => !inside P c)) w := by
          obtain ⟨-, hS⟩ := run_spec hposR hrunR
          have e1 := sat_list_iff (Supplied.gdom I) (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u)) vsR
            (hcovOut V hVc) hsubR (fun u hu hn => by
              rcases hextR u hu with h1 | h1
              · exact absurd h1 hn
              · exact hextra (fun u => !P u) u h1 hn)
          have e2 := sat_lists_iff (Supplied.gdom I) (cs.filter (fun c => !inside P c)) (V.filter (fun u => !P u))
            (V1.filter (fun u => !P u)) (hcovOut V hVc) (hcovOut V1 hcovV1)
            (hdiff1 (fun u => !P u)) (hdiff2 (fun u => !P u))
          rw [← e2, ← e1]
          constructor
          · intro hne
            obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S' hne
            obtain ⟨w, h1, h2, -⟩ := (hS s).mp hs
            exact ⟨w, h1, h2⟩
          · rintro ⟨w, h1, h2⟩ he
            have := (hS (F'.map w)).mpr ⟨w, h1, h2, rfl⟩
            rw [he] at this; cases this
        simp only at h
        split at h
        · rename_i hemp
          simp only [Outcome.verdict.injEq] at h
          obtain ⟨rfl, -⟩ := h
          symm
          rw [noAdmA]
          rintro ⟨W, hW⟩
          have ha := (hposs (answerOfA A I q W)).mp ⟨W, hW, rfl⟩
          have : S' ≠ [] := hsat.mpr ha.2
          exact this (List.isEmpty_iff.mp hemp)
        · rename_i hne
          simp only [Outcome.verdict.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hS' : S' ≠ [] := by simpa using hne
          have hrest := hsat.mp hS'
          have key : ∀ a, (Reference.possOf F S).has a = (possSemA A I q).has a := by
            intro a
            rw [Bool.eq_iff_iff, hpA a, possSemA_has, hposs a]
            exact ⟨fun h1 => ⟨h1, hrest⟩, fun h1 => h1.1⟩
          have hpe : Reference.possOf F S = possSemA A I q := by
            have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
            simp only [Poss.has] at k1 k2 k3
            generalize Reference.possOf F S = p1 at k1 k2 k3
            generalize possSemA A I q = p2 at k1 k2 k3
            cases p1; cases p2
            simp only at k1 k2 k3
            rw [k1, k2, k3]
          rw [semanticAnswerA, hpe]


theorem goal {A : Atoms} {D : Decider} (hD : D.Decides A) (I : InputA) (q : Question) :
    (evalG (Supplied.constraintsG2 I D q) (Supplied.refVars I) (Supplied.gdom I) none none).1 =
      .verdict (semanticAnswerA A I q) := by
  unfold evalG
  simp only
  set cs := Supplied.constraintsG2 I D q with hcs
  set σ := (certifiedFixing cs).1 with hσdef
  let I0 : Input := ⟨I.nDesc, I.cands, ⟨0, ⟨fun i => i.elim0, fun i => i.elim0, []⟩, fun i => i.elim0⟩, I.reports, I.policy, I.constraints, I.laws⟩
  have hg : I0.gdom = Supplied.gdom I := rfl
  obtain ⟨hσ, hm⟩ := fixOKA I I0 hg cs
  obtain ⟨hsep, hP⟩ := partOf_sep (reduceG σ cs)
  have href : ∀ d, σ (.ref d) = none := fun d => certifiedFixing_ref cs d
  have hans : σ .ans = none := certifiedFixing_ans cs
  rw [coreW_none]
  obtain ⟨v, hv⟩ := closureCore_none_verdict σ (reduceG σ cs) (partOf (reduceG σ cs))
    (.ans :: ((reduceG σ cs).flatMap G.vars ++ Supplied.refVars I)) (Supplied.gdom I)
  rw [hv, closureCore_soundA hD I q I0 hg rfl σ hσ hm _ hsep hP _ ?_ ?_ ?_ ?_ none hv]
  · intro c hc u hu
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hu⟩))
  · exact List.mem_cons_self
  · intro u hu
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩ | hu
    · exact hans
    · obtain ⟨c0, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
      exact (vars_fixG σ c0 u hu).2
    · simp only [Supplied.refVars, List.mem_map] at hu
      obtain ⟨d, -, rfl⟩ := hu
      exact href d
  · intro d hd
    simp [Supplied.refVars, hd]

end Task
