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

/-- An input with a trivial organization, to reuse facts about domains. -/
def asInput (I : InputA) : Input :=
  ⟨I.nDesc, I.cands, ⟨0, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => []⟩, I.reports, I.policy, I.constraints, I.laws⟩

theorem gdom_as (I : InputA) : (asInput I).gdom = Supplied.gdom I := rfl

theorem gdom_ne (I : InputA) {u : GV} (hr : ∀ d, u = .ref d → d < I.nDesc → False) : Supplied.gdom I u ≠ [] :=
  gdom_ne_nil_of_undeclared (asInput I) fun d h hd => hr d h hd

theorem not_ref_of {I : InputA} {D : Decider} {q : Question} {u : GV} (hu : u ∉ Supplied.allVars2 I D q) :
    ∀ d, u = .ref d → d < I.nDesc → False := by
  rintro d rfl hd
  exact hu (by simp [Supplied.allVars2, Supplied.refVars, hd])

theorem core_sound {A : Atoms} {D : Decider} (hD : D.Decides A) (I : InputA) (q : Question)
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
  have hcovV1 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V1 := by
    intro c hc u hu
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    obtain ⟨hu0, hσu⟩ := vars_fixG σ c0 u hu
    exact List.mem_filter.mpr ⟨Supplied.allVars2_cover I D q c0 hc0 u hu0, by simp [hσu]⟩
  have hansV1 : GV.ans ∈ V1 :=
    List.mem_filter.mpr ⟨by simp [Supplied.allVars2], by simp [hσ.ans]⟩
  have hsplit := fun x => sol_split V1 (Supplied.gdom I) cs P hsep .ans hP x
  have hposs : ∀ a, PossibleAnsA A I q a ↔
      (∃ w, Sol (V1.filter P) (Supplied.gdom I) (cs.filter (inside P)) w ∧ w .ans = a.code) ∧
      (∃ w, Sol (V1.filter (fun u => !P u)) (Supplied.gdom I) (cs.filter (fun c => !inside P c)) w) := by
    intro a
    rw [← Supplied.ground2_iff_semantic I D hD q (Supplied.allVars2 I D q) (fun u hu => hu) a, ← hsplit a.code]
    have := fix_iff (Supplied.gdom I) (Supplied.allVars2 I D q) (Supplied.constraintsG2 I D q) σ hσ
      (Supplied.allVars2_cover I D q) hm a.code
    rw [hcs, hV1]
    unfold reduceG
    simp only [sol_dropTT]
    rw [← this]
    simp only [Sol, and_assoc]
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
  have hdiff1 : ∀ (Q : GV → Bool) u, u ∈ V.filter Q → u ∉ V1.filter Q → Supplied.gdom I u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    refine gdom_ne I (not_ref_of (D := D) (q := q) fun hA => ?_)
    exact hn (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hA, by simp [hVf u hu'.1]⟩, hu'.2⟩)
  have hdiff2 : ∀ (Q : GV → Bool) u, u ∈ V1.filter Q → u ∉ V.filter Q → Supplied.gdom I u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    apply gdom_ne I
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hu'.2⟩)
  have hextra : ∀ (Q : GV → Bool) u, (Q u && (σ u).isNone) = true → u ∉ V.filter Q → Supplied.gdom I u ≠ [] := by
    intro Q u hk hn
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    apply gdom_ne I
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hk.1⟩)
  have hfalse : (∀ a, ¬ PossibleAnsA A I q a) → Verdict.noAdmissible = semanticAnswerA A I q := by
    intro hn
    have k : ∀ a, (possSemA A I q).has a = false := fun a => by
      rw [Bool.eq_false_iff]; exact fun ht => hn a ((possSemA_has A I q a).1 ht)
    have k1 := k .yes; have k2 := k .no; have k3 := k .inapplicable
    simp only [Poss.has] at k1 k2 k3
    simp only [semanticAnswerA, Verdict.ofPoss, k1, k2, k3]
  unfold closureCore at h
  simp only at h
  generalize eA : solveBlock (Supplied.gdom I) (cs.filter (inside P)) (V.filter P) _ (fun u => P u && (σ u).isNone)
    (· == .ans) b = rA at h
  cases rA with
  | exhausted i ops => simp at h
  | done F S opsA mxA =>
    obtain ⟨vsA, hsubA, hextA, posA, lastA, hposA, hrunA⟩ :=
      solveBlock_spec (Supplied.gdom I) _ _ _ _ _ b (hcovIn V hVc) eA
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
      simp only [Sol, blockProblem, and_assoc]
    simp only at h
    split at h
    · rename_i hnone
      simp only [Outcome.verdict.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine hfalse fun a hp => ?_
      have := (hpA a).mpr ((hposs a).1 hp).1
      have hn : ((Reference.possOf F S).yes = false ∧ (Reference.possOf F S).no = false) ∧
          (Reference.possOf F S).inap = false := by
        simpa using hnone
      obtain ⟨⟨hy, hn'⟩, hi⟩ := hn
      cases a <;> simp only [Poss.has] at this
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
          exact hfalse fun a hp => hsat.mpr ((hposs a).1 hp).2 (List.isEmpty_iff.mp hemp)
        · rename_i hne
          simp only [Outcome.verdict.injEq] at h
          obtain ⟨rfl, -⟩ := h
          have hrest := hsat.mp (by simpa using hne)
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

theorem solveBlockW_none (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool)
    (b : Option Nat) : solveBlockW dom cs need pref keep out b none = solveBlock dom cs need pref keep out b := by
  unfold solveBlockW solveBlock
  simp only [Problem.runW_none]

theorem coreW_none_verdict (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV)
    (dom : GV → List Nat) : ∃ v, (closureCoreW σ cs P V dom none none).1 = .verdict v := by
  obtain ⟨v, hv⟩ := closureCore_none_verdict σ cs P V dom
  refine ⟨v, ?_⟩
  rw [← hv]
  unfold closureCoreW closureCore
  simp only [solveBlockW_none, Option.map_none]

theorem fix_ok (I : InputA) (cs : List G) :
    FixOK (Supplied.gdom I) (certifiedFixing cs).1 ∧ ∀ c ∈ cs, monoOK (certifiedFixing cs).1 true c = true :=
  certifiedFixing_ok (asInput I) cs

theorem goal {A : Atoms} {D : Decider} (hD : D.Decides A) (I : InputA) (q : Question) :
    (evalG (Supplied.constraintsG2 I D q) (Supplied.refVars I) (Supplied.gdom I) none none).1 =
      .verdict (semanticAnswerA A I q) := by
  unfold evalG
  simp only
  set cs := Supplied.constraintsG2 I D q with hcs
  obtain ⟨hσ, hm⟩ := fix_ok I cs
  obtain ⟨hsep, hP⟩ := partOf_sep (reduceG (certifiedFixing cs).1 cs)
  obtain ⟨hVc, hVa, hVf, hVr⟩ := varsOf_spec (asInput I) _ cs (certifiedFixing_ref _) (certifiedFixing_ans _)
  obtain ⟨v, hv⟩ := coreW_none_verdict (certifiedFixing cs).1 (reduceG (certifiedFixing cs).1 cs)
    (partOf (reduceG (certifiedFixing cs).1 cs)) (varsOf (asInput I) (reduceG (certifiedFixing cs).1 cs))
    (Supplied.gdom I)
  have hs := core_sound hD I q _ hσ hm _ hsep hP _ hVc hVa hVf hVr none (closureCoreW_verdict hv)
  rw [← hs, ← hv]
  rfl

end Task
