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

theorem gdom_neA (I : InputA) {u : GV} (h : ∀ d, u = .ref d → ¬ d < I.nDesc) : Supplied.gdom I u ≠ [] := by
  cases u with
  | ref d => simp [Supplied.gdom, InputA.refDom, InputA.candOf, h d rfl]
  | _ => simp [Supplied.gdom]

theorem noAdm_iff {A : Atoms} {I : InputA} {q : Question} :
    semanticAnswerA A I q = .noAdmissible ↔ ¬ ∃ W, AdmissibleA A I W := by
  have key : (∃ W, AdmissibleA A I W) ↔ ∃ a, PossibleAnsA A I q a :=
    ⟨fun ⟨W, h⟩ => ⟨_, W, h, rfl⟩, fun ⟨_, W, h, _⟩ => ⟨W, h⟩⟩
  have k := fun a => Reference.possSemA_has A I q a
  have k1 := k .yes; have k2 := k .no; have k3 := k .inapplicable
  rw [key, semanticAnswerA]
  simp only [Poss.has] at k1 k2 k3
  have e : (∃ a, PossibleAnsA A I q a) ↔ PossibleAnsA A I q .yes ∨ PossibleAnsA A I q .no ∨ PossibleAnsA A I q .inapplicable :=
    ⟨by rintro ⟨_ | _ | _, h⟩ <;> tauto, by rintro (h | h | h) <;> exact ⟨_, h⟩⟩
  rw [e, ← k1, ← k2, ← k3]
  generalize possSemA A I q = p
  rcases p with ⟨_ | _, _ | _, _ | _⟩ <;> simp [Verdict.ofPoss]

theorem fixA (I : InputA) (m : Std.HashMap GV Nat) : FixOK (Supplied.gdom I) (fixingOf m) := by
  refine ⟨fun u k h => ?_, by simp [fixingOf, apparent]⟩
  unfold fixingOf at h
  cases u with
  | ex b =>
    simp only [apparent, ite_true] at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, by assumption⟩
      · cases h
    · cases h
  | val a b =>
    simp only [apparent, ite_true] at h
    split at h
    · split at h
      · cases h; exact ⟨rfl, by assumption⟩
      · cases h
    · cases h
  | ref d => simp [apparent] at h
  | ans => simp [apparent] at h
  | aux k => simp [apparent] at h

theorem certA (I : InputA) (cs : List G) :
    FixOK (Supplied.gdom I) (certifiedFixing cs).1 ∧ ∀ c ∈ cs, monoOK (certifiedFixing cs).1 true c = true := by
  unfold certifiedFixing
  simp only
  split
  · rename_i h
    exact ⟨fixA I _, List.all_eq_true.mp h⟩
  · refine ⟨⟨fun _ _ h => by simp at h, rfl⟩, fun c _ => ?_⟩
    -- with no fixed variable every constraint passes
    have key : ∀ (g : G) (p : Bool), monoOK (fun _ => none) p g = true := by
      intro g
      induction g with
      | tt => intro p; rfl
      | ff => intro p; rfl
      | not g ih => intro p; exact ih _
      | and g h ih1 ih2 => intro p; simp [monoOK, ih1, ih2]
      | or g h ih1 ih2 => intro p; simp [monoOK, ih1, ih2]
      | inSet u ks => intro p; rfl
      | bit u => intro p; rfl
    exact key c true

theorem reduce_iffA (I : InputA) (D : Decider) (q : Question) (σ : Fixing) (hσ : FixOK (Supplied.gdom I) σ)
    (hm : ∀ c ∈ Supplied.constraintsG2 I D q, monoOK σ true c = true) (x : Nat) :
    (∃ w, Sol (Supplied.allVars2 I D q) (Supplied.gdom I) (Supplied.constraintsG2 I D q) w ∧ w .ans = x) ↔
      ∃ w, Sol (unfixed σ (Supplied.allVars2 I D q)) (Supplied.gdom I) (reduceG σ (Supplied.constraintsG2 I D q)) w ∧ w .ans = x := by
  rw [fix_iff (Supplied.gdom I) (Supplied.allVars2 I D q) (Supplied.constraintsG2 I D q) σ hσ (Supplied.allVars2_cover I D q) hm x]
  unfold reduceG
  simp only [sol_dropTT]

theorem reduce_varsA (I : InputA) (D : Decider) (q : Question) (σ : Fixing) :
    ∀ c ∈ reduceG σ (Supplied.constraintsG2 I D q), ∀ u ∈ c.vars, u ∈ unfixed σ (Supplied.allVars2 I D q) := by
  intro c hc u hu
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
  obtain ⟨hu0, hσu⟩ := vars_fixG σ c0 u hu
  exact List.mem_filter.mpr ⟨Supplied.allVars2_cover I D q c0 hc0 u hu0, by simp [hσu]⟩

theorem blockW_none (dom : GV → List Nat) (cs : List G) (need pref : List GV) (keep out : GV → Bool) :
    ∃ F S ops mx, solveBlockW dom cs need pref keep out none none = .done F S ops mx := by
  unfold solveBlockW
  simp only [Problem.runW_none]
  split
  · exact problem_run_none_done _ _ _
  · exact problem_run_none_done _ _ _

theorem coreW_none (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV)
    (dom : GV → List Nat) : ∃ v, (closureCoreW σ cs P V dom none none).1 = .verdict v := by
  unfold closureCoreW
  simp only
  obtain ⟨F, S, ops, mx, hA⟩ := blockW_none dom (cs.filter (inside P)) (V.filter P)
    (blockOrder (cs.filter (inside P)) [GV.ans] (V.filter P))
    (fun u => P u && (σ u).isNone) (· == .ans)
  rw [hA]
  simp only [Option.map_none]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨F', S', ops', mx', hR⟩ := blockW_none dom (cs.filter (fun c => !inside P c))
      (V.filter (fun u => !P u))
      (blockOrder (cs.filter (fun c => !inside P c)) [] (V.filter (fun u => !P u)))
      (fun u => !P u && (σ u).isNone) (fun _ => false)
    rw [hR]
    simp only
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem core_sound {A : Atoms} {D : Decider} (hD : D.Decides A) (I : InputA) (q : Question) 
    (σ : Fixing) (hσ : FixOK (Supplied.gdom I) σ) (hm : ∀ c ∈ Supplied.constraintsG2 I D q, monoOK σ true c = true)
    (P : GV → Bool) (hsep : Separated P (reduceG σ (Supplied.constraintsG2 I D q))) (hP : P .ans = true)
    (V : List GV) (hVc : ∀ c ∈ reduceG σ (Supplied.constraintsG2 I D q), ∀ u ∈ c.vars, u ∈ V)
    (hVa : GV.ans ∈ V) (hVf : ∀ u ∈ V, σ u = none) (hVr : ∀ d < I.nDesc, GV.ref d ∈ V)
    (dom : GV → List Nat) (hdom : dom = (Supplied.gdom I))
    (b : Option Nat) {v : Verdict}
    (h : (closureCore σ (reduceG σ (Supplied.constraintsG2 I D q)) P V dom b).1 = .verdict v) :
    v = semanticAnswerA A I q := by
  classical
  subst hdom
  set cs := reduceG σ (Supplied.constraintsG2 I D q) with hcs
  set V1 := unfixed σ (Supplied.allVars2 I D q) with hV1
  have hcovV1 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V1 := reduce_varsA I D q σ
  have hansV1 : GV.ans ∈ V1 :=
    List.mem_filter.mpr ⟨by simp [Supplied.allVars2], by simp [hσ.ans]⟩
  -- the semantic answer through the reduced problem and the split
  have hsplit := fun x => sol_split V1 (Supplied.gdom I) cs P hsep .ans hP x
  have hposs : ∀ a, PossibleAnsA A I q a ↔
      (∃ w, Sol (V1.filter P) (Supplied.gdom I) (cs.filter (inside P)) w ∧ w .ans = a.code) ∧
      (∃ w, Sol (V1.filter (fun u => !P u)) (Supplied.gdom I) (cs.filter (fun c => !inside P c)) w) := by
    intro a
    rw [← Supplied.ground2_iff_semantic I D hD q (Supplied.allVars2 I D q) (fun u hu => hu) a]
    have := reduce_iffA I D q σ hσ hm a.code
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
    apply gdom_neA I
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨by simp [Supplied.allVars2, Supplied.refVars, hd], by simp [hVf _ hu'.1]⟩, hu'.2⟩)
  have hdiff2 : ∀ (Q : GV → Bool) u, u ∈ V1.filter Q → u ∉ V.filter Q → (Supplied.gdom I) u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    apply gdom_neA I
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hu'.2⟩)
  -- extra variables a block search may add have nonempty domains
  have hextra : ∀ (Q : GV → Bool) u, (Q u && (σ u).isNone) = true → u ∉ V.filter Q → (Supplied.gdom I) u ≠ [] := by
    intro Q u hk hn
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    apply gdom_neA I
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
      rw [noAdm_iff]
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
          rw [noAdm_iff]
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
            rw [Bool.eq_iff_iff, hpA a, Reference.possSemA_has, hposs a]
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
  obtain ⟨hσ, hm⟩ := certA I (Supplied.constraintsG2 I D q)
  obtain ⟨hsep, hP⟩ := partOf_sep (reduceG (certifiedFixing (Supplied.constraintsG2 I D q)).1 (Supplied.constraintsG2 I D q))
  obtain ⟨v, hv⟩ := coreW_none (certifiedFixing (Supplied.constraintsG2 I D q)).1
    (reduceG (certifiedFixing (Supplied.constraintsG2 I D q)).1 (Supplied.constraintsG2 I D q))
    (partOf (reduceG (certifiedFixing (Supplied.constraintsG2 I D q)).1 (Supplied.constraintsG2 I D q)))
    (.ans :: ((reduceG (certifiedFixing (Supplied.constraintsG2 I D q)).1 (Supplied.constraintsG2 I D q)).flatMap G.vars
      ++ Supplied.refVars I)) (Supplied.gdom I)
  refine hv.trans (congrArg _ ?_)
  refine core_sound hD I q _ hσ hm _ hsep hP _ ?_ (by simp) ?_ ?_ _ rfl none (closureCoreW_verdict hv)
  · intro c hc u hu
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hu⟩))
  · intro u hu
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩ | hu
    · exact hσ.ans
    · obtain ⟨c0, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
      exact (vars_fixG _ c0 u hu).2
    · simp only [Supplied.refVars, List.mem_map] at hu
      obtain ⟨d, -, rfl⟩ := hu
      exact certifiedFixing_ref _ _
  · intro d hd
    simp [Supplied.refVars, hd]

end Task

#print axioms Task.goal
