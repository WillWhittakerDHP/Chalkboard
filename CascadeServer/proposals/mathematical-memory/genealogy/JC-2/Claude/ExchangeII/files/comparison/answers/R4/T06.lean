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

theorem sbW_none (dom : GV → List ℕ) (cs : List G) (need pref : List GV) (keep out : GV → Bool) (b : Option ℕ) :
    solveBlockW dom cs need pref keep out b none = solveBlock dom cs need pref keep out b := by
  unfold solveBlockW solveBlock
  simp only [Problem.runW_none]

theorem ccW_none (σ : Fixing) (cs : List G) (P : GV → Bool) (V : List GV) (dom : GV → List ℕ) (b : Option ℕ) :
    closureCoreW σ cs P V dom b none = closureCore σ cs P V dom b := by
  unfold closureCoreW closureCore
  simp only [sbW_none, Option.map_none]

theorem fixOK_cert (I : InputA) (cs : List G) :
    FixOK (Supplied.gdom I) (certifiedFixing cs).1 ∧ ∀ c ∈ cs, monoOK (certifiedFixing cs).1 true c = true := by
  refine ⟨?_, ?_⟩
  · have h0 : FixOK (Supplied.gdom I) (fun _ => none) := ⟨fun _ _ h => by simp at h, rfl⟩
    have h1 : ∀ m, FixOK (Supplied.gdom I) (fixingOf m) := by
      intro m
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
    unfold certifiedFixing
    simp only
    split
    · exact h1 _
    · exact h0
  · unfold certifiedFixing
    simp only
    split
    · rename_i h
      exact List.all_eq_true.mp h
    · intro c _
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

theorem gdom_ne (I : InputA) {u : GV} (h : ∀ d, u = .ref d → ¬ d < I.nDesc) : Supplied.gdom I u ≠ [] := by
  cases u with
  | ref d => simp [Supplied.gdom, InputA.refDom, InputA.candOf, h d rfl]
  | ex b => simp [Supplied.gdom]
  | val a b => simp [Supplied.gdom]
  | ans => simp [Supplied.gdom]
  | aux k => simp [Supplied.gdom]

theorem goal {A : Atoms} {D : Decider} (hD : D.Decides A) (I : InputA) (q : Question) :
    (evalG (Supplied.constraintsG2 I D q) (Supplied.refVars I) (Supplied.gdom I) none none).1 =
      .verdict (semanticAnswerA A I q) := by
  classical
  set σ := (certifiedFixing (Supplied.constraintsG2 I D q)).1 with hσdef
  set cs := reduceG σ (Supplied.constraintsG2 I D q) with hcs
  set P := partOf cs with hPdef
  set V : List GV := .ans :: (cs.flatMap G.vars ++ Supplied.refVars I) with hVdef
  obtain ⟨hσ, hm⟩ := fixOK_cert I (Supplied.constraintsG2 I D q)
  rw [← hσdef] at hσ hm
  obtain ⟨hsep, hP⟩ := partOf_sep cs
  rw [← hPdef] at hsep hP
  have hr : ∀ d, σ (.ref d) = none := certifiedFixing_ref _
  have ha : σ .ans = none := hσ.ans
  have hVc : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V := fun c hc u hu => by
    simp only [hVdef, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact Or.inr (Or.inl ⟨c, hc, hu⟩)
  have hVa : GV.ans ∈ V := List.mem_cons_self
  have hVf : ∀ u ∈ V, σ u = none := fun u hu => by
    simp only [hVdef, List.mem_cons, List.mem_append, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨c, hc, hu⟩ | hu
    · exact ha
    · obtain ⟨c0, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
      exact (vars_fixG σ c0 u hu).2
    · simp only [Supplied.refVars, List.mem_map] at hu
      obtain ⟨d, -, rfl⟩ := hu
      exact hr d
  have hVr : ∀ d < I.nDesc, GV.ref d ∈ V := fun d hd => by simp [hVdef, Supplied.refVars, hd]
  show (closureCoreW σ cs P V (Supplied.gdom I) none none).1 = _
  rw [ccW_none]
  obtain ⟨v, h⟩ := closureCore_none_verdict σ cs P V (Supplied.gdom I)
  rw [h]
  congr 1
  set V1 := unfixed σ (Supplied.allVars2 I D q) with hV1
  have hcovV1 : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ V1 := by
    intro c hc u hu
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    obtain ⟨hu0, hσu⟩ := vars_fixG σ c0 u hu
    exact List.mem_filter.mpr ⟨Supplied.allVars2_cover I D q c0 hc0 u hu0, by simp [hσu]⟩
  have hansV1 : GV.ans ∈ V1 :=
    List.mem_filter.mpr ⟨by simp [Supplied.allVars2], by simp [ha]⟩
  have hsplit := fun x => sol_split V1 (Supplied.gdom I) cs P hsep .ans hP x
  have hposs : ∀ a, PossibleAnsA A I q a ↔
      (∃ w, Sol (V1.filter P) (Supplied.gdom I) (cs.filter (inside P)) w ∧ w .ans = a.code) ∧
      (∃ w, Sol (V1.filter (fun u => !P u)) (Supplied.gdom I) (cs.filter (fun c => !inside P c)) w) := by
    intro a
    rw [← Supplied.ground2_iff_semantic I D hD q (Supplied.allVars2 I D q) (fun u hu => hu) a]
    have h1 := fix_iff (Supplied.gdom I) (Supplied.allVars2 I D q) (Supplied.constraintsG2 I D q) σ hσ
      (Supplied.allVars2_cover I D q) hm a.code
    have h2 : (∃ w, Sol V1 (Supplied.gdom I) ((Supplied.constraintsG2 I D q).map (fixG σ)) w ∧ w .ans = a.code) ↔
        ∃ w, Sol V1 (Supplied.gdom I) cs w ∧ w .ans = a.code := by
      rw [hcs]; unfold reduceG; simp only [sol_dropTT]
    have h3 := (h1.trans h2).trans (hsplit a.code)
    refine Iff.trans ?_ h3
    constructor
    · rintro ⟨w, x, y, z⟩; exact ⟨w, ⟨x, y⟩, z⟩
    · rintro ⟨w, ⟨x, y⟩, z⟩; exact ⟨w, x, y, z⟩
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
    apply gdom_ne
    rintro d rfl hd
    refine hn (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, by simp [hr]⟩, hu'.2⟩)
    simp [Supplied.allVars2, Supplied.refVars, hd]
  have hdiff2 : ∀ (Q : GV → Bool) u, u ∈ V1.filter Q → u ∉ V.filter Q → Supplied.gdom I u ≠ [] := by
    intro Q u hu hn
    have hu' := List.mem_filter.mp hu
    apply gdom_ne
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hu'.2⟩)
  have hextra : ∀ (Q : GV → Bool) u, (Q u && (σ u).isNone) = true → u ∉ V.filter Q → Supplied.gdom I u ≠ [] := by
    intro Q u hk hn
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    apply gdom_ne
    rintro d rfl hd
    exact hn (List.mem_filter.mpr ⟨hVr d hd, hk.1⟩)
  have none_case : (∀ a, ¬ PossibleAnsA A I q a) → Verdict.noAdmissible = semanticAnswerA A I q := by
    intro hno
    have e : possSemA A I q = ⟨false, false, false⟩ := by
      have k : ∀ a, (possSemA A I q).has a = false := fun a => by
        rw [Bool.eq_false_iff]; exact fun c => hno a ((possSemA_has A I q a).1 c)
      have k1 := k .yes; have k2 := k .no; have k3 := k .inapplicable
      simp only [Poss.has] at k1 k2 k3
      generalize possSemA A I q = p at k1 k2 k3 ⊢
      cases p
      simp only at k1 k2 k3
      rw [k1, k2, k3]
    rw [semanticAnswerA, e]; rfl
  unfold closureCore at h
  simp only at h
  generalize eA : solveBlock (Supplied.gdom I) (cs.filter (inside P)) (V.filter P) _ (fun u => P u && (σ u).isNone)
    (· == .ans) none = rA at h
  cases rA with
  | exhausted i ops => simp at h
  | done F S opsA mxA =>
    obtain ⟨vsA, hsubA, hextA, posA, lastA, hposA, hrunA⟩ :=
      solveBlock_spec (Supplied.gdom I) _ _ _ _ _ none (hcovIn V hVc) eA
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
    · rename_i hnone
      simp only [Outcome.verdict.injEq] at h
      obtain ⟨rfl, -⟩ := h
      apply none_case
      intro a hp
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
        (fun u => !P u && (σ u).isNone) (fun _ => false) none = rR at h
      cases rR with
      | exhausted i ops => simp at h
      | done F' S' opsR mxR =>
        obtain ⟨vsR, hsubR, hextR, posR, lastR, hposR, hrunR⟩ :=
          solveBlock_spec (Supplied.gdom I) _ _ _ _ _ none (hcovOut V hVc) eR
        have hsat : S' ≠ [] ↔ ∃ w, Sol (V1.filter (fun u => !P u)) (Supplied.gdom I)
            (cs.filter (fun c => !inside P c)) w := by
          obtain ⟨-, hS⟩ := Problem.run_spec hposR hrunR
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
          apply none_case
          intro a hp
          exact hsat.mpr ((hposs a).1 hp).2 (List.isEmpty_iff.mp hemp)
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

end Task

#print axioms Task.goal
