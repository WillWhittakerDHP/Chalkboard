import Pooled
import Mathlib.Tactic
set_option autoImplicit false
open Finset
namespace Exchange
open Classical
variable {M T B W : Type} [Fintype M] [AddCommMonoid W]

/-- One command: a mask `c.1` and a fill `c.2`; the items in the mask are overwritten. -/
noncomputable def act (A : T → M → Prop) (fill : B → M → W) (s : M → W) (c : T × B) : M → W :=
  fun m => if A c.1 m then fill c.2 m else s m
noncomputable def run (A : T → M → Prop) (fill : B → M → W) (s : M → W) (w : List (T × B)) : M → W :=
  w.foldl (act A fill) s
noncomputable def read (s : M → W) : W := ∑ m, s m
/-- The word touches the item. -/
def Hit (A : T → M → Prop) (w : List (T × B)) (m : M) : Prop := ∃ c ∈ w, A c.1 m
/-- Which masks contain the item. -/
noncomputable def prof (A : T → M → Prop) (m : M) : T → Bool := fun t => decide (A t m)
noncomputable def profiles (A : T → M → Prop) : Finset (T → Bool) := univ.image (prof A)

omit [Fintype M] in
theorem run_hit (A : T → M → Prop) (fill : B → M → W) (w : List (T × B)) : ∃ F : M → W, ∀ (s : M → W) (m : M),
    run A fill s w m = if Hit A w m then F m else s m := by
  induction w with
  | nil => exact ⟨fun _ => 0, fun s m => by simp [run, Hit]⟩
  | cons c w ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨fun m => if Hit A w m then F m else fill c.2 m, fun s m => ?_⟩
    have := hF (act A fill s c) m
    simp only [run, List.foldl_cons] at this ⊢
    rw [this]
    by_cases h1 : Hit A w m
    · have h2 : Hit A (c :: w) m := let ⟨d, hd, e⟩ := h1; ⟨d, List.mem_cons_of_mem _ hd, e⟩
      simp [h1, h2]
    · by_cases h3 : A c.1 m
      · have h2 : Hit A (c :: w) m := ⟨c, List.mem_cons_self, h3⟩
        simp [h1, h2, act, h3]
      · have h2 : ¬ Hit A (c :: w) m := by
          rintro ⟨d, hd, e⟩
          rcases List.mem_cons.1 hd with rfl | hd
          exacts [h3 e, h1 ⟨d, hd, e⟩]
        simp [h1, h2, act, h3]

/-- The total of what a set of masks leaves untouched. -/
noncomputable def left (A : T → M → Prop) (s : M → W) (K : Finset T) : W := ∑ m with ∀ t ∈ K, ¬ A t m, s m

theorem read_run (A : T → M → Prop) (fill : B → M → W) (w : List (T × B)) : ∃ c : W, ∀ s : M → W,
    read (run A fill s w) = c + left A s (w.map Prod.fst).toFinset := by
  obtain ⟨F, hF⟩ := run_hit A fill w
  refine ⟨∑ m with Hit A w m, F m, fun s => ?_⟩
  simp only [read, hF, left]
  rw [sum_ite]
  congr 2
  ext m
  constructor
  · intro h
    refine mem_filter.2 ⟨mem_univ _, fun t ht ha => (mem_filter.1 h).2 ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht); exact ⟨c, hc, ha⟩
  · intro h
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rintro ⟨c, hc, ha⟩
    exact (mem_filter.1 h).2 _ (List.mem_toFinset.2 (List.mem_map.2 ⟨c, hc, rfl⟩)) ha

noncomputable def weight (A : T → M → Prop) (s : M → W) (p : T → Bool) : W := ∑ m with prof A m = p, s m
def ob (t : T) (p : T → Bool) : Bool := p t

theorem pooled_weight (A : T → M → Prop) (s : M → W) (K : Finset T) (a : T → Bool) :
    SuffM7.pooled ob (profiles A) (weight A s) K a = ∑ m with ∀ t ∈ K, prof A m t = a t, s m := by
  simp only [SuffM7.pooled, weight, profiles, ob]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun m => ∀ t ∈ K, prof A m t = a t)
    (t := (univ.image (prof A)).filter fun p => ∀ t ∈ K, p t = a t) (g := prof A)
    (fun m hm => mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 hm).2⟩)]
  refine sum_congr (by unfold ob; congr!) fun p hp => ?_
  refine sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ (mem_filter.1 hp).2, h⟩, fun h => h.2⟩

/-- Totals of untouched items give all joint totals, when addition cancels. -/
theorem all_patterns [IsCancelAdd W] (A : T → M → Prop) (s s' : M → W) (k : ℕ)
    (h : ∀ K : Finset T, K.card ≤ k → left A s K = left A s' K) :
    ∀ (n : ℕ) (K : Finset T) (a : T → Bool), (K.filter fun t => a t = true).card = n → K.card ≤ k →
      (∑ m with ∀ t ∈ K, prof A m t = a t, s m) = ∑ m with ∀ t ∈ K, prof A m t = a t, s' m := by
  intro n
  induction n with
  | zero =>
    intro K a h0 hK
    have e : ∀ t ∈ K, a t = false := fun t ht => by
      by_contra hc
      have : t ∈ K.filter fun t => a t = true := mem_filter.2 ⟨ht, by simpa using hc⟩
      rw [card_eq_zero.1 h0] at this; simp at this
    have := h K hK
    simp only [left] at this
    have f : (univ.filter fun m => ∀ t ∈ K, prof A m t = a t) = univ.filter fun m => ∀ t ∈ K, ¬ A t m := by
      ext m; simp only [mem_filter, mem_univ, true_and]
      exact forall₂_congr fun t ht => by rw [e t ht]; simp [prof]
    rw [f]; exact this
  | succ n ih =>
    intro K a hn hK
    obtain ⟨t, ht⟩ : (K.filter fun t => a t = true).Nonempty := card_pos.1 (by omega)
    obtain ⟨htK, hta⟩ := mem_filter.1 ht
    have key : ∀ r : M → W, (∑ m with ∀ u ∈ K, prof A m u = a u, r m) +
        (∑ m with ∀ u ∈ K, prof A m u = Function.update a t false u, r m) =
        ∑ m with ∀ u ∈ K.erase t, prof A m u = a u, r m := by
      intro r
      rw [← sum_filter_add_sum_filter_not (univ.filter fun m => ∀ u ∈ K.erase t, prof A m u = a u)
        (fun m => prof A m t = true) r, filter_filter, filter_filter]
      congr 2
      · ext m; simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun g => ⟨fun u hu => g u (mem_of_mem_erase hu), (g t htK).trans hta⟩, fun g u hu => ?_⟩
        by_cases e : u = t
        · subst e; exact g.2.trans hta.symm
        · exact g.1 u (mem_erase.2 ⟨e, hu⟩)
      · ext m; simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun g => ⟨fun u hu => ?_, ?_⟩, fun g u hu => ?_⟩
        · have := g u (mem_of_mem_erase hu); rwa [Function.update_of_ne (ne_of_mem_erase hu)] at this
        · have := g t htK; rw [Function.update_self] at this; simp [this]
        · by_cases e : u = t
          · subst e; rw [Function.update_self]; simpa using g.2
          · rw [Function.update_of_ne e]; exact g.1 u (mem_erase.2 ⟨e, hu⟩)
    have c1 : (K.filter fun u => Function.update a t false u = true).card = n := by
      have : (K.filter fun u => Function.update a t false u = true) = (K.filter fun u => a u = true).erase t := by
        ext u; simp only [mem_filter, mem_erase]
        by_cases e : u = t
        · subst e; simp
        · simp [Function.update_of_ne e, e]
      rw [this, card_erase_of_mem ht, hn]; rfl
    have c2 : ((K.erase t).filter fun u => a u = true).card = n := by
      rw [filter_erase, card_erase_of_mem ht, hn]; rfl
    have e1 := ih K _ c1 hK
    have e2 := ih (K.erase t) a c2 ((card_erase_le).trans hK)
    rw [← key s, ← key s', e1] at e2
    exact add_right_cancel e2

/-- Codex's depth bound for concrete menus, from the other team's theorem on totals: if addition cancels and there
are fewer than `2 ^ (k+1)` profiles, states that agree after every word of length at most `k` agree after every word. -/
theorem depth_log [IsCancelAdd W] (A : T → M → Prop) (fill : B → M → W) [Nonempty B] (s s' : M → W) (k : ℕ)
    (hP : (profiles A).card < 2 ^ (k + 1))
    (h : ∀ w : List (T × B), w.length ≤ k → read (run A fill s w) = read (run A fill s' w)) :
    ∀ w : List (T × B), read (run A fill s w) = read (run A fill s' w) := by
  have hl : ∀ K : Finset T, K.card ≤ k → left A s K = left A s' K := by
    intro K hK
    obtain ⟨b⟩ := ‹Nonempty B›
    obtain ⟨c, hc⟩ := read_run A fill (K.toList.map fun t => (t, b))
    have := h (K.toList.map fun t => (t, b)) (by simpa using hK)
    rw [hc, hc] at this
    have e : (List.map Prod.fst (K.toList.map fun t => (t, b))).toFinset = K := by ext; simp
    rw [e] at this
    exact add_left_cancel this
  have hd := SuffM7.determines_of_card_lt (W := W) (obs := ob) (S := profiles A) (k := k)
    (fun p _ q _ e => funext e) hP (weight A s) (weight A s') fun K hK a => by
      rw [pooled_weight, pooled_weight]; exact all_patterns A s s' k hl _ K a rfl hK
  have full : ∀ K : Finset T, left A s K = left A s' K := by
    intro K
    have g : ∀ r : M → W, left A r K = SuffM7.pooled ob (profiles A) (weight A r) K fun _ => false := fun r => by
      rw [pooled_weight]; simp only [left]; congr 1; ext m; simp [prof]
    rw [g, g]
    refine sum_congr rfl fun p hp => hd p ?_
    simp only [mem_filter] at hp; exact hp.1
  intro w
  obtain ⟨c, hc⟩ := read_run A fill w
  rw [hc, hc, full]
#print axioms depth_log
end Exchange
