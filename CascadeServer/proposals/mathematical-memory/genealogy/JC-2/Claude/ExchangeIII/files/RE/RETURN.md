# Never lost: a local property, and one list for all

All of it is in `Main.lean` (imports `Lists`; no sorry, no new axiom, no native_decide).

A goal `I` *lasts* if no act takes a state out of it, and is *`k`-local* if a set of situations lies in `I` as soon as its parts of at most `k` situations do. `Γ` is *safe* if, whatever has been done and read, `I` can still be reached. `Γ` is finite in the positive results.

## Strongest result

**`safe_local`.** Let acts have any number of readings and effects but never be blocked. Let `I` be closed under subsets, lasting and `k`-local. Then `Γ` is safe iff every part of at most `k` situations is safe.

**`exists_settles`, `safe_iff`.** If the acts are exact and `∅ ∈ I`, plans for the small parts already give one fixed list, chosen without looking, that settles all of `Γ`.

**Length of the list,** if each small part is settled within `N` acts after any history:
- at most `N · (number of parts of size ≤ k)` (`exists_settles_card`);
- at most `N(⌊|E|^N · k · log(|Γ|+1)⌋ + 1)` for finite nonempty `E` (`exists_settles_log`).

Neither bound mentions the family the acts move in; `exists_list` gave `|F|⁴` for that closed family. "Know `f` for good" is a case with `k = 2` (`settled_goal`, `settled_eq_lasting`, `exists_list_log`).

## Each hypothesis is needed (proved)

- **Never blocked**, for every `k`: `need_open`.
- **Lasting**, for every `k`: `need_lasts`.
- **Safe, not just "can be settled now"**, for every `k`: `need_safe`.
- **Finite `Γ`**: `need_finite_and_log`. With two blind acts, any single situation wins in one act from anywhere, but all situations together never win.
- **Exact, for a fixed list**: `need_exact`. A start that is safe and settled in two acts by choosing, but by no fixed list.

Not tested: dropping "closed under subsets".

## The bounds (proved, `N = 1`)

- `need_finite_and_log`: `2^L` situations that need more than `L` acts, so `log |Γ|` is the right order for two acts.
- `need_card`: with `q` acts, at most `⌊(q/(q-1))^L · L log q⌋ + 1` situations need more than `L` acts. For large `L` this makes `L` about `(q-1) log |Γ|`, so the factor `|E|` is right at `N = 1`. (The asymptotic reading is by hand; the inequality is proved.)
- `need_parts`: with many acts at hand, `n` situations can need `n.choose k` acts, so no logarithm is possible there, and the order `n^k` of the first bound is right for fixed `k`.

## Checked by computer first

3000 random exact machines with 3–5 states and `k ≤ 3`: safety was `k`-local every time. The sample missed that "can be settled now" is not local; `need_safe` proves it.

## What failed or changed

- I expected several effects to break locality, and had a sketch of a counterexample. It refuted only "every small part can be settled now". Under safety, locality holds for every unblocked act; what is lost is the fixed list. So the question became "is *never lost* local?" (questions 1 and 4).
- The dependence on `N` is not settled. By hand only: coding letters as blocks of `b` bits, with `N = 2b-1`, should force about `2^(N/2) · log |Γ|`, so exponential growth looks real. The proved upper bound has `2^N`.
- With readings, parts smaller than `k` must be counted too, so the bound `N · C(|Γ|,k)` was not obtained.
- No literature search; the case `k = 2`, blind, is close to synchronizing words.

## Next problem

What is the true growth in `N`? For two acts and `k = 1`, is the base below 2? Stated as `Acts.NextProblem`, not proved:

    ∃ C θ : ℝ, 0 < C ∧ 1 ≤ θ ∧ θ < 2 ∧ ∀ (X O : Type) (read : Bool → X → O) (eff : Bool → X → X)
      (I : Set (Set X)) (N : ℕ) (Γ : Finset X), Down I → Lasts (exact read eff) I → ∅ ∈ I → Local 1 I →
      (∀ x ∈ Γ, ∀ h, WinIn (exact read eff) Set.univ I N (state (exact read eff) h {x})) →
      ∃ w : List Bool, (w.length : ℝ) ≤ C * θ ^ N * Real.log (Γ.card + 1) + C * N ∧
        Settles (exact read eff) I w (Γ : Set X)
