import Mathlib.Data.Set.Basic

/-!
# Ladner's Theorem for PH vs PSPACE via Schöning's Uniform Diagonalization

Source: https://mathoverflow.net/questions/199085

Yes: if `PH ≠ PSPACE`, there exists a language `L ∈ PSPACE \ PH` that is not `PSPACE`-complete.
This follows from Schöning's Uniform Diagonalization Theorem: given two countable classes of
languages `C₁` (e.g. `PH`) and `C₂` (e.g. `PSPACE`-hard) and two base languages `A₁` (e.g. `TQBF`)
and `A₂` (e.g. `∅`) such that `A₁` is not a finite variant of any language in `C₁` and `A₂` is not
a finite variant of any language in `C₂`, together with any desired growth bound `step : ℕ → ℕ`
for the diagonalization thresholds, there exists a strictly increasing threshold sequence
`n : ℕ → ℕ` (`n 0 = 0`, `step (n k) ≤ n (k + 1)`) and a length-gated language `L` agreeing with
`A₁` on even length intervals `[n (2k), n (2k + 1))` and with `A₂` on odd length intervals
`[n (2k + 1), n (2k + 2))` such that `L ≠ C₁ k` and `L ≠ C₂ k` for all `k`.

Credit: @yhay81
-/

namespace OMA.S_mo_199085

/-- Two binary languages agree on all sufficiently long words (finite symmetric difference). -/
def FiniteVariant (L₁ L₂ : Set (List Bool)) : Prop :=
  ∃ N : ℕ, ∀ w : List Bool, N ≤ w.length → (w ∈ L₁ ↔ w ∈ L₂)

theorem main :
    ∀ (C₁ C₂ : ℕ → Set (List Bool)) (A₁ A₂ : Set (List Bool)) (step : ℕ → ℕ),
      (∀ k : ℕ, ¬ FiniteVariant A₁ (C₁ k)) →
      (∀ k : ℕ, ¬ FiniteVariant A₂ (C₂ k)) →
      ∃ (n : ℕ → ℕ) (L : Set (List Bool)),
        n 0 = 0 ∧
        StrictMono n ∧
        (∀ k : ℕ, step (n k) ≤ n (k + 1)) ∧
        (∀ (k : ℕ) (w : List Bool),
          n (2 * k) ≤ w.length → w.length < n (2 * k + 1) → (w ∈ L ↔ w ∈ A₁)) ∧
        (∀ (k : ℕ) (w : List Bool),
          n (2 * k + 1) ≤ w.length → w.length < n (2 * k + 2) → (w ∈ L ↔ w ∈ A₂)) ∧
        (∀ k : ℕ, L ≠ C₁ k) ∧
        (∀ k : ℕ, L ≠ C₂ k) := by
  sorry

end OMA.S_mo_199085
