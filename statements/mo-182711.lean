import Mathlib

namespace OMA.S_mo_182711

/-- Deducing the continuous Hardy operator norm bound on `[a, b] ⊂ (0, ∞)` from the discrete
Hardy operator norm bound on `ℓ²(ℕ*)` with kernel `1 / (π (k + l))`. -/
theorem main :
    ∀ (C : ℝ) (hC : 0 ≤ C)
      (hdisc : ∀ (N : ℕ) (u v : ℕ → ℝ),
        ∑ k ∈ Finset.Icc 1 N, ∑ l ∈ Finset.Icc 1 N, (u k * v l) / (Real.pi * (k + l : ℝ))
          ≤ C * Real.sqrt (∑ k ∈ Finset.Icc 1 N, (u k) ^ 2) *
                Real.sqrt (∑ l ∈ Finset.Icc 1 N, (v l) ^ 2))
      (a b : ℝ) (ha : 0 < a) (hab : a < b)
      (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)),
      ∫ x in a..b, ∫ y in a..b, (f x * g y) / (Real.pi * (x + y))
        ≤ C * Real.sqrt (∫ x in a..b, (f x) ^ 2) * Real.sqrt (∫ y in a..b, (g y) ^ 2) := by
  sorry

end OMA.S_mo_182711
