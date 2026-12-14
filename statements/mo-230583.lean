import Mathlib

namespace OMA.S_mo_230583

/-- Partial sum of the first `k` intersection orientations `s : Fin r → ℤ`. -/
def partialSum (r : ℕ) (s : Fin r → ℤ) (k : Fin (r + 1)) : ℤ :=
  (Finset.univ.filter (fun i : Fin r => i.1 < k.1)).sum s

/-- Amplitude (max minus min) of the partial sums of `s`. -/
def amplitude (r : ℕ) (s : Fin r → ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (partialSum r s) -
  Finset.univ.inf' Finset.univ_nonempty (partialSum r s)

/-- For any homologically trivial intersection pattern `s : Fin r → ℤ` with
`s i ∈ {1, -1}` and `∑ i, s i = 0`:
1. The amplitude is bounded above by half the geometric intersection number:
   `2 * amplitude r s ≤ r`.
2. For every `m ≥ 1` (so `r = 2 * m`), both the minimum possible positive
   amplitude `1` and the maximum possible amplitude `m` are attained. -/
theorem main :
    (∀ (r : ℕ) (s : Fin r → ℤ),
      (∀ i, s i = 1 ∨ s i = -1) →
      (∑ i : Fin r, s i) = 0 →
      2 * amplitude r s ≤ (r : ℤ)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (∃ s : Fin (2 * m) → ℤ,
        (∀ i, s i = 1 ∨ s i = -1) ∧
        (∑ i : Fin (2 * m), s i) = 0 ∧
        amplitude (2 * m) s = 1) ∧
      (∃ s : Fin (2 * m) → ℤ,
        (∀ i, s i = 1 ∨ s i = -1) ∧
        (∑ i : Fin (2 * m), s i) = 0 ∧
        amplitude (2 * m) s = (m : ℤ))) := by
  sorry

end OMA.S_mo_230583
