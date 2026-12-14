import Mathlib

/-!
The question recalls Euler's derivation of Σ 1/n² = π²/6 from the product formula for sin z, and
his more general result that Σ 1/n^(2k) is a rational multiple of π^(2k), and asks how far the
method generalizes. This file states that general result: for every k ≥ 1 there is a rational q
with Σ_{n ≥ 1} 1/n^(2k) = q·π^(2k) (the n = 0 term is 0, since 1/0 = 0 here).

Source: https://mathoverflow.net/questions/116244
-/

namespace OMA.S_mo_116244

/-- For every k ≥ 1, Σ 1/n^(2k) is a rational multiple of π^(2k). -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    ∃ q : ℚ, HasSum (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k)) ((q : ℝ) * Real.pi ^ (2 * k)) := by
  sorry

end OMA.S_mo_116244
