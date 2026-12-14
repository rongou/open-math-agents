import Mathlib

namespace OMA.S_mo_336342

/-- Closed cube of side length `r` centered at `x` in `ℝ^n`. -/
def cube (n : ℕ) (r : ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∀ i, |y i - x i| ≤ r / 2}

/-- Centers of the `m^n` subcubes of side length `1 / (2 * m)` covering `Q_{1/2} = [-1/4, 1/4]^n`. -/
noncomputable def gridCenter (n m : ℕ) (k : Fin n → Fin m) : Fin n → ℝ :=
  fun i => -1 / 4 + ((k i : ℝ) + 1 / 2) / (2 * (m : ℝ))

/-- Covering and chaining step for the weak Harnack inequality (Caffarelli–Cabré, Theorem 4.8):
if a nonnegative function `u` satisfies the rescaled local estimate on every grid cube of
side length `r = 1 / (2 * m)` covering `Q_{1/2}`, then the global estimate over `Q_{1/2}`
holds with a constant `C'` depending only on `C`, `n`, and `m`. -/
theorem main :
    ∀ (n m : ℕ), 0 < m → ∀ C : ℝ, 1 ≤ C →
      ∃ C' : ℝ, 0 < C' ∧
        ∀ (u : (Fin n → ℝ) → ℝ) (A : (Fin n → Fin m) → ℝ) (F : ℝ),
          (∀ x, 0 ≤ u x) →
          0 ≤ F →
          (∀ k, sInf (u '' cube n (1 / (2 * (m : ℝ))) (gridCenter n m k)) ≤ A k) →
          (∀ k, A k ≤ C * (sInf (u '' cube n (3 / (2 * (m : ℝ))) (gridCenter n m k)) + F)) →
          ∀ k, A k ≤ C' * (sInf (u '' cube n (1 / 2) 0) + F) := by
  sorry

end OMA.S_mo_336342
