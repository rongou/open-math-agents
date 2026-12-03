import Mathlib

/-! Source: https://mathoverflow.net/questions/362189 -/

namespace OMA.S_mo_362189

open UnitAddTorus Filter Topology

/-- A torus point given by rational coordinates in turns. -/
def samplePoint {d : ℕ} (x : Fin d → ℚ) : UnitAddTorus (Fin d) :=
  fun i => ((x i : ℝ) : AddCircle (1 : ℝ))

/-- Interpret a pair of rational numbers as a complex coefficient. -/
noncomputable def coefficient (q : ℚ × ℚ) : ℂ :=
  Complex.equivRealProdCLM.symm ((q.1 : ℝ), (q.2 : ℝ))

/-- A finite sum of Fourier characters with rational complex coefficients. -/
noncomputable def trig {d : ℕ} (a : (Fin d → ℤ) →₀ ℚ × ℚ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  a.sum fun j c => coefficient c • mFourier j

/-- Each polynomial is a finite linear combination of samples at rational
points, with fixed trigonometric weights whose coefficients are rational
complex numbers. The allowed bandwidth grows monotonically, and convergence
is uniform for each continuous input. -/
theorem main : ∀ d : ℕ,
    ∃ (S : ℕ → Finset (Fin d → ℚ))
      (w : ∀ n, S n → (Fin d → ℤ) →₀ ℚ × ℚ) (b : ℕ → ℕ),
      Monotone b ∧
      (∀ n (y : S n) j, j ∈ (w n y).support → ∀ i, (j i).natAbs ≤ b n) ∧
      ∀ f : C(UnitAddTorus (Fin d), ℂ),
        Tendsto (fun n => ∑ y : S n, f (samplePoint y) • trig (w n y)) atTop (𝓝 f) := by sorry

end OMA.S_mo_362189
