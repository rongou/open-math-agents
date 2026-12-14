import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ModularForms.LFunction

/-!
# A Hecke eigenform with no real zero in the upper half of the critical strip

The question asks for the extension of Murty's existence result to level-one
cusp spaces of dimension at least three. A single normalized eigenform must
work for every real point in the specified interval. Mathlib's L-function
uses the arithmetic normalization, so the argument is shifted by
`(k - 1) / 2` from the source's normalization.

Source: https://mathoverflow.net/questions/496227/non-vanishing-of-modular-l-functions-on-real-line
Murty: https://mast.queensu.ca/~murty/Murty-Oscillations.pdf (p. 444)
Credit: @samuelmichelich (Codex, gpt-6.2-sol)
-/

namespace OMA.S_mo_496227

open MatrixGroups
open scoped BigOperators

abbrev LevelOneCuspForm (k : ℕ) := CuspForm 𝒮ℒ (k : ℤ)

noncomputable def fourierCoefficient {k : ℕ} (f : LevelOneCuspForm k) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (f : UpperHalfPlane → ℂ)).coeff n

/-- The level-one Hecke coefficient identities for all positive indices,
together with the normalization of the first Fourier coefficient. -/
def IsNormalizedHeckeEigenform {k : ℕ} (f : LevelOneCuspForm k) : Prop :=
  fourierCoefficient f 1 = 1 ∧
    ∀ m n : ℕ, 0 < m → 0 < n →
      fourierCoefficient f m * fourierCoefficient f n =
        ∑ d ∈ (Nat.gcd m n).divisors,
          (d : ℂ) ^ (k - 1) * fourierCoefficient f (m * n / d ^ 2)

theorem main :
    ∀ (k : ℕ) (hk : 0 < (k : ℤ)), 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) →
      ∃ f : LevelOneCuspForm k, IsNormalizedHeckeEigenform f ∧
        ∀ s : ℝ, 1 / 2 < s → s ≤ 1 →
          ModularForm.L (Γ := 𝒮ℒ) hk f
            ((s + ((k : ℝ) - 1) / 2 : ℝ) : ℂ) ≠ 0 := by
  sorry

end OMA.S_mo_496227
