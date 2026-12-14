import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# An analogue of Deligne--Lusztig theory for real groups?

Source: https://mathoverflow.net/questions/228920 (question body, unanswered).
Credit: @yhay81

The question considers a real-group analogue of Deligne--Lusztig theory for `G = GL_n(ℂ)` with
entrywise complex conjugation `F : G → G` (so `G^F = GL_n(ℝ)`), and remarks that the Lang map
`L : G → G`, `g ↦ g⁻¹ F(g)`, is no longer surjective.

We state this non-surjectivity claim for every `n ≥ 1`: with `G = Matrix.GeneralLinearGroup (Fin n) ℂ`
and `F = Matrix.GeneralLinearGroup.map (starRingEnd ℂ)`, the Lang map `g ↦ g⁻¹ * F g` is not
surjective.

Not stated here: the action of `G(ℝ) × T(ℝ)` on `L⁻¹(U)` and the open question of what
representations arise from the cohomology of `L⁻¹(U)` or `L⁻¹(wU)` for real reductive groups.
-/

namespace OMA.S_mo_228920

/-- The Lang map `g ↦ g⁻¹ F(g)` on `GL_n(ℂ)` with respect to entrywise complex conjugation `F`. -/
noncomputable def langMap (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  g⁻¹ * Matrix.GeneralLinearGroup.map (starRingEnd ℂ) g

/-- For every `n ≥ 1`, the Lang map `g ↦ g⁻¹ F(g)` on `GL_n(ℂ)` is not surjective. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ¬ Function.Surjective (langMap n) := by sorry

end OMA.S_mo_228920
