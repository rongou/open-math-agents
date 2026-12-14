import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Do we have an equivariant Newlander-Nirenberg theorem for finite group action?

Source: https://mathoverflow.net/questions/439189 (question body, first two paragraphs).
Credit: @yhay81

For a real vector space `V` (modeling a tangent space `T_x X`) equipped with an almost complex
structure `J : V →ₗ[ℝ] V` satisfying `J ∘ₗ J = -LinearMap.id`, the question extends `J` to a
`ℂ`-linear endomorphism `J_ℂ = J.baseChange ℂ` on the complexification `ℂ ⊗[ℝ] V` and considers
its eigenspaces and a commuting action `g`. We state that `J_ℂ ∘ₗ J_ℂ = -LinearMap.id`, that the
operators `P_+ = (1/2) • (id - I • J_ℂ)` and `P_- = (1/2) • (id + I • J_ℂ)` form complementary
idempotent projections onto the `+I` and `-I` eigenspaces (`J_ℂ ∘ₗ P_+ = I • P_+` and
`J_ℂ ∘ₗ P_- = (-I) • P_-`), and that any `ℝ`-linear map `g : V →ₗ[ℝ] V` commuting with `J`
induces a complexification `g.baseChange ℂ` commuting with both `P_+` and `P_-` (and hence
preserving both eigenspaces).

Not stated here: the main question asking for a `G`-equivariant Newlander-Nirenberg theorem for
an integrable almost complex structure on a smooth `2n`-manifold.
-/

open scoped TensorProduct

namespace OMA.S_mo_439189

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V),
      J.comp J = -LinearMap.id →
      let Jc : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) := J.baseChange ℂ
      let Pplus : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
        ((2 : ℂ)⁻¹) • (LinearMap.id - Complex.I • Jc)
      let Pminus : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) :=
        ((2 : ℂ)⁻¹) • (LinearMap.id + Complex.I • Jc)
      Jc.comp Jc = -LinearMap.id ∧
      Pplus.comp Pplus = Pplus ∧
      Pminus.comp Pminus = Pminus ∧
      Pplus + Pminus = LinearMap.id ∧
      Pplus.comp Pminus = 0 ∧
      Jc.comp Pplus = Complex.I • Pplus ∧
      Jc.comp Pminus = (-Complex.I) • Pminus ∧
      (∀ g : V →ₗ[ℝ] V, g.comp J = J.comp g →
        (g.baseChange ℂ).comp Pplus = Pplus.comp (g.baseChange ℂ) ∧
        (g.baseChange ℂ).comp Pminus = Pminus.comp (g.baseChange ℂ)) := by
  sorry

end OMA.S_mo_439189
