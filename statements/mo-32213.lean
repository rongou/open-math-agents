import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Basic operator properties of abstract Toeplitz operators on a closed subspace of `L²(μ)`

Source: https://mathoverflow.net/questions/32213 (question body).
Credit: @yhay81

The question recalls the Toeplitz operator `T_g : H → H` associated to a closed subspace
`H ⊆ L²(μ)` with orthogonal projection `P` and a bounded measurable symbol `g ∈ L∞(μ)`,
defined by `T_g(f) = P(g · f)`.

We formalize `mulL2` (pointwise multiplication on `Lp ℂ 2 μ` by a bounded measurable
function `g : X → ℂ`) and `toeplitz` (`f ↦ P(g · f)` on a closed subspace `H` of `Lp ℂ 2 μ`),
and prove four fundamental properties:
1. Operator norm bound `‖T_g f‖ ≤ M * ‖f‖` when `∀ x, ‖g x‖ ≤ M`;
2. `T_1 = id`;
3. Additivity in the symbol `T_{g₁ + g₂} f = T_{g₁} f + T_{g₂} f`;
4. Adjoint identity `⟪T_g f₁, f₂⟫ = ⟪f₁, T_{conj g} f₂⟫`.

Not stated here: Fredholm index theory, winding numbers on `S¹`, or the question on
generalizing Toeplitz index problems to discrete groups.
-/

namespace OMA.S_mo_32213

open MeasureTheory

/-- Pointwise multiplication on `Lp ℂ 2 μ` by a bounded measurable symbol `g : X → ℂ`. -/
noncomputable def mulL2 {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  MemLp.toLp (fun x => g x * f x)
    (((Lp.memLp f).const_mul (M : ℂ)).mono
      (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)))

/-- The abstract Toeplitz operator `T_g(f) = P(g · f)` on a closed subspace `H` of
`Lp ℂ 2 μ`. -/
noncomputable def toeplitz {X : Type} [MeasurableSpace X] {μ : Measure X}
    (H : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace H]
    (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
    (f : H) : H :=
  ⟨H.starProjection (mulL2 g hg M hM hb f.1), H.starProjection_apply_mem _⟩

/-- For any closed subspace `H` of `Lp ℂ 2 μ`, the abstract Toeplitz operator `T_g` satisfies
the norm bound `‖T_g f‖ ≤ M * ‖f‖`, unitality `T_1 f = f`, additivity in the symbol, and the
adjoint identity `⟪T_g f₁, f₂⟫ = ⟪f₁, T_{conj g} f₂⟫`. -/
theorem main :
    ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      (H : Submodule ℂ (Lp ℂ 2 μ)) [CompleteSpace H],
      (∀ (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M) (f : H),
        ‖toeplitz H g hg M hM hb f‖ ≤ M * ‖f‖) ∧
      (∀ f : H,
        toeplitz H (fun _ => 1) measurable_const 1 zero_le_one (fun _ => by simp) f = f) ∧
      (∀ (g₁ g₂ : X → ℂ) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
        (M₁ M₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
        (hb₁ : ∀ x, ‖g₁ x‖ ≤ M₁) (hb₂ : ∀ x, ‖g₂ x‖ ≤ M₂) (f : H),
        toeplitz H (fun x => g₁ x + g₂ x) (hg₁.add hg₂) (M₁ + M₂) (add_nonneg hM₁ hM₂)
          (fun x => (norm_add_le _ _).trans (add_le_add (hb₁ x) (hb₂ x))) f =
        toeplitz H g₁ hg₁ M₁ hM₁ hb₁ f + toeplitz H g₂ hg₂ M₂ hM₂ hb₂ f) ∧
      (∀ (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x, ‖g x‖ ≤ M)
        (f₁ f₂ : H),
        @inner ℂ H _ (toeplitz H g hg M hM hb f₁) f₂ =
        @inner ℂ H _ f₁
          (toeplitz H (fun x => starRingEnd ℂ (g x)) (Complex.continuous_conj.measurable.comp hg)
            M hM (fun x => by simpa using hb x) f₂)) := by
  sorry

end OMA.S_mo_32213
