import Mathlib

/-!
# Nonclassical Abstract Wiener Space Containing `C^{0, 1/2}(Ω)`

Problem: `mo-214402`
Reference: https://mathoverflow.net/questions/214402

Question: Is it possible to construct an abstract Wiener space `(W, H, i, μ)` over a
bounded measurable set `Ω ⊆ ℝ^d` (of positive Lebesgue measure) such that:
1. `W` is a normed space of measurable real-valued functions on `Ω` in which convergence
   in norm implies convergence in Lebesgue measure on `Ω`, and
2. `C^{0, 1/2}(Ω) ⊆ H` (every `1/2`-Hölder continuous function on `Ω` lies in `H`)?
-/

namespace OMA.S_mo_214402

open MeasureTheory

/-- `(W, H, i, μ)` is an abstract Wiener space if `W` is a separable real Banach space,
`H` is a separable real Hilbert space, `i : H →L[ℝ] W` is an injective continuous linear map
with dense range, and `μ` is a Borel probability measure on `W` whose characteristic
functional satisfies `∫ exp(I * φ(w)) dμ(w) = exp(-‖φ ∘ i‖² / 2)` for every `φ ∈ W*`. -/
def IsAbstractWienerSpace
    (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [TopologicalSpace.SeparableSpace W] [MeasurableSpace W] [BorelSpace W]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (i : H →L[ℝ] W) (μ : Measure W) : Prop :=
  IsProbabilityMeasure μ ∧
  Function.Injective i ∧
  DenseRange i ∧
  ∀ φ : StrongDual ℝ W,
    ∫ w : W, Complex.exp (Complex.I * (φ w : ℂ)) ∂μ =
      Complex.exp (-((‖φ.comp i‖ ^ 2 / 2 : ℝ) : ℂ))

theorem main :
    ∃ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : TopologicalSpace.SeparableSpace W) (_ : MeasurableSpace W) (_ : BorelSpace W)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H)
      (i : H →L[ℝ] W) (μ : Measure W)
      (eval : W →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ)),
      0 < d ∧
      Bornology.IsBounded Ω ∧
      MeasurableSet Ω ∧
      0 < volume Ω ∧
      IsAbstractWienerSpace W H i μ ∧
      (∀ w : W, Measurable (eval w)) ∧
      (∀ w : W, (∀ᵐ x ∂(volume.restrict Ω), eval w x = 0) → w = 0) ∧
      (∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ w : W, ‖w‖ < η →
        volume {x ∈ Ω | ε ≤ |eval w x|} < ENNReal.ofReal δ) ∧
      (∀ f : Ω → ℝ, (∃ C : NNReal, HolderWith C (1 / 2 : NNReal) f) →
        ∃ h : H, ∀ x : Ω, eval (i h) x.1 = f x) := by
  sorry

end OMA.S_mo_214402
