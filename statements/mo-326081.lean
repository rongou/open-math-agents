import Mathlib

/-!
# Dual Lorentz spaces

Source: https://mathoverflow.net/questions/326081
Credit: @meat-daemon-404

Denote the Lorentz spaces on an arbitrary measure space `(E, μ)` by `L^{p, q}(E, μ)`,
and let `p' = p / (p - 1)`, `q' = q / (q - 1)` be the conjugate indices.

Question: If `1 < p, q < ∞`, is it true that `(L^{p, q})' ≃ L^{p', q'}` with equivalence
of norms on every (not necessarily σ-finite or non-atomic) measure space `(E, μ)`?
-/

namespace OMA.S_mo_326081

open MeasureTheory

/-- The Lorentz `(p, q)` quasi-norm (in `ℝ≥0∞`) of a function `f : E → ℝ` on a measure
space `(E, μ)`, for `1 < p, q < ∞`:
`‖f‖_{p,q} = p^(1/q) * (∫⁻ t in (0, ∞), t^(q-1) * μ({x | t < |f x|})^(q/p) dt)^(1/q)`. -/
noncomputable def lorentzNorm {E : Type} [MeasurableSpace E] (μ : Measure E)
    (p q : ℝ) (f : E → ℝ) : ENNReal :=
  (ENNReal.ofReal p) ^ (1 / q) *
    (∫⁻ t : ℝ in Set.Ioi (0 : ℝ),
      (ENNReal.ofReal (t ^ (q - 1))) *
        (μ {x : E | t < |f x|}) ^ (q / p)) ^ (1 / q)

/-- The conjugate exponent `p' = p / (p - 1)` for `p > 1`. -/
noncomputable def conjExp (p : ℝ) : ℝ := p / (p - 1)

/-- A functional `T` on measurable functions in `L^{p,q}(E, μ)` is a bounded linear
functional on `L^{p,q}(E, μ)` if it is linear on `L^{p,q}`, respects a.e. equality,
and is bounded with respect to `lorentzNorm μ p q`. -/
def IsLorentzDualFunctional {E : Type} [MeasurableSpace E] (μ : Measure E)
    (p q : ℝ) (T : (E → ℝ) → ℝ) : Prop :=
  (∀ f g, Measurable f → Measurable g →
    lorentzNorm μ p q f ≠ ⊤ → lorentzNorm μ p q g ≠ ⊤ →
    T (fun x => f x + g x) = T f + T g) ∧
  (∀ (c : ℝ) f, Measurable f → lorentzNorm μ p q f ≠ ⊤ →
    T (fun x => c * f x) = c * T f) ∧
  (∀ f g, Measurable f → Measurable g →
    lorentzNorm μ p q f ≠ ⊤ → lorentzNorm μ p q g ≠ ⊤ →
    f =ᵐ[μ] g → T f = T g) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ f, Measurable f → lorentzNorm μ p q f ≠ ⊤ →
    |T f| ≤ M * (lorentzNorm μ p q f).toReal)

/-- The operator norm of a bounded linear functional `T` on `L^{p,q}(E, μ)`. -/
noncomputable def dualNorm {E : Type} [MeasurableSpace E] (μ : Measure E)
    (p q : ℝ) (T : (E → ℝ) → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : E → ℝ, Measurable f ∧ lorentzNorm μ p q f ≤ 1 ∧ r = |T f|}

theorem main :
    ∀ (p q : ℝ), 1 < p → 1 < q →
    ∀ (E : Type) [MeasurableSpace E] (μ : Measure E),
      ∃ (c C : ℝ), 0 < c ∧ c ≤ C ∧
        (∀ g : E → ℝ, Measurable g → lorentzNorm μ (conjExp p) (conjExp q) g ≠ ⊤ →
          IsLorentzDualFunctional μ p q (fun f => ∫ x, g x * f x ∂μ) ∧
          c * (lorentzNorm μ (conjExp p) (conjExp q) g).toReal ≤
            dualNorm μ p q (fun f => ∫ x, g x * f x ∂μ) ∧
          dualNorm μ p q (fun f => ∫ x, g x * f x ∂μ) ≤
            C * (lorentzNorm μ (conjExp p) (conjExp q) g).toReal) ∧
        (∀ T : (E → ℝ) → ℝ, IsLorentzDualFunctional μ p q T →
          ∃ g : E → ℝ, Measurable g ∧ lorentzNorm μ (conjExp p) (conjExp q) g ≠ ⊤ ∧
            (∀ f : E → ℝ, Measurable f → lorentzNorm μ p q f ≠ ⊤ →
              T f = ∫ x, g x * f x ∂μ) ∧
            (∀ g' : E → ℝ, Measurable g' → lorentzNorm μ (conjExp p) (conjExp q) g' ≠ ⊤ →
              (∀ f : E → ℝ, Measurable f → lorentzNorm μ p q f ≠ ⊤ →
                T f = ∫ x, g' x * f x ∂μ) →
              g' =ᵐ[μ] g)) := by
  sorry

end OMA.S_mo_326081
