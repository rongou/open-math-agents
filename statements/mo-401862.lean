import Mathlib

/-!
# What is the distribution of determinant of multi multiplication of some Gaussian matrices?

Source: https://mathoverflow.net/questions/401862
Credit: @marcusbuffett

The determinant law is the pushforward of the joint law of the squared
moduli of the two Gaussian determinants under multiplication. The formula
holds for any matrix correlations and any dependence between the factors.
If the two Gaussian matrices are independent, the joint law in this
formula is the product of the two marginal laws. The phases do not
contribute to the determinant, regardless of their joint distribution.
-/

namespace OMA.S_mo_401862

open Matrix MeasureTheory ProbabilityTheory

noncomputable def phaseMatrix {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => Complex.exp (Complex.I * (θ i : ℂ))

noncomputable def determinantMagnitude {n : ℕ} (A : Fin n → Fin n → ℂ) : ℝ :=
  Complex.normSq (Matrix.of A).det

noncomputable def gramDeterminant {n : ℕ} (A C : Fin n → Fin n → ℂ)
    (θ : Fin n → ℝ) : ℝ :=
  let X := Matrix.of A * phaseMatrix θ * Matrix.of C
  (X * Xᴴ).det.re

theorem main :
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A C : Ω → Fin n → Fin n → ℂ) (θ : Ω → Fin n → ℝ),
    Measurable A → Measurable C →
    let a := determinantMagnitude ∘ A
    let c := determinantMagnitude ∘ C
    let mul : ℝ × ℝ → ℝ := fun z => z.1 * z.2
    Measure.map (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) μ =
        Measure.map mul (Measure.map (fun ω => (a ω, c ω)) μ) ∧
      (IndepFun A C μ →
        Measure.map (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) μ =
          Measure.map mul ((Measure.map a μ).prod (Measure.map c μ))) := by
  sorry

end OMA.S_mo_401862
