import Mathlib
/-! # Escape points of Lévy processes
https://mathoverflow.net/questions/263496

The joint characteristic function of successive increments encodes both their
independence and their stationary Lévy–Khintchine laws (zero Gaussian part).
Only finite positive exits are counted, using the pathwise left limit.
-/
namespace OMA.S_mo_263496
open MeasureTheory Filter Topology Set
noncomputable def exponent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (b : E) (μ : Measure E) (u : E) : ℂ :=
  Complex.I * (inner ℝ u b : ℝ) + ∫ y, (Complex.exp (Complex.I * (inner ℝ u y : ℝ)) - 1 - (if ‖y‖ ≤ 1 then Complex.I * (inner ℝ u y : ℝ) else 0)) ∂μ

noncomputable def exit {Ω E : Type*} (D : Set E) (X : ℝ → Ω → E) (ω : Ω) : ℝ := sInf {t | 0 < t ∧ X t ω ∉ D}

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (D : Set E) (_ : IsOpen D) (_ : IsConnected D) (x : E) (_ : x ∈ D) (X : ℝ → Ω → E) (_ : ∀ t ≥ 0, Measurable (X t)) (_ : ∀ᵐ ω ∂P, X 0 ω = x) (_ : ∀ᵐ ω ∂P, (∀ t ≥ 0, ContinuousWithinAt (fun s => X s ω) (Ici t) t) ∧ ∀ t > 0, ∃ y, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 y)) (b : E) (μ : Measure E) (_ : μ {0} = 0) (_ : (∫⁻ y, ENNReal.ofReal (min 1 (‖y‖ ^ 2)) ∂μ) < ⊤) (_ : ∀ (n : ℕ) (t : Fin (n+1) → ℝ), Monotone t → 0 ≤ t 0 → ∀ u : Fin n → E,
 (∫ ω, Complex.exp (∑ i, Complex.I * (inner ℝ (u i) (X (t i.succ) ω - X (t i.castSucc) ω) : ℝ)) ∂P) = Complex.exp (∑ i, ((t i.succ - t i.castSucc : ℝ) : ℂ) * exponent b μ (u i))),
 P {ω | (∃ s > 0, X s ω ∉ D) ∧ 0 < exit D X ω ∧ ∃ y ∈ frontier D, Tendsto (fun s => X s ω) (𝓝[<] (exit D X ω)) (𝓝 y)} = 0 := by sorry
end OMA.S_mo_263496
