import Mathlib

/-!
# Lower bounds for signed Gaussian translates

Source: gondolier, https://mathoverflow.net/questions/13921 (CC BY-SA 2.5).
The trigonometric moment matrix method is due to Yun Ma, Yihong Wu and
Pengkun Yang, Proposition 2, https://arxiv.org/abs/2404.08913.
Formalization: @thomasharvey94.

The target is the density of the sum of two independent standard Gaussian
variables. Every real linear combination of m translated standard Gaussian
densities has the stated positive lower bound for its L¹ approximation error.
-/

namespace OMA.S_mo_13921
open MeasureTheory ProbabilityTheory
noncomputable def densityError {m:ℕ} (a x : Fin m → ℝ) (y:ℝ) : ℝ :=
  gaussianPDFReal 0 2 y-∑ i, a i*gaussianPDFReal (x i) 1 y
noncomputable def errorL1 {m:ℕ} (a x : Fin m → ℝ) : ℝ := ∫ y, |densityError a x y|

theorem main : (∀ {m:ℕ} (a x:Fin m→ℝ) {T:ℝ}, 0<T →
    2*T*gaussianPDFReal 0 1 T/((m:ℝ)+1)*Real.exp (-((m:ℝ)*(Real.pi/T))^2/2) ≤ errorL1 a x) ∧
  (∀ {m:ℕ}, 0 < m → ∀ a x:Fin m→ℝ,
    Real.sqrt (2*(m:ℝ))/((m:ℝ)+1)*Real.exp (-Real.pi*m) ≤ errorL1 a x) ∧
  ∀ a x:Fin 0→ℝ, errorL1 a x=1 := by
  sorry

end OMA.S_mo_13921
