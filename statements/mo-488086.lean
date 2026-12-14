import Mathlib
/-! # Regarding Rankin-Cohen bracket of two modular forms
Source: https://mathoverflow.net/questions/488086

We compute the Fourier expansion for arbitrary input Fourier series, hence in
particular for modular forms. The output variable is Q = exp(2πiz/m).
The sum in the question is literally over v = 0,1,2,3 (not over v modulo m).
D is the normalized derivative q d/dq. Weights are positive integers.
-/
namespace OMA.S_mo_488086
noncomputable def Dpow (r : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => (n : ℂ)^r * PowerSeries.coeff n f)
noncomputable def weight (k l r j : ℕ) : ℂ :=
  (-1 : ℂ)^j * ((k+r-1).choose (r-j) : ℂ) * ((l+r-1).choose j : ℂ)
noncomputable def bracket (k l r : ℕ) (f g : PowerSeries ℂ) : PowerSeries ℂ :=
  ∑ j ∈ Finset.range (r+1), weight k l r j • (Dpow j f * Dpow (r-j) g)
noncomputable def translate (m v : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (n : ℂ) / (m : ℂ)) * PowerSeries.coeff n f)
noncomputable def U (m : ℕ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  (m : ℂ)⁻¹ • ∑ v ∈ Finset.range 4, translate m v f
 theorem main : ∀ (k l r m : ℕ), 0 < k → 0 < l → 0 < m →
  ∀ (f g : PowerSeries ℂ) (n : ℕ),
  PowerSeries.coeff n (U m (bracket k l r f g)) =
  ((m : ℂ)⁻¹ * ∑ v ∈ Finset.range 4,
    Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (n : ℂ) / (m : ℂ))) *
  ∑ j ∈ Finset.range (r+1), weight k l r j *
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((p.1 : ℂ)^j * PowerSeries.coeff p.1 f) *
      ((p.2 : ℂ)^(r-j) * PowerSeries.coeff p.2 g) := by sorry
end OMA.S_mo_488086
