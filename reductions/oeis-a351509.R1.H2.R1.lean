import OMAReductions.R_oeis_a351509_R1

import Mathlib

-- Reduction oeis-a351509.R1.H2.R1 of step oeis-a351509.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_oeis_a351509_R1_H2_R1

open Filter MeasureTheory FourierTransform Real
open scoped FourierTransform Topology

/-- The coefficients of the inverse square root singularity have an integrable circle trace. -/
def H1 : Prop := ∃ f : UnitAddCircle → ℂ, Integrable f ∧ ∀ n : ℕ, 0 < n →
  fourierCoeff f (n : ℤ) = (Nat.choose (2*n) n : ℂ) / 4^n

/-- After subtracting the leading singularity the coefficient error is square summable. -/
def H2 : Prop := ∀ b : ℕ → ℂ, (∀ t : ℂ, 0 < ‖t‖ → ‖t‖ < 1/8 →
    let q : ℕ → ℂ := Nat.rec 0 (fun _ v => (1+t*(v-1))^((1:ℂ)/2))
    ∃ S : ℂ, HasSum (fun n : ℕ => b n*t^n) S ∧
      Tendsto (fun k : ℕ => ((q k)⁻¹-1)/(t/2)^k) atTop (𝓝 S)) →
  ∃ a : lp (fun _ : ℤ => ℂ) 2, ∀ n : ℕ, 0 < n →
    a (n : ℤ) = (n : ℂ)*b n-1-(Nat.choose (2*n) n : ℂ)/4^n

section Proof
lemma extendCircle (f : UnitAddCircle → ℂ) (hf : Integrable f) :
    ∃ g : ℝ → ℂ, Integrable g ∧ ∀ n : ℕ, 𝓕 g (n : ℝ) = fourierCoeff f (n : ℤ) := by
  classical
  let s := Set.Ioc (0 : ℝ) 1
  let F := fun x : ℝ => f (x : UnitAddCircle)
  have hs : MeasurableSet s := measurableSet_Ioc
  have hF : IntegrableOn F s := by
    simpa [F,s,IntegrableOn,Function.comp_def] using (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hf
  refine ⟨s.indicator F, hF.integrable_indicator hs, ?_⟩
  intro n
  rw [Real.fourier_real_eq_integral_exp_smul, fourierCoeff_eq_intervalIntegral f _ 0]
  simp only [div_one, one_smul, zero_add, intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, fourier_coe_apply]
    congr 2
    push_cast
    ring
  · simp [Set.indicator_of_notMem hx]

theorem main : H1 → H2 → OMA.R_oeis_a351509_R1.H2 := by
  intro leading residual b hb
  obtain ⟨f, hf, hcoeff⟩ := leading
  obtain ⟨a, ha⟩ := residual b hb
  let F := (fourierBasis (T := 1)).repr.symm a
  have hF := (Lp.memLp F).of_haarAddCircle.integrable (by norm_num)
  obtain ⟨g, hg, hfreq⟩ := extendCircle (fun x => f x + F x) (hf.add hF)
  refine ⟨g, hg, ?_⟩
  intro n hn
  rw [hfreq]
  have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := 1))
  rw [hv] at hf hF
  change fourierCoeff (f + (F : UnitAddCircle → ℂ)) (n : ℤ) = _
  rw [fourierCoeff.add hf hF, Pi.add_apply, hcoeff n hn, ← fourierBasis_repr]
  simp [F, ha n hn]

end Proof

end OMA.R_oeis_a351509_R1_H2_R1
