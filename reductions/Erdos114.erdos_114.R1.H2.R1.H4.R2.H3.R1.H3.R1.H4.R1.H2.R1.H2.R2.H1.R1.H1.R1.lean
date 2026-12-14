import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = 6 ∧ Q.coeff 5 = 0 ∧
  (limUnder atTop (fun R : ℝ => 2*(6:ℝ)*R-(μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6)))).toReal)) = (limUnder atTop (fun R : ℝ => 2*(6:ℝ)*R-(μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6)))).toReal)) ∧ (∀ j ≤ 6, ‖Q.coeff j‖ = ‖F.coeff j‖) ∧
  ∃ φ ∈ Icc (0:ℝ) (Real.pi/6), Q.coeff 4 = (‖Q.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 3‖ = 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    ∀ φ ∈ Icc (0:ℝ) ((43:ℝ)*(Real.pi/256)),
      F.coeff 4=(‖F.coeff 4‖:ℂ)*Complex.exp ((φ:ℂ)*Complex.I) →
      ∃ mass : ℕ → ℕ, 7615 ≤ ∑ i ∈ Finset.range 256, mass i ∧
      ∀ (i : ℕ), i < 256 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/256)) (((i+1:ℕ):ℝ)*(Real.pi/256)),
        ∃ c : ℕ → ℕ, mass i ≤ ∑ j ∈ Finset.range 64, c j ∧
        ∀ (j : ℕ), j < 64 → ∀ h ∈ Ioo ((j:ℝ)*(1/128)) (((j+1:ℕ):ℝ)*(1/128)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0) θ (-h)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro hrot hgrid F hF hd hc c1 c2
  obtain ⟨Q,hQ,hD,hC,hL,hnorm,φ,hφ,hphase⟩ := hrot F hF hd hc
  obtain ⟨mass,hmass,hrows⟩ := hgrid Q hQ hD hC
    (by rw [hnorm 3 (by decide)]; assumption)
    (by rw [hnorm 4 (by decide)]; assumption)
    φ ⟨hφ.1,by linarith only [hφ.2,Real.pi_pos]⟩ hphase
  exact ⟨Q,hQ,hD,hC,hL.le,mass,hmass,hrows⟩
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1
