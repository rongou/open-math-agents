import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1
open Polynomial MeasureTheory Set Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 4‖ = 3/4 →
    ‖F.coeff 3‖ ≤ 1073/1000 →
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree=6 ∧ Q.coeff 5=0 ∧ (limUnder atTop (fun R : ℝ => 2*(6:ℝ)*R-(μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6)))).toReal)) ≤ (limUnder atTop (fun R : ℝ => 2*(6:ℝ)*R-(μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6)))).toReal)) ∧
    ∃ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i ∧
      ∀ (i : ℕ), i < 512 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
        ∃ c : ℕ → ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (Q.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (Q.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0) θ (-h)

def H2 : Prop :=
  ∀ Q : ℂ[X], Q.Monic → Q.natDegree=6 → Q.coeff 5=0 →
      ∀ mass : ℕ → ℕ, 30457 ≤ ∑ i ∈ Finset.range 512, mass i →
      (∀ (i : ℕ), i < 512 → ∀ θ ∈ Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),
        ∃ c : ℕ → ℕ, mass i ≤ ∑ j ∈ Finset.range 128, c j ∧
        ∀ (j : ℕ), j < 128 → ∀ h ∈ Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),
          (c j:ℝ≥0∞) ≤ (fun θ h : ℝ => if ({z : ℂ | (Q.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0) θ h + (fun θ h : ℝ => if ({z : ℂ | (Q.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0) θ (-h)) → ENNReal.ofReal (Real.pi/512*(30457/256)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      if ({z : ℂ | (Q.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 F hF hd hc c1 c2
  obtain ⟨Q,hQ,hD,hC,hL,mass,hmass,hrows⟩ := h1 F hF hd hc c1 c2
  exact ⟨Q,hQ,hD,hC,hL,h2 Q hQ hD hC mass hmass hrows⟩
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1
