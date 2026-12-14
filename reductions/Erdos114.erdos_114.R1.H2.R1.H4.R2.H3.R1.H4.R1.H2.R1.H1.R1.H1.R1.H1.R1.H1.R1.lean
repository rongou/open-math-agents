import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff (7-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(7:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^7)) (R^7)))).toReal) ≤ 367/500 →
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (7:ℝ≥0∞) -
        (({z : ℂ | F.eval z ∈ Set.range (fun t : ℝ => w+u*(t:ℂ)) ∧
          (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞))) ≤ ENNReal.ofReal (367/500:ℝ)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff (7-1) = 0 →
    ∀ w u : ℂ, ‖u‖=1 →
    ∀ k : ℕ, 4 ≤ k → k ≤ 4 →
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      ((7-k:ℕ):ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((u.arg-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞))) ≤ (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (7:ℝ≥0∞) -
        (({z : ℂ | F.eval z ∈ Set.range (fun t : ℝ => w+u*(t:ℂ)) ∧
          (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞)))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hcrofton hrolle F hF hd hc w u hu hl k hk hkn
  exact (hrolle F hF hd hc w u hu k hk hkn).trans (hcrofton F hF hd hc w u hu hl)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
