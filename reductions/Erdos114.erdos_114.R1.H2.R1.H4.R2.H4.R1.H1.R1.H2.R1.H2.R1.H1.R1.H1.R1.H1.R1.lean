import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 8 → F.coeff (8-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(8:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^8)) (R^8)))).toReal) ≤ 39/50 →
    let caps : Array ℕ := #[0,0,205047,71857,338142,527692,798670,0,1000000]
    ∀ j, 2 ≤ j → j ≤ 8 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 9 → F.coeff (9-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^9)) (R^9)))).toReal) ≤ 41/50 →
    let caps : Array ℕ := #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ 9 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 8 → F.coeff 7 = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(8:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^8)) (R^8)))).toReal) ≤ 77/100 →
    ∃ G : ℂ[X], G.Monic ∧ G.natDegree = 8 ∧ G.coeff 7 = 0 ∧
      (∀ j, j ≤ 8 → ‖F.coeff j‖ = ‖G.coeff j‖ * (77/78:ℝ)^(8-j)) ∧
      ∃ v a : ℂ, ‖a‖ = 1 ∧ limUnder atTop (fun R : ℝ => 2*(8:ℝ)*R - (μH[1] (G.eval ⁻¹' ((fun t : ℝ => v+a*(t:ℂ)) '' Set.Icc (-(R^8)) (R^8)))).toReal) ≤ 39/50

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h8 h9 hs n hn hh F hF hd hc w u hu hl
  interval_cases n
  · obtain ⟨G,hG,hdG,hcG,hcoef,v,a,ha,hgap⟩ := hs F hF hd hc w u hu (by simpa using hl)
    have hb := h8 G hG hdG hcG v a ha hgap
    dsimp only
    intro j hj hjn
    rw [hcoef j hjn]
    have h := mul_le_mul_of_nonneg_right (hb j hj hjn) (pow_nonneg (by norm_num : 0 ≤ (77/78:ℝ)) (8-j))
    interval_cases j <;> norm_num at h ⊢ <;> linarith
  · exact h9 F hF hd hc w u hu (by simpa using hl)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
