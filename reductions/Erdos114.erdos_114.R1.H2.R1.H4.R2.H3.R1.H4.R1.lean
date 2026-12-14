import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R -
    (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) =
      (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ,
        ((7 : ℝ) - (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R -
    (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ 367/500 →
    ‖F.coeff 2‖ ≤ 425/1000 ∧ ‖F.coeff 3‖ ≤ 271/1000 ∧
      ‖F.coeff 4‖ ≤ 660/1000 ∧ ‖F.coeff 5‖ ≤ 853/1000

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 →
    F.eval '' {z : ℂ | F.derivative.IsRoot z} ⊆ Set.range Complex.ofReal →
    ‖F.coeff 5‖ ≤ 1/2 → (367/500 : ℝ) < (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R -
    (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal))

def H4 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 →
    ‖F.coeff 2‖ ≤ 425/1000 → ‖F.coeff 3‖ ≤ 271/1000 →
    ‖F.coeff 4‖ ≤ 660/1000 → ‖F.coeff 5‖ ∈ Ioc (1/2 : ℝ) (853/1000) →
    (367/500 : ℝ) < (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R -
    (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1.H4 := by
  intro h1 h2 h3 h4 F hF hd hc hcv ⟨x,hx,hxe⟩ ⟨y,hy,hye⟩
  have hcol : F.eval '' {z : ℂ | F.derivative.IsRoot z} ⊆ Set.range Complex.ofReal := by
    rintro v ⟨z,hz,rfl⟩
    refine ⟨(F.eval z).re, ?_⟩
    apply Complex.ext <;> simp [ (hcv z hz).1 ]
  have hzero : F.derivative ≠ 0 := by
    intro hz
    have := natDegree_eq_zero_of_derivative_eq_zero hz
    omega
  have hfin : (F.eval '' {z : ℂ | F.derivative.IsRoot z}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hzero).image _
  have hdiam : Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (by norm_num)
      rintro v ⟨a,ha,rfl⟩ w ⟨b,hb,rfl⟩
      obtain ⟨ar,har⟩ := hcv a ha
      obtain ⟨br,hbr⟩ := hcv b hb
      have ea : F.eval a = ((F.eval a).re : ℂ) := by apply Complex.ext <;> simp [ar]
      have eb : F.eval b = ((F.eval b).re : ℂ) := by apply Complex.ext <;> simp [br]
      change dist (F.eval a) (F.eval b) ≤ 2
      rw [ea, eb, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_le] at har hbr ⊢
      constructor <;> linarith
    · have hh := Metric.dist_le_diam_of_mem hfin.isBounded
          (show F.eval x ∈ F.eval '' {z : ℂ | F.derivative.IsRoot z} from ⟨x,hx,rfl⟩)
          (show F.eval y ∈ F.eval '' {z : ℂ | F.derivative.IsRoot z} from ⟨y,hy,rfl⟩)
      rw [hxe,hye] at hh
      norm_num [dist_eq_norm] at hh
      exact hh
  rw [← h1 F hF hd hc]
  by_contra! hsmall
  obtain ⟨h₂, h₃, h₄, h₅⟩ := h2 F hF hd hc hsmall
  by_cases hs : ‖F.coeff 5‖ ≤ 1/2
  · exact (not_lt_of_ge hsmall) (h3 F hF hd hc hdiam hcol hs)
  · exact (not_lt_of_ge hsmall) (h4 F hF hd hc hdiam h₂ h₃ h₄ ⟨lt_of_not_ge hs, h₅⟩)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1
