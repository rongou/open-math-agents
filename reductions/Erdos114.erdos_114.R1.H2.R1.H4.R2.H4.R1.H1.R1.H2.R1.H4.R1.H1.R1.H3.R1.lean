import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Normalized comparison from the line deficit and the three short-arc errors. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 9 → F.coeff (9-1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    (∃ x : ℂ, F.derivative.IsRoot x ∧ F.eval x = 1) →
    (∃ y : ℂ, F.derivative.IsRoot y ∧ F.eval y = -1) →
    (41/50:ℝ) ≤ (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((9 : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))

def H2 : Prop :=
  ∀ (τ : ℝ) (F : ℂ[X]) (P : ℝ → ℂ[X]) (σ : ℂ),
    0 < τ → τ ≤ 1/3390 →
    F.Monic → F.natDegree = 9 → F.coeff (9 - 1) = 0 →
    (∀ x : ℂ, F.derivative.IsRoot x → (F.eval x).im = 0 ∧ |(F.eval x).re| ≤ 1) →
    P 0 = F →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (P s).Monic ∧ (P s).natDegree = 9 ∧
      ∀ k : ℕ, HasDerivWithinAt (fun t : ℝ => (P t).coeff k)
        (Complex.I * (τ : ℂ) * ((P s) ^ 2 % derivative (P s)).coeff k) (Set.Icc 0 1) s) →
    σ ^ 9 = 2 * Complex.I * (τ : ℂ) →
    ((1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((9 : ℝ) -
        (({x : ℝ | (F.eval (Complex.exp ((θ : ℂ) * Complex.I) *
          ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) -
      (2 * τ) ^ (-(1 / (9 : ℝ))) * ((Erdos114.lemniscateLength (X ^ 9 - 1)).toReal -
        (Erdos114.lemniscateLength
          (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))).toReal) ≤
      (81/100:ℝ)

def H3 : Prop :=
  ∀ Q : ℂ[X], Q.natDegree = 9 → Erdos114.lemniscateLength Q ≠ ⊤

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro hl he hf τ F P σ hτ hτ0 hFm hFd hFc hFre hp hm hP0 hflow hσ
  have hline := hl F hFm hFd hFc hFre hp hm
  have herr := he τ F P σ hτ hτ0 hFm hFd hFc hFre hP0 hflow hσ
  have hpos : 0 < (2 * τ) ^ (-(1 / (9 : ℝ))) := Real.rpow_pos_of_pos (by positivity) _
  have hgap : 0 < (Erdos114.lemniscateLength (X ^ 9 - 1)).toReal -
      (Erdos114.lemniscateLength (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X))).toReal := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos hpos.le hn
    linarith
  have hσ0 : σ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 9 ≠ 0)] at hσ
    exact (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hτ.ne')) hσ.symm
  have hP := (hflow 1 (by simp)).2.1
  have hd : (1 + C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X)).natDegree = 9 := by
    have hlin : (C σ⁻¹ * X).natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero hσ0)
    have hc : 2 * Complex.I * (τ : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hτ.ne')
    have hprod : (C (2 * Complex.I * (τ : ℂ)) * (P 1).comp (C σ⁻¹ * X)).natDegree = 9 := by
      rw [natDegree_C_mul hc, natDegree_comp, hP, hlin, mul_one]
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one, hprod]; decide), hprod]
  apply (ENNReal.toReal_le_toReal (hf _ hd) (hf _ (by simpa using (natDegree_X_pow_sub_C (R := ℂ) (n := 9) (r := 1))))).mp
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
