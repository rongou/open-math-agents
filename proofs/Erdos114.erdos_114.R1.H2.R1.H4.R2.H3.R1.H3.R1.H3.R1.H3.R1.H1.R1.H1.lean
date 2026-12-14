import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

noncomputable section
namespace EHP
open Polynomial Complex Set Finset
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩

theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem coefficient_phase_full (z : ℂ) :
    ∃ φ ∈ Icc (0:ℝ) (2*Real.pi), z=(‖z‖:ℂ)*exp ((φ:ℂ)*I) := by
  have eqn := (Complex.norm_mul_exp_arg_mul_I z).symm
  by_cases hz : 0 ≤ z.arg
  · exact ⟨z.arg,⟨hz,by linarith only [arg_le_pi z,Real.pi_pos]⟩,eqn⟩
  · refine ⟨z.arg+2*Real.pi,⟨by linarith only [neg_pi_lt_arg z,Real.pi_pos],by linarith⟩,?_⟩
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
    have e : exp (((2*Real.pi:ℝ):ℂ)*I)=1 := by
      simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [e,mul_one]
    exact eqn


end EHP

open Polynomial Complex Set MeasureTheory Filter EHP
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro F hF hd hc
  obtain ⟨γ,hγ,hrepr⟩ := EHP.coefficient_phase_full (F.coeff 4)
  obtain ⟨k,hk,hkl,hku⟩ := EHP.exists_closed_strip_cell 6 (by decide) (2*Real.pi/6) γ hγ.1
    (by norm_num; linarith [hγ.2])
  let t := (k:ℝ)*Real.pi/6
  let a := Complex.exp ((t:ℂ)*Complex.I)
  have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have haz : a ≠ 0 := Complex.exp_ne_zero _
  let Q : ℂ[X] := C ((a^6)⁻¹) * F.comp (C a * X)
  have hpow : a^6 = (-1:ℂ)^k := by
    have ht : (6:ℝ)*t = (k:ℝ)*Real.pi := by dsimp [t]; ring
    rw [show a^6 = _ from EHP.source_rotation_pow t 6]
    norm_num only [Nat.cast_ofNat]
    rw [ht,←EHP.source_rotation_pow Real.pi k,Complex.exp_pi_mul_I]
  have hdQ : Q.natDegree = 6 := by
    simp [Q,natDegree_C_mul (inv_ne_zero (pow_ne_zero _ haz)),natDegree_comp,natDegree_C_mul_X a haz,hd]
  have hQ : Q.Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X a haz]; decide),hF.leadingCoeff,
      leadingCoeff_C_mul_X,hd,one_mul,inv_mul_cancel₀ (pow_ne_zero _ haz)]
  have coef (j : ℕ) : Q.coeff j = (a^6)⁻¹ * F.coeff j * a^j := by
    simp only [Q,coeff_C_mul,comp_C_mul_X_coeff,mul_assoc]
  have hcQ : Q.coeff 5 = 0 := by simp [coef,hc]
  have hnorm (j : ℕ) (_ : j ≤ 6) : ‖Q.coeff j‖ = ‖F.coeff j‖ := by
    simp [coef,norm_mul,norm_inv,norm_pow,ha]
  have ev (z : ℂ) : Q.eval z = (a^6)⁻¹ * F.eval (a*z) := by simp [Q,eval_comp]
  have hi : Isometry (fun z : ℂ => a*z) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp only [dist_eq_norm,←mul_sub,norm_mul,ha,one_mul]
  have hs : Function.Surjective (fun z : ℂ => a*z) := mul_left_surjective₀ haz
  have hlen (R : ℝ) :
      μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6))) =
      μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6))) := by
    let T := Complex.ofReal '' Icc (-(R^6)) (R^6)
    have symm (z : ℂ) : -z ∈ T ↔ z ∈ T := by
      constructor
      · rintro ⟨x,hx,hxe⟩
        refine ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
        rw [Complex.ofReal_neg,hxe,neg_neg]
      · rintro ⟨x,hx,hxe⟩
        refine ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
        rw [Complex.ofReal_neg,hxe]
    have e : Q.eval ⁻¹' T = (fun z : ℂ => a*z) ⁻¹' (F.eval ⁻¹' T) := by
      ext z
      simp only [mem_preimage,ev,hpow]
      rcases neg_one_pow_eq_or ℂ k with hp|hp
      · simp [hp]
      · simpa only [hp,inv_neg,inv_one,neg_mul,one_mul] using symm (F.eval (a*z))
    change μH[1] (Q.eval ⁻¹' T) = μH[1] (F.eval ⁻¹' T)
    rw [e,hi.hausdorffMeasure_preimage (Or.inr hs)]
    simp [hs.range_eq]
  refine ⟨Q,hQ,hdQ,hcQ,?_,hnorm,γ-2*t,?_,?_⟩
  · simp only [hlen]
  · have et : 2*t=(k:ℝ)*(2*Real.pi/6) := by dsimp [t]; ring
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hku
    change 0≤γ-2*t ∧ γ-2*t≤2*Real.pi/6
    rw [et]
    exact ⟨by linarith [hkl],by linarith [hku]⟩
  · have c4 : Q.coeff 4 = F.coeff 4/a^2 := by
      rw [coef]
      field_simp [haz]
      <;> ring
    rw [hnorm 4 (by decide),c4]
    conv_lhs => rw [hrepr]
    rw [show a^2 = _ from EHP.source_rotation_pow t 2]
    push_cast
    rw [sub_mul,Complex.exp_sub]
    ring
