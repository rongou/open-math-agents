import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R2
import Mathlib

-- Step Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R1.H2.R2.H1

open InnerProductSpace
open scoped RealInnerProductSpace Gradient

namespace OMA.MaxwellH1Kernel
open Arxiv.«2607.27197»

abbrev E3 := EuclideanSpace ℝ (Fin 3)

lemma charge_hasGradient (q : ℝ) (a x : E3) (hxa : x ≠ a) :
    HasGradientAt (fun y : E3 => q / dist y a) ((-q / ‖x-a‖^3) • (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs : HasFDerivAt (fun y : E3 => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hd : HasFDerivAt (fun y : E3 => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
    convert! hs.sqrt (pow_ne_zero 2 hn) using 1
    · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
    · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      field_simp
      norm_num
  have hi := ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! hi using 1
  ext v
  simp [div_eq_mul_inv, toDual_apply_apply, smul_smul]
  field_simp [hn]
  simp

lemma potential_hasGradient {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E3) (x : E3) (hx : x ∉ Set.range a) :
    HasGradientAt (potential q a) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) x := by
  have hn (j : Fin n) : x ≠ a j := fun h => hx ⟨j, h.symm⟩
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have hf : potential q a = fun y => ∑ j, q j / dist y (a j) := rfl
  rw [hf]
  have := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (charge_hasGradient (q j) (a j) x (hn j)).hasFDerivAt)
  have key : (toDual ℝ E3) (-((∑ j, (q j / ‖x - a j‖^3) • (x - a j)))) =
      ∑ i, (toDual ℝ E3) ((-q i / ‖x - a i‖ ^ 3) • (x - a i)) := by
    rw [← Finset.sum_neg_distrib, map_sum]
    simp only [neg_div, neg_smul]
  rw [key]
  exact this

lemma norm_sub_hasFDerivAt (a x : E3) (hxa : x ≠ a) :
    HasFDerivAt (fun y : E3 => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs : HasFDerivAt (fun y : E3 => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y; exact (Real.sqrt_sq (norm_nonneg _)).symm
  · simp only [Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

lemma coeff' (q : ℝ) (a x : E3) (hxa : x ≠ a) : ∃ C : E3 →L[ℝ] ℝ,
    HasFDerivAt (fun y : E3 => q / ‖y-a‖^3) C x ∧
      ∀ u, C u = -3 * (q / ‖x-a‖^5 * ⟪x - a, u⟫) := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hg : HasDerivAt (fun r : ℝ => q / r^3) (-(q * (3 * ‖x-a‖^2)) / (‖x-a‖^3)^2) ‖x-a‖ := by
    have := (hasDerivAt_const ‖x-a‖ q).div (hasDerivAt_pow 3 ‖x-a‖) (pow_ne_zero 3 hn)
    exact this.congr_deriv (by norm_num)
  refine ⟨_, hg.comp_hasFDerivAt (f := fun y : E3 => ‖y-a‖) x (norm_sub_hasFDerivAt a x hxa), fun u => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp

lemma field_hasFDerivAt {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E3) (x : E3) (hx : x ∉ Set.range a) :
    ∃ D : E3 →L[ℝ] E3, HasFDerivAt (fun y : E3 => (∑ j, (q j / ‖y - a j‖^3) • (y - a j))) D x ∧
      ∀ u : E3, D u = (∑ j, q j / ‖x - a j‖^3) • u
        - (3:ℝ) • ∑ j, (q j / ‖x - a j‖^5 * ⟪x - a j, u⟫) • (x - a j) := by
  have hn (j : Fin n) : x ≠ a j := fun h => hx ⟨j, h.symm⟩
  choose C hC hCu using fun j => coeff' (q j) (a j) x (hn j)
  have hj (j : Fin n) : HasFDerivAt (fun y : E3 => (q j / ‖y - a j‖^3) • (y - a j))
      ((q j / ‖x - a j‖^3) • ContinuousLinearMap.id ℝ E3 + (C j).smulRight (x - a j)) x :=
    (hC j).fun_smul ((hasFDerivAt_id x).sub_const (a j))
  refine ⟨∑ j, ((q j / ‖x - a j‖^3) • ContinuousLinearMap.id ℝ E3 + (C j).smulRight (x - a j)),
    ?_, ?_⟩
  · exact HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hj j)
  · intro u
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.coe_id', id_eq,
      ContinuousLinearMap.smulRight_apply, hCu, Finset.sum_add_distrib, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← neg_smul]
    congr 1
    ring

theorem kernel (n : ℕ) (q : Fin n → ℝ) (a : Fin n → E3) (x u : E3)
    (hx : x ∉ Set.range a) (hsum : (∑ j, q j / ‖x - a j‖^3) = 0)
    (hmom : (∑ j, (q j / ‖x - a j‖^5 * ⟪x - a j, u⟫) • (x - a j)) = 0)
    (hnd : HasNondegenerateHessianAt (potential q a) x) : u = 0 := by
  obtain ⟨D, hD, hDu⟩ := field_hasFDerivAt q a x hx
  have hopen : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  have hev : fderiv ℝ (potential q a) =ᶠ[nhds x]
      fun y => -(innerSL ℝ ((∑ j, (q j / ‖y - a j‖^3) • (y - a j)))) := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [(potential_hasGradient q a y hy).hasFDerivAt.fderiv]
    ext w
    simp [toDual_apply_apply, innerSL_apply_apply]
  have hF : HasFDerivAt (fun y => -(innerSL ℝ ((∑ j, (q j / ‖y - a j‖^3) • (y - a j)))))
      (-((innerSL ℝ).comp D)) x :=
    (((innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).hasFDerivAt).comp x hD).neg
  have hD0 : D u = 0 := by rw [hDu u, hsum, hmom]; simp
  by_contra hu
  obtain ⟨w, hw⟩ := hnd u hu
  apply hw
  rw [iteratedFDeriv_two_apply, hev.fderiv_eq, hF.fderiv]
  simp [hD0]

end OMA.MaxwellH1Kernel

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R2.H1 := by
  intro n q a x u hx hsum hmom hnd
  exact OMA.MaxwellH1Kernel.kernel n q a x u hx hsum hmom hnd
