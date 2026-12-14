import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6


def quinticPhaseArea (α β f g : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0


theorem lintegral_Ioi_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f (-h)) = ∫⁻ h in Iio (0:ℝ), f h := by
  calc
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f (-h) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro h
      simp only [Set.indicator_apply,mem_Ioi,mem_Iio,neg_lt_zero]
    _ = ∫⁻ h : ℝ, (Iio (0:ℝ)).indicator f h :=
      lintegral_neg_eq_self (μ:=volume) _
    _ = _ := lintegral_indicator measurableSet_Iio _

theorem lintegral_Ioi_add_comp_neg (f : ℝ → ℝ≥0∞) :
    (∫⁻ h in Ioi (0:ℝ), f h) + (∫⁻ h in Ioi (0:ℝ), f (-h)) =
      ∫⁻ h : ℝ, f h := by
  rw [lintegral_Ioi_comp_neg,Measure.restrict_congr_set Iio_ae_eq_Iic]
  simpa only [compl_Ioi] using lintegral_add_compl f (A:=Ioi (0:ℝ)) measurableSet_Ioi


end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

private theorem phase_add_alpha (α β f g θ h : ℝ) :
    cubicPhaseTest 5 (α+Real.pi) β f g θ h = cubicPhaseTest 5 α β f g θ h := by
  unfold cubicPhaseTest
  rw [show 5*θ+(α+Real.pi)=5*θ+α+Real.pi by ring,
    show (5-3)*θ+(α+Real.pi)+β=(5-3)*θ+α+β+Real.pi by ring,
    show (5-2)*θ+(α+Real.pi)=(5-2)*θ+α+Real.pi by ring]
  simp only [Real.sin_add_pi,Real.cos_add_pi]
  ring

private theorem phase_add_beta (α β f g θ h : ℝ) :
    cubicPhaseTest 5 α (β+Real.pi) f g θ h = cubicPhaseTest 5 α β f g θ (-h) := by
  unfold cubicPhaseTest
  rw [show (5-3)*θ+α+(β+Real.pi)=(5-3)*θ+α+β+Real.pi by ring,Real.sin_add_pi]
  ring

private theorem phase_reflection (α β f g θ h : ℝ) :
    cubicPhaseTest 5 (-α) (-β) f g (Real.pi-θ) h = cubicPhaseTest 5 α β f g θ h := by
  have s₅ (x : ℝ) : Real.sin (5*Real.pi-x)=Real.sin x := by
    have ht := Real.sin_nat_mul_pi_sub x 5
    norm_num at ht
    exact ht
  have c₅ (x : ℝ) : Real.cos (5*Real.pi-x)= -Real.cos x := by
    have ht := Real.cos_nat_mul_pi_sub x 5
    norm_num at ht
    exact ht
  have s₃ (x : ℝ) : Real.sin (3*Real.pi-x)=Real.sin x := by
    have ht := Real.sin_nat_mul_pi_sub x 3
    norm_num at ht
    exact ht
  have s₂ (x : ℝ) : Real.sin (2*Real.pi-x)= -Real.sin x := by
    simpa using Real.sin_nat_mul_pi_sub x 2
  have c₂ (x : ℝ) : Real.cos (2*Real.pi-x)=Real.cos x := by
    simpa using Real.cos_nat_mul_pi_sub x 2
  unfold cubicPhaseTest
  norm_num only [show (5:ℝ)-3=2 by norm_num,show (5:ℝ)-2=3 by norm_num]
  rw [show 5*(Real.pi-θ)+ -α=5*Real.pi-(5*θ+α) by ring,
    show 3*(Real.pi-θ)+ -α=3*Real.pi-(3*θ+α) by ring,
    show 2*(Real.pi-θ)+ -α+ -β=2*Real.pi-(2*θ+α+β) by ring,
    show 2*(Real.pi-θ)=2*Real.pi-(2*θ) by ring]
  simp only [s₅,c₅,s₃,s₂,c₂]
  ring

theorem quintic_phase_area_periodic_alpha (β f g : ℝ) :
    Function.Periodic (fun α => quinticPhaseArea α β f g) Real.pi := by
  intro α
  simp only [quinticPhaseArea,phase_add_alpha]

theorem quintic_phase_area_periodic_beta (α f g : ℝ) :
    Function.Periodic (fun β => quinticPhaseArea α β f g) Real.pi := by
  intro β
  simp only [quinticPhaseArea,phase_add_beta]
  apply lintegral_congr
  intro θ
  exact lintegral_neg_eq_self (μ:=volume)
    (fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0)

private theorem reflect_angle_integral (F : ℝ → ℝ≥0∞) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, F (Real.pi-θ))=∫⁻ θ in Icc (0:ℝ) Real.pi, F θ := by
  let S := Icc (0:ℝ) Real.pi
  calc
    _ = ∫⁻ θ : ℝ, S.indicator F (Real.pi-θ) := by
      rw [←lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro θ
      have h : Real.pi-θ∈S ↔ θ∈S := by
        change (0 ≤ Real.pi-θ ∧ Real.pi-θ ≤ Real.pi) ↔ (0 ≤ θ ∧ θ ≤ Real.pi)
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      simp only [Set.indicator_apply,h,S]
    _ = ∫⁻ θ : ℝ, S.indicator F θ := lintegral_sub_left_eq_self _ _
    _ = _ := lintegral_indicator measurableSet_Icc F

theorem quintic_phase_area_reflect (α β f g : ℝ) :
    quinticPhaseArea (-α) (-β) f g=quinticPhaseArea α β f g := by
  have h (θ h : ℝ) : cubicPhaseTest 5 (-α) (-β) f g θ h =
      cubicPhaseTest 5 α β f g (Real.pi-θ) h := by
    simpa only [sub_sub_cancel] using phase_reflection α β f g (Real.pi-θ) h
  simp only [quinticPhaseArea,h]
  exact reflect_angle_integral
    (fun θ => ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0)

/-- A single representative of the phases works for every pair of coefficient sizes. -/
theorem quintic_phase_representative (α β : ℝ) :
    ∃ a ∈ Icc (0:ℝ) (Real.pi/2), ∃ b ∈ Icc (0:ℝ) Real.pi,
      ∀ f g, quinticPhaseArea α β f g=quinticPhaseArea a b f g := by
  let a := toIcoMod Real.pi_pos 0 α
  let b := toIcoMod Real.pi_pos 0 β
  have ha : a∈Ico (0:ℝ) Real.pi := toIcoMod_mem_Ico' Real.pi_pos _
  have hb : b∈Ico (0:ℝ) Real.pi := toIcoMod_mem_Ico' Real.pi_pos _
  have hred (f g : ℝ) : quinticPhaseArea α β f g=quinticPhaseArea a b f g := by
    dsimp [a,b]
    rw [←self_sub_toIcoDiv_zsmul,←self_sub_toIcoDiv_zsmul]
    exact (((quintic_phase_area_periodic_beta _ f g).sub_zsmul_eq _).trans
      ((quintic_phase_area_periodic_alpha β f g).sub_zsmul_eq _)).symm
  by_cases h : a ≤ Real.pi/2
  · exact ⟨a,⟨ha.1,h⟩,b,⟨hb.1,hb.2.le⟩,hred⟩
  · refine ⟨Real.pi-a,⟨sub_nonneg.mpr ha.2.le,by linarith only [lt_of_not_ge h]⟩,
      Real.pi-b,⟨sub_nonneg.mpr hb.2.le,sub_le_self _ hb.1⟩,?_⟩
    intro f g
    rw [hred,←quintic_phase_area_reflect a b,show Real.pi-a= -a+Real.pi by ring,
      show Real.pi-b= -b+Real.pi by ring]
    exact (((quintic_phase_area_periodic_beta _ f g) (-b)).trans
      ((quintic_phase_area_periodic_alpha (-b) f g) (-a))).symm

end EHP

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

/-- The part of the cubic slice test that survives at zero constant term.
It is a cubic polynomial in the square of the height. -/
def cubicEvenSlice (n α f θ h : ℝ) : ℝ :=
  4/27*Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))^3 +
  h^2*((f*Real.sin (2*θ))^2-4/3*(f*Real.sin ((n-2)*θ+α))^2) +
  4*h^4*f*Real.cos (2*θ)-4*h^6

private theorem phase_even_expansion (n α β f g θ h : ℝ) :
    let y := Real.sin (n*θ+α)
    let c := g*Real.sin ((n-3)*θ+α+β)
    let b := 2*h*f*Real.sin (2*θ)*y+4*h^3*Real.cos (n*θ+α)
    cubicPhaseTest n α β f g θ h=cubicEvenSlice n α f θ h+c*b+(c*y)^2 := by
  dsimp [cubicPhaseTest,cubicEvenSlice]
  ring

/-- Completing the square in the constant coefficient of the slice.
The remaining term is the cube of its depressed cubic's linear coefficient,
up to the explicit positive factor. -/
theorem cubic_phase_square_identity (n α β f g θ h : ℝ) :
    let y := Real.sin (n*θ+α)
    let c := g*Real.sin ((n-3)*θ+α+β)
    let b := 2*h*f*Real.sin (2*θ)*y+4*h^3*Real.cos (n*θ+α)
    4*y^2*cubicPhaseTest n α β f g θ h =
      (2*y^2*c+b)^2+16/27*(y*(f*Real.sin ((n-2)*θ+α))-3*h^2)^3 := by
  dsimp only
  rw [phase_even_expansion]
  dsimp [cubicEvenSlice]
  rw [show (n-2)*θ+α=(n*θ+α)-2*θ by ring,Real.sin_sub]
  linear_combination -(16*h^6)*(Real.sin_sq_add_cos_sq (n*θ+α))

/-- This condition on the leading and linear terms forces a positive
discriminant for every constant coefficient of the slice. -/
theorem cubic_phase_positive_of_slope (n α β f g θ h : ℝ)
    (hs : 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))) :
    0<cubicPhaseTest n α β f g θ h := by
  have hh := cubic_phase_square_identity n α β f g θ h
  dsimp only at hh
  have hprod : 0 < 4*(Real.sin (n*θ+α))^2 * cubicPhaseTest n α β f g θ h := by
    rw [hh]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hs) 3))
  by_contra! he
  exact hprod.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) he)

private theorem cubic_pair_positive (n α β f g θ h : ℝ)
    (he : 0<cubicEvenSlice n α f θ h) :
    0<cubicPhaseTest n α β f g θ h ∨ 0<cubicPhaseTest n α β f g θ (-h) := by
  rw [phase_even_expansion,phase_even_expansion]
  have hsym : cubicEvenSlice n α f θ (-h)=cubicEvenSlice n α f θ h := by
    unfold cubicEvenSlice; ring
  rw [hsym]
  by_contra! hz
  nlinarith only [he,hz.1,hz.2,sq_nonneg
    (g*Real.sin ((n-3)*θ+α+β)*Real.sin (n*θ+α))]

private theorem phase_measurable_height (n α β f g θ : ℝ) :
    Measurable (fun h : ℝ => if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) := by
  have hcont : Continuous (fun h => cubicPhaseTest n α β f g θ h) := by unfold cubicPhaseTest; fun_prop
  exact Measurable.ite (isOpen_lt continuous_const hcont).measurableSet measurable_const measurable_const

/-- At heights h and -h, the even part alone can certify one intersection
loss. The slope condition certifies two, independently of both g and β. -/
theorem cubic_pair_indicator_bound (n α β f g θ h : ℝ) :
    (if 0<cubicEvenSlice n α f θ h then (1:ℝ≥0∞) else 0) +
      (if 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α)) then (1:ℝ≥0∞) else 0)  ≤ 
    (if 0<cubicPhaseTest n α β f g θ h then (1:ℝ≥0∞) else 0) +
      (if 0<cubicPhaseTest n α β f g θ (-h) then (1:ℝ≥0∞) else 0) := by
  by_cases hs : 3*h^2<Real.sin (n*θ+α)*(f*Real.sin ((n-2)*θ+α))
  · have hp := cubic_phase_positive_of_slope n α β f g θ h hs
    have hm := cubic_phase_positive_of_slope n α β f g θ (-h) (by simpa only [neg_sq] using hs)
    simp only [if_pos hs,if_pos hp,if_pos hm]
    split <;> simp
  · simp only [if_neg hs,add_zero]
    by_cases he : 0<cubicEvenSlice n α f θ h
    · rcases cubic_pair_positive n α β f g θ h he with hp|hm
      · simp [he,hp]
      · simp [he,hm]
    · simp [he]

theorem quintic_phase_area_ge_paired (α β f g : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0<cubicEvenSlice 5 α f θ h then (1:ℝ≥0∞) else 0) +
      (if 3*h^2<Real.sin (5*θ+α)*(f*Real.sin (3*θ+α)) then (1:ℝ≥0∞) else 0))  ≤ 
      quinticPhaseArea α β f g := by
  unfold quinticPhaseArea
  apply lintegral_mono
  intro θ
  let F := fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  calc
    _  ≤  ∫⁻ h in Ioi (0:ℝ), F h+F (-h) := by
      apply lintegral_mono
      intro h
      simpa only [F,show (5:ℝ)-2=3 by norm_num] using
        cubic_pair_indicator_bound 5 α β f g θ h
    _ = _ := by
      rw [lintegral_add_left (phase_measurable_height 5 α β f g θ)]
      exact lintegral_Ioi_add_comp_neg F

end EHP

open Set MeasureTheory EHP
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h α β g hg
  obtain ⟨a,ha,b,hb,hrep⟩ := quintic_phase_representative α β
  suffices hh : ENNReal.ofReal (17623/10000) < quinticPhaseArea α β 1 g by
    norm_num [quinticPhaseArea,cubicPhaseTest] at hh ⊢
    exact hh
  rw [hrep]
  have low := h a ha
  have pair := quintic_phase_area_ge_paired a b 1 g
  have low' : ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ quinticPhaseArea a b 1 g := by
    apply le_trans low
    norm_num [cubicEvenSlice] at pair ⊢
    exact pair
  apply lt_of_lt_of_le _ low'
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  linarith only [Real.pi_gt_d4]
