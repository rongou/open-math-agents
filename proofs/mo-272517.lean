import OMAStatements.S_mo_272517
import Mathlib
open OMA.S_mo_272517 Filter Real

theorem OMA.solution : type_of% @OMA.S_mo_272517.main := by
  intro bv B hB
  obtain ⟨C,hC,hbv⟩ := bv (B+5) (by linarith)
  have hu : ∀ᶠ x : ℝ in atTop, ∀ Q : ℝ, 0 < Q → Q ≤ cutoff x (B+5) → total x Q ≤ C*x/(log x)^B := by
    filter_upwards [hbv, eventually_ge_atTop (exp 1)] with x hx hx1
    have xp := lt_of_lt_of_le (exp_pos 1) hx1
    have hl : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hx1
    have hp : 1 ≤ (log x)^(B+5) := one_le_rpow hl (by linarith)
    have hc : cutoff x (B+5) ≤ sqrt x := div_le_self (sqrt_nonneg _) hp
    intro Q hQ hle
    calc
      total x Q ≤ total x (cutoff x (B+5)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hle))
        intro q _ _
        apply sSup_nonneg
        rintro t ⟨y,a,_,_,_,_,_,rfl⟩
        exact abs_nonneg _
      _ ≤ C * sqrt x * cutoff x (B+5) * (log x)^5 := hx _ le_rfl hc
      _ = C*x/(log x)^B := by
        have hlp : 0 < log x := by linarith
        have h5 : (log x)^(5:ℝ) = (log x)^5 := by norm_cast
        rw [cutoff, rpow_add hlp, h5]
        field_simp
        ring_nf
        rw [sq_sqrt xp.le]
  refine ⟨C,hC,hu,?_⟩
  intro δ hd hδ
  have hg := (isLittleO_log_rpow_rpow_atTop (B+5) (sub_pos.mpr hδ)).eventuallyLE
  filter_upwards [hu,hg,eventually_gt_atTop (1:ℝ)] with x hx hg hx1
  have xp : 0 < x := by linarith
  have hl := log_pos hx1
  simp only [norm_eq_abs, abs_of_nonneg (rpow_nonneg hl.le _), abs_of_nonneg (rpow_nonneg xp.le _)] at hg
  apply hx _ (rpow_pos_of_pos xp _)
  apply (le_div_iff₀ (rpow_pos_of_pos hl _)).2
  calc
    x^δ * (log x)^(B+5) ≤ x^δ * x^(1/2-δ) := mul_le_mul_of_nonneg_left hg (rpow_nonneg xp.le _)
    _ = sqrt x := by rw [← rpow_add xp, sqrt_eq_rpow]; congr 1; ring

