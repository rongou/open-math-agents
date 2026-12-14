import OMAStatements.S_mo_152261
import Mathlib

open Set Filter MeasureTheory Real

theorem OMA.solution : type_of% @OMA.S_mo_152261.main := by
  classical
  intro a S C hS hC Z
  obtain ⟨z, hz⟩ := exists_nat_gt (max (exp C) (max (Z:ℝ) 1))
  have he : exp C < z := lt_of_le_of_lt (le_max_left _ _) hz
  have hz' := lt_of_le_of_lt (le_max_right _ _) hz
  have hZ : (Z:ℝ) < z := lt_of_le_of_lt (le_max_left _ _) hz'
  have h1 : (1:ℝ) < z := lt_of_le_of_lt (le_max_right _ _) hz'
  have hl : C < log z := by rwa [← log_exp C, log_lt_log_iff (exp_pos _) (by linarith)]
  let D := (Finset.range z).erase 0
  let T := D.image (fun d : ℕ => log d / log z)
  let G := fun x : ℝ => if x ∈ T then (0:ℝ) else 1
  refine ⟨z, by exact_mod_cast hZ, by exact_mod_cast h1, G, T, ?_, ?_, ?_⟩
  · intro x; by_cases h : x ∈ T <;> simp [G,h]
  · intro x hx
    have hn := T.finite_toSet.isClosed.isOpen_compl.mem_nhds (show x ∈ (T : Set ℝ)ᶜ from hx)
    have eq : G =ᶠ[nhds x] (fun _ => (1:ℝ)) := by
      filter_upwards [hn] with y hy
      simp [G, show y ∉ T from hy]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq eq, by simp [eq.deriv_eq, G, hx]⟩
  · have hi : (∫ x in 0..1, G x) = 1 := by
      calc
        _ = ∫ _ in 0..1, (1:ℝ) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp (T.finite_toSet.measure_zero _)] with x hx
          simp [G, show x ∉ T from hx]
        _ = 1 := by simp
    have hs : (∑ d ∈ D, a d * G (log d / log z)) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hh : log d / log z ∈ T := Finset.mem_image_of_mem _ hd
      simp [G, hh]
    change C*S < |(∑ d ∈ D, _) - _|
    rw [hs,hi,mul_one,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hS.le (le_trans hC hl.le))]
    nlinarith [mul_pos hS (sub_pos.mpr hl)]

