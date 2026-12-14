import OMAStatements.S_mo_319399
import Mathlib

-- Proof against a statement another account has sent (pull request 132184); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319399.main)`.

open MeasureTheory Set

lemma int_zero : ∫ s in (0 : ℝ)..4, (1 : ℝ) * (max (s - 1) 0 * (s - 3)) = 0 := by
  have hc : Continuous (fun s : ℝ => (1 : ℝ) * (max (s - 1) 0 * (s - 3))) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 4)]
  have h1 : ∫ s in (0 : ℝ)..1, (1 : ℝ) * (max (s - 1) 0 * (s - 3)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have : max (s - 1) 0 = 0 := max_eq_right (by linarith [hs.2])
      simp [this]
  have h2 : ∫ s in (1 : ℝ)..4, (1 : ℝ) * (max (s - 1) 0 * (s - 3)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun s : ℝ => (s - 1) * (s - 3))]
    · have hd : ∀ x ∈ Set.uIcc (1 : ℝ) 4,
          HasDerivAt (fun s : ℝ => s ^ 3 / 3 - 2 * s ^ 2 + 3 * s) ((x - 1) * (x - 3)) x := by
        intro x _
        have := (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).const_mul 2)).add
          ((hasDerivAt_id x).const_mul 3)
        have e1 : (((fun x : ℝ => x ^ 3 / 3) - fun y => 2 * y ^ 2) + fun y => 3 * id y)
            = fun s : ℝ => s ^ 3 / 3 - 2 * s ^ 2 + 3 * s := by
          funext s
          simp
        rw [e1] at this
        refine this.congr_deriv ?_
        norm_num
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun s : ℝ => (s - 1) * (s - 3))).intervalIntegrable 1 4)]
      norm_num
    · intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      have : max (s - 1) 0 = s - 1 := max_eq_left (by linarith [hs.1])
      simp [this]
  rw [h1, h2, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  refine ⟨fun K f lam hint => ?_, ?_⟩
  · have hsplit : ∀ x ∈ Ioo (0 : ℝ) 1, (∫ s in (0 : ℝ)..4, K s x * f s)
        = (∫ s in (0 : ℝ)..1, K s x * f s) + ∫ s in (1 : ℝ)..4, K s x * f s := by
      intro x hx
      have h04 := hint x hx
      rw [intervalIntegral.integral_add_adjacent_intervals
        (h04.mono_set (Set.uIcc_subset_uIcc (by simp) (by simp [Set.mem_uIcc])))
        (h04.mono_set (Set.uIcc_subset_uIcc (by simp [Set.mem_uIcc]) (by simp)))]
    constructor
    · intro h x hx
      have := h x hx
      rw [hsplit x hx] at this
      linarith
    · intro h x hx
      have := h x hx
      rw [hsplit x hx]
      linarith
  · refine ⟨fun s => max (s - 1) 0 * (s - 3), by fun_prop, by norm_num, fun lam x hx => ?_⟩
    rw [int_zero]
    have : max (x - 1) 0 = 0 := max_eq_right (by linarith [hx.2])
    simp [this]
