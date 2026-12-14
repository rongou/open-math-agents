import OMAReductions.R_mo_250504_R1
open Finset

-- Step H2 of reduction mo-250504.R1 (reductions/mo-250504.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_mo_250504_R1.H2 := by
  intro A S f w
  have weighted_density :
      ∀ (T : Finset ℕ) (g : ℕ → ℝ),
        (∑ J ∈ T.powerset, (-1 : ℝ) ^ J.card * ∏ p ∈ J, g p) =
          ∏ p ∈ T, (1 - g p) := by
    intro T g
    simpa using (prod_sub (fun _ : ℕ => (1 : ℝ)) g T).symm
  have inclusion_exclusion :
      (∑ J ∈ S.powerset, (-1 : ℝ) ^ J.card *
        ((A.filter fun a => ∀ p ∈ J, p ∣ f a).card : ℝ)) =
        ((A.filter fun a => ∀ p ∈ S, ¬p ∣ f a).card : ℝ) := by
    classical
    have indicator (J : Finset ℕ) (a : ℕ) :
        (if ∀ p ∈ J, p ∣ f a then (1 : ℝ) else 0) =
          ∏ p ∈ J, (if p ∣ f a then (1 : ℝ) else 0) := by
      simp [prod_boole]
    simp_rw [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      indicator, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [weighted_density]
    have term (p : ℕ) :
        1 - (if p ∣ f a then (1 : ℝ) else 0) =
          (if ¬p ∣ f a then (1 : ℝ) else 0) := by
      split_ifs <;> simp_all
    simp_rw [term]
    exact prod_boole
  simp_rw [mul_sub]
  rw [sum_sub_distrib, inclusion_exclusion]
  congr 1
  simp_rw [mul_left_comm ((-1 : ℝ) ^ _), ← mul_sum]
  rw [weighted_density]
