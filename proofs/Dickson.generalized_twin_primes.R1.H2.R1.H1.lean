import OMAReductions.R_Dickson_generalized_twin_primes_R1_H2_R1
import Mathlib

/-! Bridge: for `S = {0, 2m}` the local factor uses `#{0, 2m mod p} = 1` if `p ∣ 2m` and `2`
otherwise, and `∏_{a ∈ S} (n + a) = n (n + 2m)`; the summands are nonnegative, so the sum over odd
`n` is at most the full sum; `δ = 1 / (k + 1)`; and bounds for some `N ≥ M` for every `M` give
`∃ᶠ N in atTop`. -/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace DicksonTwinR1H2R1H1

theorem card_image_pair (m p : ℕ) (hm : 0 < m) :
    ((({0, 2 * m} : Finset ℕ).image (fun a => a % p)).card : ℝ) =
      (if p ∣ 2 * m then (1 : ℝ) else 2) := by
  rw [Finset.image_insert, Finset.image_singleton, Nat.zero_mod]
  by_cases h : p ∣ 2 * m
  · have : 2 * m % p = 0 := Nat.mod_eq_zero_of_dvd h
    rw [this, if_pos h]; simp
  · have : 2 * m % p ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    rw [if_neg h, Finset.card_insert_of_notMem (by simpa [eq_comm] using this)]
    simp

theorem prod_pair (m n : ℕ) (hm : 0 < m) :
    ∏ a ∈ ({0, 2 * m} : Finset ℕ), (n + a) = n * (n + 2 * m) := by
  rw [Finset.prod_insert (by simp; omega), Finset.prod_singleton, add_zero]

end DicksonTwinR1H2R1H1

theorem OMA.solution : OMA.R_Dickson_generalized_twin_primes_R1_H2_R1.H1 := by
  intro h m hm
  obtain ⟨r, hr0, hr1, l, k, hl, hmain⟩ := h m hm
  refine ⟨r, hr0, hr1, l, hl, 1 / ((k : ℝ) + 1), by positivity, ?_⟩
  dsimp only at hmain ⊢
  have hS : (∏' p : Nat.Primes,
      (1 - (((({0, 2 * m} : Finset ℕ).image (fun a => a % (p : ℕ))).card : ℕ) : ℝ) / (p : ℝ)) /
        (1 - 1 / (p : ℝ)) ^ 2) =
      ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) ∣ 2 * m then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2 := by
    congr 1
    funext p
    rw [DicksonTwinR1H2R1H1.card_image_pair m p hm]
  rw [hS]
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨N, hN, hineq⟩ := hmain M
  refine ⟨N, le_of_max_le_left hN, ?_⟩
  refine le_trans hineq ?_
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : 1 ≤ n := by
    have := (Finset.mem_Ioc.mp hn).1
    have h2 : 2 ≤ N := le_of_max_le_right hN
    omega
  have hpos : 0 ≤ ((if n.Prime then log (n : ℝ) else 0) +
      (if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0)) := by
    have h1 : (0 : ℝ) ≤ if n.Prime then log (n : ℝ) else 0 := by
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast hn1)
      · exact le_rfl
    have h2 : (0 : ℝ) ≤ if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0 := by
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 2 * m by omega))
      · exact le_rfl
    linarith
  rw [DicksonTwinR1H2R1H1.prod_pair m n hm]
  by_cases hodd : n % 2 = 1
  · rw [if_pos hodd]
  · rw [if_neg hodd]; exact mul_nonneg hpos (sq_nonneg _)
