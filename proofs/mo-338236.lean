import OMAStatements.S_mo_338236
import Mathlib

namespace OMA.W227

theorem nth_succ_le (j : ℕ) : Nat.nth Nat.Prime (j + 1) ≤ 2 * Nat.nth Nat.Prime j := by
  have h0 : Nat.nth Nat.Prime j ≠ 0 := by
    have := Nat.add_two_le_nth_prime j; omega
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul _ h0
  by_contra hc
  have : q < Nat.nth Nat.Prime (j + 1) := by omega
  have := Nat.le_nth_of_lt_nth_succ this hq
  omega

theorem nth_le_pow (j : ℕ) : Nat.nth Nat.Prime j ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ j ih => have := nth_succ_le j; rw [pow_succ]; omega

theorem key (j : ℕ) :
    1 / (2 * (Nat.nth Nat.Prime j : ℝ)) ≤
      (Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 2 - 1 : ℕ) : ℝ)) := by
  set p : ℝ := (Nat.nth Nat.Prime j : ℝ) with hp
  have hp2 : (2 : ℝ) ≤ p := by
    have := Nat.add_two_le_nth_prime j
    rw [hp]; exact_mod_cast (by omega : 2 ≤ Nat.nth Nat.Prime j)
  have hp0 : 0 < p := by linarith
  have hj : ((j + 2 - 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
    rw [show j + 2 - 1 = j + 1 by omega]; push_cast; ring
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [hj]
  have hexp : -((j + 2 : ℕ) : ℝ) / ((j : ℝ) + 1) = -1 + (-(1 / ((j : ℝ) + 1))) := by
    push_cast; field_simp; ring
  rw [hexp, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_neg hp0.le]
  -- p ^ (1/(j+1)) ≤ 2
  have hb : p ^ (1 / ((j : ℝ) + 1)) ≤ 2 := by
    have h1 : p ≤ (2 : ℝ) ^ ((j : ℝ) + 1) := by
      rw [hp]
      have := nth_le_pow j
      have h' : ((Nat.nth Nat.Prime j : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [show (2 : ℝ) ^ ((j : ℝ) + 1) = ((2 ^ (j + 1) : ℕ) : ℝ) by
        rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; push_cast; ring]
      exact h'
    calc p ^ (1 / ((j : ℝ) + 1)) ≤ ((2 : ℝ) ^ ((j : ℝ) + 1)) ^ (1 / ((j : ℝ) + 1)) :=
          Real.rpow_le_rpow hp0.le h1 (by positivity)
      _ = 2 := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hj0.ne', Real.rpow_one]
  have hpos : 0 < p ^ (1 / ((j : ℝ) + 1)) := Real.rpow_pos_of_pos hp0 _
  rw [div_le_iff₀ (by positivity)]
  rw [show p⁻¹ * (p ^ (1 / ((j : ℝ) + 1)))⁻¹ * (2 * p) = 2 / p ^ (1 / ((j : ℝ) + 1)) by
    field_simp]
  rw [le_div_iff₀ hpos]; linarith

end OMA.W227

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338236.main) := by
  rintro ⟨-, hs⟩
  change Summable (fun j : ℕ => (-1 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime (j + 2 - 1 - 1) : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 2 - 1 : ℕ) : ℝ)))) at hs
  simp only [show ∀ j : ℕ, j + 2 - 1 - 1 = j from fun j => by omega] at hs
  have ha := hs.abs
  have h1 : Summable (fun j : ℕ => 1 / (2 * (Nat.nth Nat.Prime j : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) ha
    show _ ≤ |(-1 : ℝ) ^ (j + 2) * ((j + 2 : ℕ) : ℝ) *
        ((Nat.nth Nat.Prime j : ℝ) ^ (-((j + 2 : ℕ) : ℝ) / ((j + 2 - 1 : ℕ) : ℝ)))|
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have := OMA.W227.key j
    have h2 : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith [Real.rpow_pos_of_pos (show (0:ℝ) < (Nat.nth Nat.Prime j : ℝ) by
      have := Nat.add_two_le_nth_prime j; exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime j))
      (-((j + 2 : ℕ) : ℝ) / ((j + 2 - 1 : ℕ) : ℝ))]
  have h2 : Summable (fun j : ℕ => 1 / (Nat.nth Nat.Prime j : ℝ)) := by
    have := h1.mul_left 2
    refine this.congr (fun j => ?_)
    have : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by
      have := Nat.add_two_le_nth_prime j; exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime j)
    field_simp
  apply not_summable_one_div_on_primes
  have hinj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective Nat.infinite_setOfPred_prime
  refine (Function.Injective.summable_iff hinj (fun x hx => ?_)).mp ?_
  · rw [Set.indicator_of_notMem]
    intro hp
    apply hx
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
    exact hp
  · refine h2.congr (fun j => ?_)
    simp [Set.indicator_of_mem, Nat.prime_nth_prime]
