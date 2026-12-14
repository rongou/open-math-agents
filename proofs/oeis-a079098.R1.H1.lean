import OMAReductions.R_oeis_a079098_R1

-- Step oeis-a079098.R1.H1: hypothesis H1 of reduction oeis-a079098.R1

/-! Primes increase, so the next prime is p + 1 + d with d^2 < 4p, hence d < 2 sqrt p and the next prime is below (sqrt p + 1)^2. -/

open OMA.S_oeis_a079098

theorem OMA.solution : OMA.R_oeis_a079098_R1.H1 := by
  intro h i hi
  have key := h i hi
  have hlt : prime i < prime (i + 1) := by
    unfold prime
    apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
    omega
  set p := prime i with hp
  set q := prime (i + 1) with hq
  obtain ⟨d, hd⟩ : ∃ d, q = p + 1 + d := ⟨q - p - 1, by omega⟩
  have hd' : q - p - 1 = d := by omega
  rw [hd'] at key
  have keyR : (d : ℝ) ^ 2 < 4 * (p : ℝ) := by exact_mod_cast key
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hp0
  have hs0 := Real.sqrt_nonneg (p : ℝ)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hdlt : (d : ℝ) < 2 * Real.sqrt p := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul hc hc (by positivity) hd0]
  have hq' : Real.sqrt (q : ℝ) < Real.sqrt p + 1 := by
    rw [Real.sqrt_lt' (by linarith), hd]
    push_cast
    nlinarith
  linarith
