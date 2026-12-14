import OMAReductions.R_oeis_a090315_R1

-- Credit: @chaselario
open OMA.S_oeis_a090315

-- All-nines numbers are fixed by digit reversal. Choosing a factorial
-- length makes every shorter all-nines number up to a prescribed length
-- a divisor, so these palindromes have unbounded divisor counts.
theorem OMA.solution : OMA.R_oeis_a090315_R1.H1 := by
  have digits (n : ℕ) : Nat.digits 10 (10 ^ n - 1) = List.replicate n 9 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : 0 < (10 : ℕ) ^ n := by positivity
      have he : 10 ^ (n + 1) - 1 = 9 + 10 * (10 ^ n - 1 : ℕ) := by
        rw [pow_succ]
        omega
      rw [he, Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)),
        ih, List.replicate_succ]
  apply Set.infinite_of_forall_exists_gt
  intro B
  let N := (B + 1).factorial
  let k := 10 ^ N - 1
  have hk : 0 < k :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (Nat.factorial_pos _).ne')
  have hrev : revNum k = k := by
    unfold revNum k
    rw [digits, List.reverse_replicate, ← digits, Nat.ofDigits_digits]
  have hcard : B < k.divisors.card := by
    suffices (Finset.range (B + 1)).card ≤ k.divisors.card by
      simpa using this
    refine Finset.card_le_card_of_injOn (fun i : ℕ => 10 ^ (i + 1) - 1) ?_ ?_
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      exact Nat.mem_divisors.mpr
        ⟨Nat.pow_sub_one_dvd_pow_sub_one 10 (Nat.dvd_factorial (by omega) hi'), hk.ne'⟩
    · intro i _ j _ he
      change (10 : ℕ) ^ (i + 1) - 1 = 10 ^ (j + 1) - 1 at he
      have hi : 0 < (10 : ℕ) ^ (i + 1) := by positivity
      have hj : 0 < (10 : ℕ) ^ (j + 1) := by positivity
      have hpow : (10 : ℕ) ^ (i + 1) = 10 ^ (j + 1) := by omega
      exact Nat.succ.inj ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 10)).injective hpow)
  exact ⟨k.divisors.card, ⟨by omega, k, hk, rfl, by rw [hrev]⟩, hcard⟩
