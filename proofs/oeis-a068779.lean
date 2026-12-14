import OMAStatements.S_oeis_a068779

open OMA.S_oeis_a068779

-- A nonzero units digit becomes the leading digit after reversal.
private theorem quotient_lt_ten (a : ℕ) (ha : 0 < a) (hmod : a % 10 ≠ 0) :
    a / digitReversal a < 10 := by
  have d := Nat.digits_def' (b := 10) (by omega) ha
  have s := Nat.lt_base_pow_length_digits (b := 10) (m := a) (by omega)
  rw [d, List.length_cons, pow_succ] at s
  have b : 10 ^ (Nat.digits 10 (a / 10)).length ≤ digitReversal a := by
    rw [digitReversal, d, Nat.ofDigits_reverse_cons]
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hmod)).trans (Nat.le_add_left _ _)
  exact Nat.div_lt_of_lt_mul (s.trans_le (Nat.mul_le_mul_right 10 b))

private def candidate : ℕ → ℕ
  | 5 => 120
  | 6 => 350
  | 7 => 230
  | 8 => 450
  | 9 => 890
  | _ => 0

private theorem candidate_valid (n : ℕ) (lo : 5 ≤ n) (hi : n < 10) :
    candidate n ∈ {k : ℕ | 0 < k ∧ k / digitReversal k = n} ∧ candidate n ≤ 890 := by
  interval_cases n <;> decide +kernel

private theorem bounded (a : ℕ) (ha : a ≤ 890) :
    10 ∣ a ∨ a / digitReversal a < 5 ∨ candidate (a / digitReversal a) < a :=
  (by decide +kernel : ∀ k ≤ 890,
    10 ∣ k ∨ k / digitReversal k < 5 ∨ candidate (k / digitReversal k) < k) a ha

theorem OMA.solution : type_of% @OMA.S_oeis_a068779.main := by
  rintro n a e ⟨⟨b, d⟩, m⟩
  by_contra h
  have i := quotient_lt_ten a b (fun k => h (Nat.dvd_of_mod_eq_zero k))
  rw [d] at i
  obtain ⟨v, c⟩ := candidate_valid n e i
  have x := m v
  have t := bounded a (x.trans c)
  rw [d] at t
  omega

