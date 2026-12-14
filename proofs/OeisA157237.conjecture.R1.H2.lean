import OMAReductions.R_OeisA157237_conjecture_R1

-- Step OeisA157237.conjecture.R1.H2: the listed indices have value zero.
-- Credit: @poyih (Claude Code, claude-opus-5-5). The `sum_eq_zero` / `if_neg` skeleton and the
-- `decide +kernel` certificate style follow the accepted proofs/OeisA157237.conjecture.lean.
-- For each listed n, every candidate N - (2^x + 11*2^y) with 0 < x, y and residue 1 mod 6 is
-- shown composite by an explicit small factor from a fixed list (or is below 2).

namespace OMA_A157237_R1_H2

theorem zero_of_cert (n : ℕ) (hn0 : n ≠ 0) (hX : 2 * n - 1 ≤ 2 ^ 17) (hY : 2 * n - 1 ≤ 11 * 2 ^ 14)
    (hc : ∀ x : Fin 17, ∀ y : Fin 14, 0 < x.1 → 0 < y.1 →
      (2 * n - 1 - (2 ^ x.1 + 11 * 2 ^ y.1)) % 6 = 1 →
      2 * n - 1 - (2 ^ x.1 + 11 * 2 ^ y.1) < 2 ∨
      ∃ f ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 47, 71, 83, 89, 109, 127, 151, 173, 241, 307] :
          List ℕ),
        1 < f ∧ f < 2 * n - 1 - (2 ^ x.1 + 11 * 2 ^ y.1) ∧
          (2 * n - 1 - (2 ^ x.1 + 11 * 2 ^ y.1)) % f = 0) :
    OeisA157237.a n = 0 := by
  unfold OeisA157237.a
  rw [if_neg hn0]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg ?_
  rintro ⟨l, p, m6⟩
  have ha : x < 17 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    (lt_of_lt_of_le (Nat.lt_of_add_right_lt l) hX)
  have hb : y < 14 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    (Nat.lt_of_mul_lt_mul_left (a := 11) (lt_of_lt_of_le (Nat.lt_of_add_left_lt l) hY))
  rcases hc ⟨x, ha⟩ ⟨y, hb⟩ (Finset.mem_Icc.1 hx).1 (Finset.mem_Icc.1 hy).1 m6 with
    h2 | ⟨f, -, f1, fm, hf⟩
  · exact absurd p.two_le (not_le.2 h2)
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hf) f1 fm p

end OMA_A157237_R1_H2

theorem OMA.solution : OMA.R_OeisA157237_conjecture_R1.H2 := by
  intro n hn h
  rcases h with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · interval_cases n <;>
      exact OMA_A157237_R1_H2.zero_of_cert _ (by norm_num) (by norm_num) (by norm_num)
        (by decide +kernel)
  all_goals
    exact OMA_A157237_R1_H2.zero_of_cert _ (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel)
