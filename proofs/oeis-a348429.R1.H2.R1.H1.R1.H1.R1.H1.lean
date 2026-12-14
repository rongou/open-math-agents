import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H1_R1

namespace OMA.Aux348429

def dig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: dig f (n / 10)

theorem dig_eq : ∀ f n, n < 10 ^ f → dig f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by rw [pow_zero] at hn; omega
    subst this; simp [dig]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [dig]
    · have h1 : n / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at hn; exact hn
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]
      simp only [dig]
      rw [if_neg h0, ih _ h1]

end OMA.Aux348429

theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m k hm hm60 hk hk20 h10
  unfold OMA.S_oeis_a348429.IsPalindrome
  have hlt : m ^ k < 10 ^ 40 := by
    calc m ^ k ≤ 60 ^ k := Nat.pow_le_pow_left hm60 k
      _ ≤ 60 ^ 20 := Nat.pow_le_pow_right (by norm_num) hk20
      _ < 10 ^ 40 := by norm_num
  rw [← OMA.Aux348429.dig_eq 40 _ hlt]
  clear hlt
  interval_cases m <;> interval_cases k <;> first | omega | decide +kernel
