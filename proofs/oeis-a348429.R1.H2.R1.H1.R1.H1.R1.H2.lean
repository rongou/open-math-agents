import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H1_R1

namespace OMAAux348429

def dig : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: dig f (n / 10)

theorem dig_eq : ∀ f n : ℕ, n < 10 ^ f → dig f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have h0 : n = 0 := by rw [pow_zero] at hn; omega
    subst h0
    simp [dig]
  | succ f ih =>
    intro n hn
    by_cases h : n = 0
    · subst h
      simp [dig]
    · show (if n = 0 then [] else n % 10 :: dig f (n / 10)) = _
      rw [if_neg h, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h), ih]
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rw [pow_succ] at hn
      exact hn

def check : Bool :=
  (List.range 61).all fun m => (List.range 41).all fun k =>
    decide (m < 26) || decide (k < 21) || m % 10 == 0 ||
      (dig 80 (m ^ k)).reverse != dig 80 (m ^ k)

theorem check_true : check = true := by decide +kernel

end OMAAux348429

theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H1_R1.H2
  intro m k hm hm60 hk hk40 h10 hp
  have hm' : m ^ k < 10 ^ 80 :=
    calc m ^ k ≤ 60 ^ k := Nat.pow_le_pow_left hm60 k
      _ ≤ 60 ^ 40 := Nat.pow_le_pow_right (by norm_num) hk40
      _ < 10 ^ 80 := by norm_num
  unfold OMA.S_oeis_a348429.IsPalindrome at hp
  rw [← OMAAux348429.dig_eq 80 _ hm'] at hp
  have h := OMAAux348429.check_true
  simp only [OMAAux348429.check, List.all_eq_true, List.mem_range] at h
  have h2 := h m (by omega) k (by omega)
  first
    | simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    | simp at h2
  rcases h2 with ((h3|h3)|h3)|h3 <;> first | omega | exact absurd hp h3
