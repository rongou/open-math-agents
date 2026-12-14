import OMAReductions.R_oeis_a348319_R1_H2_R1_H3_R1

namespace OMA.Aux_a348319_H1

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: digs f (n / 10)

theorem digs_eq : ∀ f n, n < 10^f → digs f n = Nat.digits 10 n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [digs]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0; simp [digs]
    · have hlt : n / 10 < 10^f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at hn
        exact hn
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0)]
      simp [digs, h0, ih _ hlt]

theorem check : ∀ n, n < 61 → 10 < n → ∀ k, k < 21 → 5 ≤ k →
    digs 40 (n^k) ≠ (digs 40 (n^k)).reverse := by
  decide +kernel

end OMA.Aux_a348319_H1

theorem OMA.solution : OMA.R_oeis_a348319_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a348319_R1_H2_R1_H3_R1.H1
  intro n k h1 h2 h3 h4 hp
  unfold OMA.S_oeis_a348319.IsDecimalPalindrome at hp
  have hb : n^k < 10^40 := calc
    n^k ≤ 60^k := Nat.pow_le_pow_left h2 k
    _ ≤ 60^20 := Nat.pow_le_pow_right (by norm_num) h4
    _ < 10^40 := by norm_num
  rw [← OMA.Aux_a348319_H1.digs_eq 40 _ hb] at hp
  exact OMA.Aux_a348319_H1.check n (by omega) h1 k (by omega) h3 hp
