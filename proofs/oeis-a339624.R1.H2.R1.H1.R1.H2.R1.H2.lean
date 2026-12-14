import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1

namespace OMA_aux339624

def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, m => if m = 0 then [] else (m % 10) :: dg f (m / 10)

theorem dg_eq : ∀ f m, m < 10^f → dg f m = Nat.digits 10 m := by
  intro f
  induction f with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this; simp [dg]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [dg]
    · rw [dg, if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih]
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rw [pow_succ] at hm; exact hm

theorem check : ∀ n, n < 101 → 61 ≤ n → ∀ k, k < 41 → 21 ≤ k →
    (dg 100 (n^k)).reverse ≠ dg 100 (n^k) := by
  decide +kernel

end OMA_aux339624

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n k h1 h2 h3 h4 hp
  unfold OMA.S_oeis_a339624.Pal at hp
  have hb : n^k < 10^100 :=
    calc n^k ≤ 100^k := Nat.pow_le_pow_left h2 k
      _ ≤ 100^40 := Nat.pow_le_pow_right (by norm_num) h4
      _ < 10^100 := by norm_num
  rw [← OMA_aux339624.dg_eq 100 (n^k) hb] at hp
  exact OMA_aux339624.check n (by omega) (by omega) k (by omega) (by omega) hp
