import OMAReductions.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1

namespace OMA.A339624Aux

def dg : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, m => if m = 0 then [] else m % 10 :: dg f (m / 10)

theorem dg_eq : ∀ f m, m < 10^f → dg f m = Nat.digits 10 m := by
  intro f
  induction f with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    subst this
    simp [dg]
  | succ f ih =>
    intro m hm
    by_cases h0 : m = 0
    · subst h0; simp [dg]
    · have hlt : m / 10 < 10 ^ f := by
        rw [pow_succ] at hm; omega
      simp only [dg, h0, ↓reduceIte]
      rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih _ hlt]

theorem key : ∀ a < 40, ∀ b < 16,
    (dg 50 ((a+61)^(b+5))).reverse ≠ dg 50 ((a+61)^(b+5)) := by
  decide +kernel

end OMA.A339624Aux

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n k h1 h2 h3 h4 hp
  unfold OMA.S_oeis_a339624.Pal at hp
  have hb : n ^ k < 10 ^ 50 := by
    have e1 : n ^ k ≤ 100 ^ k := Nat.pow_le_pow_left h2 k
    have e2 : 100 ^ k ≤ 100 ^ 20 := Nat.pow_le_pow_right (by norm_num) h4
    have e3 : (100:ℕ) ^ 20 < 10 ^ 50 := by norm_num
    omega
  rw [← OMA.A339624Aux.dg_eq 50 (n ^ k) hb] at hp
  have := OMA.A339624Aux.key (n - 61) (by omega) (k - 5) (by omega)
  rw [show n - 61 + 61 = n by omega, show k - 5 + 5 = k by omega] at this
  exact this hp
