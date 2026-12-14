import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1

namespace OMA.Aux348429

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: digs f (n / 10)

theorem digs_eq : ∀ f n : ℕ, n < 10 ^ f → digs f n = Nat.digits 10 n
  | 0, n, h => by
    simp at h
    subst h
    simp [digs]
  | f+1, n, h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digs]
    · have h' : n / 10 < 10 ^ f := by
        rw [pow_succ] at h
        omega
      simp only [digs, if_neg (show n ≠ 0 by omega)]
      rw [Nat.digits_def' (by norm_num) hn, digs_eq f (n / 10) h']

def ok (m k : ℕ) : Bool := !decide ((digs 100 (m ^ k)).reverse = digs 100 (m ^ k))

theorem check : ((List.range 101).all fun m => (List.range 41).all fun k =>
    !decide (61 ≤ m ∧ 21 ≤ k ∧ m % 10 ≠ 0) || ok m k) = true := by
  decide +kernel

end OMA.Aux348429

theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1.H2
  intro m k hm hm100 hk hk40 h10 hpal
  unfold OMA.S_oeis_a348429.IsPalindrome at hpal
  have hlt : m ^ k < 10 ^ 100 := by
    calc m ^ k ≤ 100 ^ k := Nat.pow_le_pow_left hm100 k
      _ ≤ 100 ^ 40 := Nat.pow_le_pow_right (by norm_num) hk40
      _ < 10 ^ 100 := by norm_num
  rw [← OMA.Aux348429.digs_eq 100 _ hlt] at hpal
  have h := OMA.Aux348429.check
  rw [List.all_eq_true] at h
  have h1 := h m (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 k (List.mem_range.mpr (by omega))
  have hc : decide (61 ≤ m ∧ 21 ≤ k ∧ m % 10 ≠ 0) = true :=
    decide_eq_true ⟨by omega, hk, fun h => h10 (Nat.dvd_of_mod_eq_zero h)⟩
  rw [hc] at h2
  revert h2
  simp [OMA.Aux348429.ok, hpal]
