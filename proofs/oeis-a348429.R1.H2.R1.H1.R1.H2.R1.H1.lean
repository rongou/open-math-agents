import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1

namespace OMA.Aux348429

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: digs f (n / 10)

theorem digs_eq : ∀ f n : ℕ, n ≤ f → digs f n = Nat.digits 10 n
  | 0, n, h => by
    have : n = 0 := by omega
    subst this
    simp [digs]
  | f+1, n, h => by
    by_cases hn : n = 0
    · subst hn
      simp [digs]
    · rw [Nat.digits_def' (by norm_num) (by omega)]
      show (if n = 0 then [] else n % 10 :: digs f (n / 10)) = _
      rw [if_neg hn, digs_eq f (n / 10) (by omega)]

def check : Bool :=
  (List.range' 61 40).all fun m => m % 10 == 0 ||
    (List.range' 5 16).all fun k =>
      (digs (m ^ k) (m ^ k)).reverse != digs (m ^ k) (m ^ k)

theorem check_eq : check = true := by decide +kernel

end OMA.Aux348429

theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m k hm hm100 hk hk20 h10 hp
  have hc := OMA.Aux348429.check_eq
  unfold OMA.Aux348429.check at hc
  rw [List.all_eq_true] at hc
  have h1 := hc m (by rw [List.mem_range'_1]; omega)
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h1
  rcases h1 with h | h
  · exact h10 (Nat.dvd_of_mod_eq_zero h)
  · have h2 := h k (by rw [List.mem_range'_1]; omega)
    unfold OMA.S_oeis_a348429.IsPalindrome at hp
    rw [OMA.Aux348429.digs_eq (m ^ k) (m ^ k) le_rfl] at h2
    simp [hp] at h2
