import OMAReductions.R_oeis_a085331_R1

/-! oeis-a085331.R1.H1: for j = k + 1, 2(10^j - 4) has digits 2, 9 (k times), 1 (least significant
first), so its reversal 1, 9 (k times), 2 reads 3·10^j - 9. -/

namespace OMA.P_oeis_a085331_R1_H1

theorem rep9 (k : ℕ) : Nat.ofDigits 10 (List.replicate k 9) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

end OMA.P_oeis_a085331_R1_H1

open OMA.P_oeis_a085331_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a085331_R1.H1 := by
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hR := rep9 k
  have hL : Nat.ofDigits 10 (2 :: (List.replicate k 9 ++ [1])) = 2 * (10 ^ (k + 1) - 4) := by
    rw [Nat.ofDigits_cons, Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton,
      pow_succ]
    omega
  have hD : Nat.digits 10 (2 * (10 ^ (k + 1) - 4)) = 2 :: (List.replicate k 9 ++ [1]) := by
    rw [← hL]
    refine Nat.digits_ofDigits _ (by norm_num) _ ?_ ?_
    · intro l hl
      simp at hl
      omega
    · intro h
      simp
  rw [hD]
  simp only [List.reverse_cons, List.reverse_append, List.reverse_replicate, List.reverse_nil,
    List.nil_append, List.singleton_append]
  rw [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_singleton]
  simp only [List.length_cons, List.length_replicate]
  rw [pow_succ]
  omega
