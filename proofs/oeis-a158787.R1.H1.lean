import OMAReductions.R_oeis_a158787_R1

-- Step oeis-a158787.R1.H1: hypothesis H1 of reduction oeis-a158787.R1
-- Credit: @MatEE404
-- H1 := every term of A076991 at a positive index is a positive integer.
-- Proof: the set defining each new term is nonempty (with s the sum of the two newest terms and
-- T = s + sum + 1, the number T*T - s is positive, larger than every earlier term, and completes
-- a square), so the new term lies in it and is positive; every list terms k has length k + 2.

namespace OMA.A158787H1

open OMA.S_oeis_a158787

lemma next_mem (l : List ℕ) :
    next l ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ IsSquare (l.getD 1 0 + l.getD 0 0 + m)} := by
  apply Nat.sInf_mem
  set s := l.getD 1 0 + l.getD 0 0
  set T := s + l.sum + 1
  have hT : T ≤ T * T := Nat.le_mul_self T
  refine ⟨T * T - s, ?_, ?_, ?_⟩
  · omega
  · intro hm
    have := List.le_sum_of_mem hm
    omega
  · exact ⟨T, by omega⟩

lemma terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => intro x hx; simp [terms] at hx; omega
  | succ k ih =>
    intro x hx
    simp only [terms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (next_mem _).1
    · exact ih x hx

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

end OMA.A158787H1

theorem OMA.solution : OMA.R_oeis_a158787_R1.H1 := by
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  unfold OMA.S_oeis_a158787.c
  rw [if_neg (by omega)]
  have hlen : n - 1 < (OMA.S_oeis_a158787.terms n).reverse.length := by
    rw [List.length_reverse, OMA.A158787H1.terms_length]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  exact OMA.A158787H1.terms_pos n _ (List.mem_reverse.mp (List.getElem_mem hlen))
