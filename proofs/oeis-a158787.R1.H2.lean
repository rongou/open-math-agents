import OMAReductions.R_oeis_a158787_R1

-- Step oeis-a158787.R1.H2: hypothesis H2 of reduction oeis-a158787.R1
-- Credit: @MatEE404
-- H2 := no positive integer occurs at two different positive indices of A076991.
-- Proof: each new term is chosen outside the earlier terms (its defining set is nonempty: with s
-- the sum of the two newest terms and T = s + sum + 1, T*T - s qualifies), so every list terms k
-- has no duplicates. Reversed, terms j is a prefix of terms k for j <= k, so c n and c m are two
-- entries of one duplicate-free list, at positions n - 1 and m - 1.

namespace OMA.A158787H2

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

lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    simp only [terms]
    exact List.nodup_cons.mpr ⟨(next_mem _).2.1, ih⟩

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => simp [terms]
  | succ k ih => simp [terms, ih]

lemma terms_prefix (j k : ℕ) (h : j ≤ k) : (terms j).reverse <+: (terms k).reverse := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact List.prefix_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · refine (ih (by omega)).trans ?_
      simp only [terms, List.reverse_cons]
      exact List.prefix_append _ _
    · have : j = k + 1 := by omega
      subst this
      exact List.prefix_refl _

lemma c_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (hi : n - 1 < (terms N).reverse.length) :
    c n = (terms N).reverse[n - 1] := by
  unfold c
  rw [if_neg (by omega)]
  have hlen : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, terms_length]; omega
  rw [List.getD_eq_getElem _ _ hlen]
  exact (terms_prefix n N hN).getElem hlen

end OMA.A158787H2

theorem OMA.solution : OMA.R_oeis_a158787_R1.H2 := by
  intro n hn m hm hc
  simp only [Set.mem_setOf_eq] at hn hm
  have hnl : n - 1 < (OMA.S_oeis_a158787.terms (max n m)).reverse.length := by
    rw [List.length_reverse, OMA.A158787H2.terms_length]; omega
  have hml : m - 1 < (OMA.S_oeis_a158787.terms (max n m)).reverse.length := by
    rw [List.length_reverse, OMA.A158787H2.terms_length]; omega
  rw [OMA.A158787H2.c_eq n (max n m) hn (le_max_left _ _) hnl,
    OMA.A158787H2.c_eq m (max n m) hm (le_max_right _ _) hml] at hc
  have hnd := List.nodup_reverse.mpr (OMA.A158787H2.terms_nodup (max n m))
  have := (hnd.getElem_inj_iff).mp hc
  omega
