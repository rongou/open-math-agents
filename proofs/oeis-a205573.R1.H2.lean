import OMAReductions.R_oeis_a205573_R1
-- oeis-a205573.R1.H2
-- Credit: @moopmopper
-- Note: the whole problem already has a merged proof upstream (proofs/oeis-a205573.lean); the
-- three-term column recurrence B_mul_apply below has the same shape as lemma B_mul there.
-- Idea: B n is the adjacency matrix of the path 0 - 1 - ... - n with a loop at n. The column of
-- B n ^ k at the last index agrees with the half-line walk count fc k d = choose k ((k - d) / 2)
-- (d = distance to the looped end) whenever k + d is at most 2 n + 1; H1 is the case d = 0, and H2 follows with N = j.

namespace OMA.P_oeis_a205573_R1_H2

open OMA.S_oeis_a205573

/-- Walks of length k from distance d to the looped end of the infinite half-line. -/
def fc (k d : ℕ) : ℕ := if d ≤ k then Nat.choose k ((k - d) / 2) else 0

theorem fc_eq_zero {k d : ℕ} (h : k < d) : fc k d = 0 := by
  unfold fc
  rw [if_neg (by omega)]

theorem fc_succ_zero (k : ℕ) : fc (k + 1) 0 = fc k 0 + fc k 1 := by
  unfold fc
  rw [if_pos (Nat.zero_le (k + 1)), if_pos (Nat.zero_le k), Nat.sub_zero, Nat.sub_zero]
  obtain ⟨t, ht | ht⟩ : ∃ t, k = 2 * t ∨ k = 2 * t + 1 := ⟨k / 2, by omega⟩
  · subst ht
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      decide
    · rw [if_pos (by omega : 1 ≤ 2 * t)]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have e1 : (2 * (s + 1) + 1) / 2 = s + 1 := by omega
      have e2 : 2 * (s + 1) / 2 = s + 1 := by omega
      have e3 : (2 * (s + 1) - 1) / 2 = s := by omega
      rw [e1, e2, e3, Nat.choose_succ_succ']
      omega
  · subst ht
    rw [if_pos (by omega : 1 ≤ 2 * t + 1)]
    have e1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have e2 : (2 * t + 1) / 2 = t := by omega
    have e3 : (2 * t + 1 - 1) / 2 = t := by omega
    rw [e1, e2, e3, Nat.choose_succ_succ', Nat.choose_symm_half]

theorem fc_succ_succ (k d : ℕ) : fc (k + 1) (d + 1) = fc k d + fc k (d + 2) := by
  unfold fc
  by_cases h1 : d ≤ k
  · rw [if_pos (by omega : d + 1 ≤ k + 1), if_pos h1]
    have e1 : k + 1 - (d + 1) = k - d := by omega
    rw [e1]
    by_cases h2 : d + 2 ≤ k
    · rw [if_pos h2]
      obtain ⟨m, hm⟩ : ∃ m, (k - d) / 2 = m + 1 := ⟨(k - d) / 2 - 1, by omega⟩
      have e2 : (k - (d + 2)) / 2 = m := by omega
      rw [hm, e2, Nat.choose_succ_succ']
      omega
    · rw [if_neg h2]
      have e3 : (k - d) / 2 = 0 := by omega
      rw [e3, Nat.choose_zero_right, Nat.choose_zero_right, Nat.add_zero]
  · rw [if_neg (by omega : ¬ (d + 1 ≤ k + 1)), if_neg h1, if_neg (by omega : ¬ (d + 2 ≤ k)),
      Nat.add_zero]

/-- One step of the column recurrence: row p of B n has ones at p - 1, p + 1 and (if p = n) at p. -/
theorem B_mul_apply (n : ℕ) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) (p q : Fin (n + 1)) :
    (B n * X) p q =
      (if h : 0 < p.val then X ⟨p.val - 1, by have := p.isLt; omega⟩ q else 0) +
      (if h : p.val < n then X ⟨p.val + 1, by omega⟩ q else 0) +
      (if p.val = n then X p q else 0) := by
  have key : ∀ r : Fin (n + 1), B n p r * X r q =
      (if r.val + 1 = p.val then X r q else 0) + (if p.val + 1 = r.val then X r q else 0) +
      (if r.val = p.val ∧ p.val = n then X r q else 0) := by
    intro r
    show (if p.val + 1 = r.val ∨ r.val + 1 = p.val ∨ (p.val = n ∧ r.val = n) then 1 else 0) *
      X r q = _
    split_ifs <;> omega
  rw [Matrix.mul_apply]
  simp only [key, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases h : 0 < p.val
      · rw [dif_pos h, Fintype.sum_eq_single ⟨p.val - 1, by have := p.isLt; omega⟩]
        · exact if_pos (show p.val - 1 + 1 = p.val by omega)
        · intro x hx
          exact if_neg (show ¬ (x.val + 1 = p.val) from
            fun e => hx (Fin.ext (show x.val = p.val - 1 by omega)))
      · rw [dif_neg h]
        apply Finset.sum_eq_zero
        intro x _
        exact if_neg (show ¬ (x.val + 1 = p.val) by omega)
    · by_cases h : p.val < n
      · rw [dif_pos h, Fintype.sum_eq_single ⟨p.val + 1, by omega⟩]
        · exact if_pos (show p.val + 1 = p.val + 1 from rfl)
        · intro x hx
          exact if_neg (show ¬ (p.val + 1 = x.val) from
            fun e => hx (Fin.ext (show x.val = p.val + 1 by omega)))
      · rw [dif_neg h]
        apply Finset.sum_eq_zero
        intro x _
        have := x.isLt
        exact if_neg (show ¬ (p.val + 1 = x.val) by omega)
  · by_cases h : p.val = n
    · rw [if_pos h, Fintype.sum_eq_single p]
      · exact if_pos (show p.val = p.val ∧ p.val = n from ⟨rfl, h⟩)
      · intro x hx
        exact if_neg (show ¬ (x.val = p.val ∧ p.val = n) from fun e => hx (Fin.ext e.1))
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro x _
      exact if_neg (show ¬ (x.val = p.val ∧ p.val = n) from fun e => h e.2)

/-- The column of B n ^ k at the last index, at distance d = n - p from the loop, is fc k d
as long as k + d is at most 2 n + 1. -/
theorem col_eq (n : ℕ) : ∀ k : ℕ, ∀ p : Fin (n + 1), k + (n - p.val) ≤ 2 * n + 1 →
    (B n ^ k) p (Fin.last n) = fc k (n - p.val) := by
  intro k
  induction k with
  | zero =>
    intro p _
    have hp2 := p.isLt
    rw [pow_zero, Matrix.one_apply]
    by_cases h : p = Fin.last n
    · rw [if_pos h, h, Fin.val_last, Nat.sub_self]
      unfold fc
      rw [if_pos (Nat.le_refl 0), Nat.sub_self, Nat.zero_div, Nat.choose_zero_right]
    · rw [if_neg h]
      have hp : p.val ≠ n := fun e => h (Fin.ext (by rw [Fin.val_last]; exact e))
      rw [fc_eq_zero (show 0 < n - p.val by omega)]
  | succ k ih =>
    intro p hk
    have hp2 := p.isLt
    rw [pow_succ', B_mul_apply]
    by_cases h0 : 0 < p.val
    · have e1 : (B n ^ k) ⟨p.val - 1, by omega⟩ (Fin.last n) = fc k (n - (p.val - 1)) :=
        ih ⟨p.val - 1, by omega⟩ (show k + (n - (p.val - 1)) ≤ 2 * n + 1 by omega)
      by_cases hn : p.val = n
      · rw [dif_pos h0, dif_neg (by omega), if_pos hn, e1, ih p (by omega)]
        have ha1 : n - (p.val - 1) = 1 := by omega
        have ha2 : n - p.val = 0 := by omega
        rw [ha1, ha2]
        have h1 := fc_succ_zero k
        omega
      · have e3 : (B n ^ k) ⟨p.val + 1, by omega⟩ (Fin.last n) = fc k (n - (p.val + 1)) :=
          ih ⟨p.val + 1, by omega⟩ (show k + (n - (p.val + 1)) ≤ 2 * n + 1 by omega)
        rw [dif_pos h0, dif_pos (by omega), if_neg hn, e1, e3]
        obtain ⟨m, hm⟩ : ∃ m, n - p.val = m + 1 := ⟨n - p.val - 1, by omega⟩
        have ha1 : n - (p.val - 1) = m + 2 := by omega
        have ha2 : n - (p.val + 1) = m := by omega
        rw [ha1, ha2, hm]
        have h1 := fc_succ_succ k m
        omega
    · by_cases hn : p.val = n
      · rw [dif_neg h0, dif_neg (by omega), if_pos hn, ih p (by omega)]
        have ha : n - p.val = 0 := by omega
        rw [ha]
        have h1 := fc_succ_zero k
        have h2 := fc_eq_zero (show k < 1 by omega)
        omega
      · have e3 : (B n ^ k) ⟨p.val + 1, by omega⟩ (Fin.last n) = fc k (n - (p.val + 1)) :=
          ih ⟨p.val + 1, by omega⟩ (show k + (n - (p.val + 1)) ≤ 2 * n + 1 by omega)
        rw [dif_neg h0, dif_pos (by omega), if_neg hn, e3]
        obtain ⟨m, hm⟩ : ∃ m, n - p.val = m + 1 := ⟨n - p.val - 1, by omega⟩
        have ha2 : n - (p.val + 1) = m := by omega
        rw [ha2, hm]
        have h1 := fc_succ_succ k m
        have h2 := fc_eq_zero (show k < m + 2 by omega)
        omega

theorem H1_main (n j : ℕ) (hj : j ≤ 2 * n + 1) : M n j = Nat.choose j (j / 2) := by
  show (B n ^ j) (Fin.last n) (Fin.last n) = Nat.choose j (j / 2)
  rw [col_eq n j (Fin.last n) (show j + (n - n) ≤ 2 * n + 1 by omega), Fin.val_last,
    Nat.sub_self]
  unfold fc
  rw [if_pos (Nat.zero_le j), Nat.sub_zero]

end OMA.P_oeis_a205573_R1_H2

theorem OMA.solution : OMA.R_oeis_a205573_R1.H2 := by
  intro j
  exact ⟨j, fun n hn => OMA.P_oeis_a205573_R1_H2.H1_main n j (by omega)⟩
