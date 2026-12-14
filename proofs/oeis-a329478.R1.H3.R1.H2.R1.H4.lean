import OMAReductions.R_oeis_a329478_R1_H3_R1_H2_R1

namespace OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4

open OMA.S_oeis_a329478

private def F (m k : ℕ) : ℤ :=
  (((m.choose k) ^ 2 * (m + k).choose k : ℕ) : ℤ)

private def P (n k : ℕ) : ℤ :=
  -11 * (n : ℤ) ^ 2 + 6 * (n : ℤ) * (k : ℤ) + (k : ℤ) ^ 2 - 37 * (n : ℤ) + 7 * (k : ℤ) - 30

private def G (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => P n (k + 1) * F (n + 1) k

private lemma choose_succ_mul_int (m k : ℕ) :
    ((k : ℤ) + 1) * ((m.choose (k + 1) : ℕ) : ℤ) =
      ((m : ℤ) - (k : ℤ)) * ((m.choose k : ℕ) : ℤ) := by
  by_cases h : k ≤ m
  · have hnat : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := by
      simpa [Nat.mul_comm] using Nat.choose_succ_right_eq m k
    have hz : (((m.choose (k + 1) * (k + 1) : ℕ) : ℤ)) = ((m.choose k * (m - k) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hnat
    push_cast [Nat.cast_sub h] at hz
    linarith
  · have h1 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : m.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private lemma choose_succ_left_mul_int (m k : ℕ) :
    ((m : ℤ) + 1 - (k : ℤ)) * (((m + 1).choose k : ℕ) : ℤ) =
      ((m : ℤ) + 1) * ((m.choose k : ℕ) : ℤ) := by
  by_cases h : k ≤ m
  · have hnat : (m + 1).choose k * (m + 1 - k) = m.choose k * (m + 1) :=
      (Nat.choose_mul_succ_eq m k).symm
    have hz : ((((m + 1).choose k * (m + 1 - k) : ℕ) : ℤ)) = ((m.choose k * (m + 1) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hnat
    push_cast [Nat.cast_sub (by omega : k ≤ m + 1)] at hz
    linarith
  · by_cases hEq : k = m + 1
    · subst hEq
      simp
    · have h1 : (m + 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : m.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h1, h2]

private lemma choose_add_one_mul_int (m k : ℕ) :
    ((k : ℤ) + 1) * (((m + 1).choose (k + 1) : ℕ) : ℤ) =
      ((m : ℤ) + 1) * ((m.choose k : ℕ) : ℤ) := by
  have hnat : (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m k).symm
  have hz : (((k + 1) * (m + 1).choose (k + 1) : ℕ) : ℤ) = ((m + 1) * m.choose k : ℕ) :=
    congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast at hz
  exact hz

private lemma F_n1_succ (n j : ℕ) :
    ((j : ℤ) + 1) ^ 3 * F (n + 1) (j + 1) =
      ((n : ℤ) + 1 - (j : ℤ)) ^ 2 * ((n : ℤ) + (j : ℤ) + 2) * F (n + 1) j := by
  have h1 := choose_succ_mul_int (n + 1) j
  have h2 := choose_add_one_mul_int (n + 1 + j) j
  simp only [F, Nat.cast_mul, Nat.cast_pow]
  rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega]
  push_cast at h1 h2 ⊢
  linear_combination
    (((j : ℤ) + 1) * (((n + 1).choose (j + 1) : ℕ) : ℤ) +
      ((n : ℤ) + 1 - (j : ℤ)) * (((n + 1).choose j : ℕ) : ℤ)) *
      (((j : ℤ) + 1) * (((n + 1 + j + 1).choose (j + 1) : ℕ) : ℤ)) * h1 +
    ((n : ℤ) + 1 - (j : ℤ)) ^ 2 * (((n + 1).choose j : ℕ) : ℤ) ^ 2 * h2

private lemma F_n2_succ (n j : ℕ) :
    ((j : ℤ) + 1) ^ 3 * F (n + 2) (j + 1) =
      ((n : ℤ) + 2) * ((n : ℤ) + (j : ℤ) + 3) * ((n : ℤ) + (j : ℤ) + 2) * F (n + 1) j := by
  have h1 := choose_add_one_mul_int (n + 1) j
  have h2 := choose_succ_left_mul_int (n + 1 + (j + 1)) (j + 1)
  have h3 := choose_add_one_mul_int (n + 1 + j) j
  have hmul : ((n : ℤ) + 2) * (((j : ℤ) + 1) ^ 3 * F (n + 2) (j + 1)) =
      ((n : ℤ) + 2) * (((n : ℤ) + 2) * ((n : ℤ) + (j : ℤ) + 3) * ((n : ℤ) + (j : ℤ) + 2) * F (n + 1) j) := by
    simp only [F, Nat.cast_mul, Nat.cast_pow]
    rw [show n + 2 + (j + 1) = (n + 1 + (j + 1)) + 1 by omega]
    rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega] at h2 ⊢
    push_cast at h1 h2 h3 ⊢
    have h2' : ((n : ℤ) + 2) * (((n + 1 + j + 1 + 1).choose (j + 1) : ℕ) : ℤ) =
        ((n : ℤ) + (j : ℤ) + 3) * (((n + 1 + j + 1).choose (j + 1) : ℕ) : ℤ) := by
      linarith
    have h23 : ((n : ℤ) + 2) * (((j : ℤ) + 1) * (((n + 1 + j + 1 + 1).choose (j + 1) : ℕ) : ℤ)) =
        ((n : ℤ) + (j : ℤ) + 3) * ((n : ℤ) + (j : ℤ) + 2) * (((n + 1 + j).choose j : ℕ) : ℤ) := by
      linear_combination ((j : ℤ) + 1) * h2' + ((n : ℤ) + (j : ℤ) + 3) * h3
    linear_combination
      ((n : ℤ) + 2) * (((j : ℤ) + 1) * (((n + 2).choose (j + 1) : ℕ) : ℤ) +
        ((n : ℤ) + 2) * (((n + 1).choose j : ℕ) : ℤ)) *
        (((j : ℤ) + 1) * (((n + 1 + j + 1 + 1).choose (j + 1) : ℕ) : ℤ)) * h1 +
      ((n : ℤ) + 2) ^ 2 * (((n + 1).choose j : ℕ) : ℤ) ^ 2 * h23
  exact mul_left_cancel₀ (by positivity : ((n : ℤ) + 2) ≠ 0) hmul

private lemma F_n0_succ (n j : ℕ) :
    ((j : ℤ) + 1) ^ 3 * (((n : ℤ) + 1) ^ 2 * F n (j + 1)) =
      ((n : ℤ) + 1) * ((n : ℤ) - (j : ℤ)) ^ 2 * ((n : ℤ) + 1 - (j : ℤ)) ^ 2 * F (n + 1) j := by
  have h1 := choose_succ_left_mul_int n (j + 1)
  have h2 := choose_succ_mul_int (n + 1) j
  have h12 : ((n : ℤ) + 1) * (((j : ℤ) + 1) * ((n.choose (j + 1) : ℕ) : ℤ)) =
      ((n : ℤ) - (j : ℤ)) * ((n : ℤ) + 1 - (j : ℤ)) * (((n + 1).choose j : ℕ) : ℤ) := by
    push_cast at h1 h2
    linear_combination -((j : ℤ) + 1) * h1 + ((n : ℤ) - (j : ℤ)) * h2
  have h3 := choose_succ_mul_int (n + 1 + j) j
  have h3' : ((j : ℤ) + 1) * (((n + (j + 1)).choose (j + 1) : ℕ) : ℤ) =
      ((n : ℤ) + 1) * (((n + 1 + j).choose j : ℕ) : ℤ) := by
    rw [show n + (j + 1) = n + 1 + j by omega]
    push_cast at h3
    linarith
  simp only [F, Nat.cast_mul, Nat.cast_pow]
  linear_combination
    (((n : ℤ) + 1) * (((j : ℤ) + 1) * ((n.choose (j + 1) : ℕ) : ℤ)) +
      ((n : ℤ) - (j : ℤ)) * ((n : ℤ) + 1 - (j : ℤ)) * (((n + 1).choose j : ℕ) : ℤ)) *
      (((j : ℤ) + 1) * (((n + (j + 1)).choose (j + 1) : ℕ) : ℤ)) * h12 +
    ((n : ℤ) - (j : ℤ)) ^ 2 * ((n : ℤ) + 1 - (j : ℤ)) ^ 2 * (((n + 1).choose j : ℕ) : ℤ) ^ 2 * h3'

private lemma zeilberger_step (n k : ℕ) :
    ((n : ℤ) + 2) ^ 2 * F (n + 2) k -
      (11 * (n : ℤ) ^ 2 + 33 * (n : ℤ) + 25) * F (n + 1) k -
      ((n : ℤ) + 1) ^ 2 * F n k =
    G n (k + 1) - G n k := by
  cases k with
  | zero =>
    simp [F, G, P]
    ring
  | succ j =>
    have hpos : ((j : ℤ) + 1) ^ 3 ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    have h2 := F_n2_succ n j
    have h1 := F_n1_succ n j
    have h0 := F_n0_succ n j
    simp only [G, P]
    push_cast
    linear_combination
      ((n : ℤ) + 2) ^ 2 * h2 -
      (11 * (n : ℤ) ^ 2 + 33 * (n : ℤ) + 25 +
        (-11 * (n : ℤ) ^ 2 + 6 * (n : ℤ) * ((j : ℤ) + 2) + ((j : ℤ) + 2) ^ 2 -
          37 * (n : ℤ) + 7 * ((j : ℤ) + 2) - 30)) * h1 -
      h0

private lemma beta_eq_sum_F (m k : ℕ) (hk : m ≤ k) :
    beta m = ∑ j ∈ Finset.range (k + 1), F m j := by
  unfold beta F
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  have hc : m.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [hc]

end OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_oeis_a329478_R1_H3_R1_H2_R1.H4 := by
  intro n
  have hsum :
      ∑ k ∈ Finset.range (n + 3),
        (((n : ℤ) + 2) ^ 2 * OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.F (n + 2) k -
          (11 * (n : ℤ) ^ 2 + 33 * (n : ℤ) + 25) * OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.F (n + 1) k -
          ((n : ℤ) + 1) ^ 2 * OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.F n k) =
      OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.G n (n + 3) -
        OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.G n 0 := by
    rw [Finset.sum_congr rfl (fun k _ => OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.zeilberger_step n k)]
    exact Finset.sum_range_sub (OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.G n) (n + 3)
  have hG0 : OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.G n 0 = 0 := rfl
  have hGtop : OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.G n (n + 3) = 0 := by
    simp [OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.G, OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.F]
  rw [hG0, hGtop, sub_zero] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.beta_eq_sum_F (n + 2) (n + 2) (by omega),
      ← OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.beta_eq_sum_F (n + 1) (n + 2) (by omega),
      ← OMA.Proof_oeis_a329478_R1_H3_R1_H2_R1_H4.beta_eq_sum_F n (n + 2) (by omega)] at hsum
  linarith
