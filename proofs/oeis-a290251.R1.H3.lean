import OMAReductions.R_oeis_a290251_R1

-- Step oeis-a290251.R1.H3: projection of the merged root proof proofs/oeis-a290251.lean,
-- copied verbatim below (credit to its authors as stated in its header), with its final
-- theorem renamed from OMA.solution to OMA.rootSolution_oeis_a290251.
open OMA.S_oeis_a290251

namespace A290251Proof

/-- Number of 1's in the binary expansion. -/
def q0 (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

/-- Number of 0's in the binary expansion. -/
def q1 (n : ℕ) : ℕ := (Nat.digits 2 n).count 0

lemma q2 : q0 0 = 0 := by decide

lemma q3 (i : ℕ) : q0 i = i % 2 + q0 (i / 2) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [q0]
  · unfold q0
    rw [Nat.digits_def' (by norm_num) hi, List.count_cons]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

lemma q4 {n : ℕ} (hn : 0 < n) :
    q1 n = (if n % 2 = 0 then 1 else 0) + q1 (n / 2) := by
  unfold q1
  rw [Nat.digits_def' (by norm_num) hn, List.count_cons]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

lemma q5 : q1 1 = 0 := by decide

/-- In 2^m + i with i < 2^m, the 0's of the top m digits are the non-1's of i. -/
lemma q6 (m : ℕ) : ∀ i, i < 2 ^ m → q1 (2 ^ m + i) + q0 i = m := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp [q5, q2]
  | succ m ih =>
    intro i hi
    have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hi ⊢
    set P := 2 ^ m with hPdef
    have hn : 0 < 2 * P + i := by omega
    rw [q4 hn, q3 i]
    have e1 : (2 * P + i) % 2 = i % 2 := by omega
    have e2 : (2 * P + i) / 2 = P + i / 2 := by omega
    rw [e1, e2]
    have := ih (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] <;> omega

/-- Complement of i within m bits. -/
lemma q7 (m : ℕ) : ∀ i, i < 2 ^ m → q0 (2 ^ m - 1 - i) + q0 i = m := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by simpa using hi
    simp [q2]
  | succ m ih =>
    intro i hi
    have hP : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    rw [h2] at hi ⊢
    set P := 2 ^ m with hPdef
    rw [q3 (2 * P - 1 - i), q3 i]
    have e1 : (2 * P - 1 - i) / 2 = P - 1 - i / 2 := by omega
    rw [e1]
    have := ih (i / 2) (by omega)
    have e2 : (2 * P - 1 - i) % 2 + i % 2 = 1 := by omega
    omega

lemma q8 {n : ℕ} (hn : 0 < n) : a n = 1 + q1 n := by
  unfold a q1; rw [if_neg (by omega)]

lemma q9 (m i : ℕ) (hi : i < 2 ^ m) : a (2 ^ m + i) + q0 i = 1 + m := by
  rw [q8 (by have := Nat.one_le_two_pow (n := m); omega)]
  have := q6 m i hi
  omega

lemma q10 (n : ℕ) : rowLen n = 2 ^ (n - 1) := by
  unfold rowLen; split_ifs with h <;> simp [h]

lemma q11 (n k : ℕ) (hn : 0 < n) (hk : 1 ≤ k) : T n k = a (2 ^ (n - 1) + (k - 1)) := by
  unfold T rowStart
  rw [if_neg (by omega), Nat.add_sub_assoc hk]

lemma q12 (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ rowLen n) : T (n + 1) k = T n k + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 1 := by rw [q10] at hkn; simp at hkn; omega
    subst this
    unfold T rowStart
    simp [q8, q5]
    simp [a]
  · rw [q10] at hkn
    rw [q11 (n + 1) k (by omega) hk, q11 n k hn hk]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hkn ⊢
    have hi : k - 1 < 2 ^ m := by omega
    have h1 := q9 m (k - 1) hi
    have h2 := q9 (m + 1) (k - 1) (by rw [pow_succ]; omega)
    omega

lemma q13 (k : ℕ) : k ≤ rowLen (firstRow k) := by
  apply Nat.sInf_mem (s := {n : ℕ | k ≤ rowLen n})
  refine ⟨k + 1, ?_⟩
  show k ≤ rowLen (k + 1)
  rw [q10, Nat.add_sub_cancel]
  exact (Nat.lt_two_pow_self).le

lemma q14 (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    T (firstRow k + m) k = T (firstRow k) k + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmem : k ≤ rowLen (firstRow k + m) := by
      have := q13 k
      rw [q10] at this ⊢
      exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← Nat.add_assoc, q12 _ _ hk hmem, ih]
    ring

lemma q15 (j : ℕ) (hj : 1 ≤ j) : firstRow (2 ^ j) = j + 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    show 2 ^ j ≤ rowLen (j + 1)
    rw [q10, Nat.add_sub_cancel]
  · apply le_csInf ⟨j + 1, by show 2 ^ j ≤ rowLen (j + 1); rw [q10, Nat.add_sub_cancel]⟩
    intro n hn
    have hn' : 2 ^ j ≤ 2 ^ (n - 1) := by rw [← q10]; exact hn
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hn'
    omega

end A290251Proof

open A290251Proof

theorem OMA.rootSolution_oeis_a290251 : type_of% @OMA.S_oeis_a290251.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro k hk ⟨j, rfl⟩ m
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at hk
      · exact h
    rw [q14 _ Nat.one_le_two_pow, q15 j hj,
      q11 (j + 1) (2 ^ j) (by omega) Nat.one_le_two_pow, Nat.add_sub_cancel]
    have hlt : 2 ^ j - 1 < 2 ^ j := by have := Nat.one_le_two_pow (n := j); omega
    have h1 := q9 j (2 ^ j - 1) hlt
    have h2 := q7 j 0 (Nat.two_pow_pos j)
    rw [Nat.sub_zero, q2] at h2
    omega
  · intro k hk m
    exact q14 k hk m
  · intro n hn k hk hkn
    rw [q11 n k hn hk]
    unfold b
    have hi : k - 1 < 2 ^ (n - 1) := by omega
    have h1 := q9 (n - 1) (k - 1) hi
    have h2 := q7 (n - 1) (k - 1) hi
    have e : 2 ^ (n - 1) - k + 1 - 1 = 2 ^ (n - 1) - 1 - (k - 1) := by omega
    rw [e]
    unfold q0 at h1 h2
    omega
-- oma: re-armed for check-proof (#171500) 1796161196

theorem OMA.solution : OMA.R_oeis_a290251_R1.H3 :=
  OMA.rootSolution_oeis_a290251.2.2
