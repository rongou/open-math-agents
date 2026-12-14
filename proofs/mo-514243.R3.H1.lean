import OMAReductions.R_mo_514243_R3

/-!
# mo-514243, reduction R3, step H1

Credit: @bigdegenenergy (reduction and proof of this step); problem by @petepp2
(MathOverflow 514243).

If `b = 0` the line is parallel to the rows. Row `n + 1` lies entirely on one side. Its sum is
`2^(n+1) - 2`, which exceeds the total of all earlier rows, `2^(n+1) - 2n - 2`.
-/

namespace OMA.R_mo_514243_R3

lemma rowchoose_aux (r : ℕ) (hr : 2 ≤ r) :
    ∑ k ∈ Finset.Ico 1 r, r.choose k = 2 ^ r - 2 := by
  have h := Nat.sum_range_choose r
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.sum_Ico_succ_top (by omega)] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, zero_add] at h
  omega

lemma cellsum_aux (n : ℕ) (F : ℕ → ℕ) :
    ∑ q ∈ OMA.S_mo_514243.cells n, F q.1 * q.1.choose q.2 =
      ∑ r ∈ Finset.Icc 2 (n + 1), F r * (2 ^ r - 2) := by
  unfold OMA.S_mo_514243.cells
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_Icc] at hr
  have h1 : ∑ k ∈ Finset.range (n + 1),
      (if 1 ≤ (r, k).2 ∧ (r, k).2 < (r, k).1 then F (r, k).1 * (r, k).1.choose (r, k).2 else 0)
      = ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ k < r), F r * r.choose k := by
    rw [Finset.sum_filter]
  rw [h1]
  have h2 : (Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ k < r) = Finset.Ico 1 r := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h2, ← Finset.mul_sum, rowchoose_aux r hr.1]

lemma prefix_aux (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Icc 2 m, (2 ^ r - 2) + 2 * m + 2 = 2 ^ (m + 1) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h2 : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    omega

end OMA.R_mo_514243_R3

theorem OMA.solution : OMA.R_mo_514243_R3.H1 := by
  intro n hn a b c hb hl heq
  subst hb
  have hX : ∑ q ∈ OMA.S_mo_514243.cells n, (if q.1 = n + 1 then q.1.choose q.2 else 0)
      = 2 ^ (n + 1) - 2 := by
    have h := OMA.R_mo_514243_R3.cellsum_aux n (fun r => if r = n + 1 then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h, Finset.sum_Icc_succ_top (by omega), Finset.sum_eq_zero]
    · simp
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [if_neg (by omega)]
  have hY : ∑ q ∈ OMA.S_mo_514243.cells n, (if q.1 = n + 1 then 0 else q.1.choose q.2)
      = ∑ r ∈ Finset.Icc 2 n, (2 ^ r - 2) := by
    have h := OMA.R_mo_514243_R3.cellsum_aux n (fun r => if r = n + 1 then 0 else 1)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h, Finset.sum_Icc_succ_top (by omega)]
    simp only [if_true, add_zero]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [if_neg (by omega)]
  have hp := OMA.R_mo_514243_R3.prefix_aux n hn
  have hq0 : ((n + 1, 1) : ℕ × ℕ) ∈ OMA.S_mo_514243.cells n := by
    unfold OMA.S_mo_514243.cells
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    omega
  have hne := hl _ hq0
  simp only [zero_mul, add_zero] at hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hA : ∑ q ∈ OMA.S_mo_514243.cells n, (if q.1 = n + 1 then q.1.choose q.2 else 0) ≤
        ∑ q ∈ OMA.S_mo_514243.cells n,
          (if a * q.1 + 0 * q.2 < c then q.1.choose q.2 else 0) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases h : q.1 = n + 1
      · have : a * (q.1 : ℝ) + 0 * (q.2 : ℝ) < c := by
          rw [h]; push_cast; simpa using hlt
        rw [if_pos h, if_pos this]
      · rw [if_neg h]; exact Nat.zero_le _
    have hB : ∑ q ∈ OMA.S_mo_514243.cells n,
          (if c < a * q.1 + 0 * q.2 then q.1.choose q.2 else 0) ≤
        ∑ q ∈ OMA.S_mo_514243.cells n, (if q.1 = n + 1 then 0 else q.1.choose q.2) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases h : q.1 = n + 1
      · have : ¬ (c < a * (q.1 : ℝ) + 0 * (q.2 : ℝ)) := by
          rw [h]; push_cast; simpa using hlt.le
        rw [if_neg this, if_pos h]
      · rw [if_neg h]; split_ifs <;> simp
    omega
  · have hB : ∑ q ∈ OMA.S_mo_514243.cells n, (if q.1 = n + 1 then q.1.choose q.2 else 0) ≤
        ∑ q ∈ OMA.S_mo_514243.cells n,
          (if c < a * q.1 + 0 * q.2 then q.1.choose q.2 else 0) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases h : q.1 = n + 1
      · have : c < a * (q.1 : ℝ) + 0 * (q.2 : ℝ) := by
          rw [h]; push_cast; simpa using hgt
        rw [if_pos h, if_pos this]
      · rw [if_neg h]; exact Nat.zero_le _
    have hA : ∑ q ∈ OMA.S_mo_514243.cells n,
          (if a * q.1 + 0 * q.2 < c then q.1.choose q.2 else 0) ≤
        ∑ q ∈ OMA.S_mo_514243.cells n, (if q.1 = n + 1 then 0 else q.1.choose q.2) := by
      apply Finset.sum_le_sum
      intro q hq
      by_cases h : q.1 = n + 1
      · have : ¬ (a * (q.1 : ℝ) + 0 * (q.2 : ℝ) < c) := by
          rw [h]; push_cast; simpa using hgt.le
        rw [if_neg this, if_pos h]
      · rw [if_neg h]; split_ifs <;> simp
    omega
