import OMAStatements.S_arxiv_2307_00545
open Finset Nat

/-!
Proof of Proposition 3.1 of arXiv 2307.00545 (Nikolov, Savov), following the source: by the
renewal equation every `u_n` is a sub-convex combination of earlier terms, and for `n > k` (for
the minimum, `n ≥ k`, where the term `u_0 = 1` may enter) a convex combination of `k` earlier
terms of index at least one, so strong induction confines the extrema to the first indices.
-/

namespace OMA.RenewalMinMax

open Finset

theorem psum_le {k : ℕ} {p : ℕ → ℝ} (hp : ∀ l, 0 ≤ p l) (hsum : ∑ l ∈ Icc 1 k, p l = 1)
    (hsupp : ∀ l, k < l → p l = 0) (n : ℕ) : ∑ l ∈ Icc 1 n, p l ≤ 1 := by
  calc ∑ l ∈ Icc 1 n, p l = ∑ l ∈ (Icc 1 n).filter (· ≤ k), p l := by
        refine (sum_filter_of_ne ?_).symm
        intro l _ hl
        by_contra h
        exact hl (hsupp l (by omega))
    _ ≤ ∑ l ∈ Icc 1 k, p l := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun l _ _ => hp l)
        intro l hl
        simp only [mem_filter, mem_Icc] at hl ⊢
        omega
    _ = 1 := hsum

theorem sum_to_k {k n : ℕ} (hn : k ≤ n) {p : ℕ → ℝ} (hsupp : ∀ l, k < l → p l = 0)
    (g : ℕ → ℝ) : ∑ l ∈ Icc 1 n, p l * g l = ∑ l ∈ Icc 1 k, p l * g l := by
  refine (sum_subset (Finset.Icc_subset_Icc le_rfl hn) ?_).symm
  intro l hl hl'
  simp only [mem_Icc, not_and, not_le] at hl hl'
  rw [hsupp l (hl' hl.1), zero_mul]

theorem solution_aux (k : ℕ) (hk : 1 ≤ k) (p : ℕ → ℝ) (hp : ∀ l, 0 ≤ p l)
    (hsum : ∑ l ∈ Icc 1 k, p l = 1) (hsupp : ∀ l, k < l → p l = 0) (u : ℕ → ℝ)
    (hu0 : u 0 = 1) (hu : ∀ n, 1 ≤ n → u n = ∑ l ∈ Icc 1 n, p l * u (n - l)) :
    (∀ n, 1 ≤ n → 0 ≤ u n ∧ u n ≤ 1) ∧
      (∃ l ∈ Icc 1 k, ∀ n, 1 ≤ n → u n ≤ u l) ∧
      (2 ≤ k → ∃ l ∈ Icc 1 (k - 1), ∀ n, 1 ≤ n → u l ≤ u n) ∧
      ((∃ n, 1 ≤ n ∧ u n = 1) ↔ ∃ j ∈ Icc 1 k, p j = 1) ∧
      ((∃ n, 1 ≤ n ∧ u n = 0) ↔ p 1 = 0) := by
  -- bounds `0 ≤ u n ≤ 1`
  have hb : ∀ n, 0 ≤ u n ∧ u n ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hu0]; norm_num
      rw [hu n hn]
      have hl : ∀ l ∈ Icc 1 n, 0 ≤ u (n - l) ∧ u (n - l) ≤ 1 := by
        intro l hl
        simp only [mem_Icc] at hl
        exact ih _ (by omega)
      constructor
      · exact sum_nonneg fun l hl' => mul_nonneg (hp l) (hl l hl').1
      · calc ∑ l ∈ Icc 1 n, p l * u (n - l) ≤ ∑ l ∈ Icc 1 n, p l :=
              sum_le_sum fun l hl' => mul_le_of_le_one_right (hp l) (hl l hl').2
          _ ≤ 1 := psum_le hp hsum hsupp n
  refine ⟨fun n _ => hb n, ?_, ?_, ?_, ?_⟩
  · -- the maximum
    obtain ⟨l0, hl0, hmax⟩ := exists_max_image (Icc 1 k) u
      ⟨1, by simp only [mem_Icc]; omega⟩
    refine ⟨l0, hl0, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases le_or_gt n k with hnk | hnk
      · exact hmax n (by simp only [mem_Icc]; omega)
      rw [hu n hn, sum_to_k hnk.le hsupp]
      calc ∑ l ∈ Icc 1 k, p l * u (n - l) ≤ ∑ l ∈ Icc 1 k, p l * u l0 := by
            refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hp l)
            simp only [mem_Icc] at hl
            exact ih _ (by omega) (by omega)
        _ = u l0 := by rw [← sum_mul, hsum, one_mul]
  · -- the minimum
    intro hk2
    obtain ⟨l1, hl1, hmin⟩ := exists_min_image (Icc 1 (k - 1)) u
      ⟨1, by simp only [mem_Icc]; omega⟩
    refine ⟨l1, hl1, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases le_or_gt n (k - 1) with hnk | hnk
      · exact hmin n (by simp only [mem_Icc]; omega)
      rw [hu n hn, sum_to_k (by omega) hsupp]
      calc u l1 = ∑ l ∈ Icc 1 k, p l * u l1 := by rw [← sum_mul, hsum, one_mul]
        _ ≤ ∑ l ∈ Icc 1 k, p l * u (n - l) := by
            refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (hp l)
            simp only [mem_Icc] at hl
            rcases Nat.eq_zero_or_pos (n - l) with h0 | h0
            · rw [h0, hu0]; exact (hb l1).2
            · exact ih _ (by omega) h0
  · -- `M_k = 1` exactly when some `p_j = 1`
    constructor
    · intro h
      classical
      let n := Nat.find h
      have hn : 1 ≤ n ∧ u n = 1 := Nat.find_spec h
      have hlt : ∀ m, m < n → ¬ (1 ≤ m ∧ u m = 1) := fun m hm => Nat.find_min h hm
      have hzero : ∑ l ∈ Icc 1 n, p l * (1 - u (n - l)) = 0 := by
        apply le_antisymm
        · have e : ∑ l ∈ Icc 1 n, p l * (1 - u (n - l)) =
              ∑ l ∈ Icc 1 n, p l - ∑ l ∈ Icc 1 n, p l * u (n - l) := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun l _ => by ring
          rw [e, ← hu n hn.1, hn.2]
          linarith [psum_le hp hsum hsupp n]
        · exact sum_nonneg fun l _ => mul_nonneg (hp l) (by linarith [(hb (n - l)).2])
      rw [sum_eq_zero_iff_of_nonneg
        (fun l _ => mul_nonneg (hp l) (by linarith [(hb (n - l)).2]))] at hzero
      have hpl : ∀ l ∈ Icc 1 n, l ≠ n → p l = 0 := by
        intro l hl hne
        have h1 := hzero l hl
        simp only [mem_Icc] at hl
        have hne1 : u (n - l) ≠ 1 := fun h' => hlt (n - l) (by omega) ⟨by omega, h'⟩
        have hpos : 0 < 1 - u (n - l) := by
          have := (hb (n - l)).2
          have : u (n - l) < 1 := lt_of_le_of_ne this hne1
          linarith
        rcases mul_eq_zero.1 h1 with h | h
        · exact h
        · linarith
      have hun : u n = p n := by
        rw [hu n hn.1, sum_eq_single n]
        · rw [Nat.sub_self, hu0, mul_one]
        · intro l hl hne; rw [hpl l hl hne, zero_mul]
        · intro h'; exact absurd (by simp only [mem_Icc]; omega) h'
      have hpn : p n = 1 := by rw [← hun, hn.2]
      refine ⟨n, ?_, hpn⟩
      simp only [mem_Icc]
      refine ⟨hn.1, ?_⟩
      by_contra hnk
      rw [hsupp n (by omega)] at hpn
      norm_num at hpn
    · rintro ⟨j, hj, hpj⟩
      have hrest : ∑ l ∈ (Icc 1 k).erase j, p l = 0 := by
        have := add_sum_erase (Icc 1 k) p hj
        rw [hsum, hpj] at this
        linarith
      rw [sum_eq_zero_iff_of_nonneg (fun l _ => hp l)] at hrest
      simp only [mem_Icc] at hj
      refine ⟨j, hj.1, ?_⟩
      rw [hu j hj.1, sum_eq_single j]
      · rw [Nat.sub_self, hu0, mul_one, hpj]
      · intro l hl hne
        simp only [mem_Icc] at hl
        rw [hrest l (mem_erase.2 ⟨hne, by simp only [mem_Icc]; omega⟩), zero_mul]
      · intro h'; exact absurd (by simp only [mem_Icc]; omega) h'
  · -- `m_k = 0` exactly when `p_1 = 0`
    constructor
    · rintro ⟨n, hn, hun⟩
      by_contra hp1
      have hpos : 0 < p 1 := lt_of_le_of_ne (hp 1) (Ne.symm hp1)
      have hall : ∀ m, 0 < u m := by
        intro m
        induction m with
        | zero => rw [hu0]; norm_num
        | succ m ih =>
          rw [hu (m + 1) (by omega)]
          have h1 : (1 : ℕ) ∈ Icc 1 (m + 1) := by simp only [mem_Icc]; omega
          have := single_le_sum (f := fun l => p l * u (m + 1 - l))
            (fun l hl => by
              simp only [mem_Icc] at hl
              exact mul_nonneg (hp l) (hb _).1) h1
          simp only [Nat.add_sub_cancel] at this
          exact lt_of_lt_of_le (mul_pos hpos ih) this
      exact (hall n).ne' hun
    · intro hp1
      refine ⟨1, le_rfl, ?_⟩
      rw [hu 1 le_rfl]
      simp [hp1]

end OMA.RenewalMinMax

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00545.main :=
  fun k hk p hp hsum hsupp u hu0 hu =>
    OMA.RenewalMinMax.solution_aux k hk p hp hsum hsupp u hu0 hu
