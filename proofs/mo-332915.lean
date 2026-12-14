import OMAStatements.S_mo_332915

private lemma not_mem_cantorSet_mid {x : ℝ} (h1 : 1 / 3 < x) (h2 : x < 2 / 3) :
    x ∉ cantorSet := by
  intro hx
  rw [cantorSet_eq_union_halves] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have := cantorSet_subset_unitInterval hy
    linarith [this.2]
  · have := cantorSet_subset_unitInterval hy
    linarith [this.1]

private lemma length_Ioo_subset_cantorSet :
    ∀ (n : ℕ) (a b : ℝ), Set.Ioo a b ⊆ cantorSet → b - a ≤ (1 / 3 : ℝ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro a b hsub
    simp only [pow_zero]
    by_cases hab : a < b
    · have ha : 0 ≤ a := by
        by_contra hlt
        push Not at hlt
        have hlt_min : a < min b 0 := lt_min hab hlt
        have ht_mem : (a + min b 0) / 2 ∈ Set.Ioo a b :=
          ⟨by linarith, by linarith [min_le_left b 0]⟩
        have ht_cantor := cantorSet_subset_unitInterval (hsub ht_mem)
        linarith [ht_cantor.1, min_le_right b 0]
      have hb : b ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hmax_lt : max a 1 < b := max_lt hab hgt
        have ht_mem : (max a 1 + b) / 2 ∈ Set.Ioo a b :=
          ⟨by linarith [le_max_left a 1], by linarith⟩
        have ht_cantor := cantorSet_subset_unitInterval (hsub ht_mem)
        linarith [ht_cantor.2, le_max_right a 1]
      linarith
    · linarith
  | succ k ih =>
    intro a b hsub
    by_cases hab : a < b
    · have hcase : b ≤ 1 / 3 ∨ 2 / 3 ≤ a := by
        by_contra h
        push Not at h
        have hlt : max a (1 / 3) < min b (2 / 3) := by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          exact ⟨⟨hab, by linarith⟩, ⟨h.1, by norm_num⟩⟩
        have hm_ab : (max a (1 / 3) + min b (2 / 3)) / 2 ∈ Set.Ioo a b :=
          ⟨by linarith [le_max_left a (1 / 3)], by linarith [min_le_left b (2 / 3)]⟩
        have hm_mid1 : 1 / 3 < (max a (1 / 3) + min b (2 / 3)) / 2 := by
          linarith [le_max_right a (1 / 3)]
        have hm_mid2 : (max a (1 / 3) + min b (2 / 3)) / 2 < 2 / 3 := by
          linarith [min_le_right b (2 / 3)]
        exact not_mem_cantorSet_mid hm_mid1 hm_mid2 (hsub hm_ab)
      rcases hcase with hb | ha
      · have hsub' : Set.Ioo (3 * a) (3 * b) ⊆ cantorSet := by
          intro y hy
          have hy3 : y / 3 ∈ cantorSet := hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [cantorSet_eq_union_halves] at hy3
          rcases hy3 with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
          · have : y = z := by linarith
            rwa [this]
          · have hz0 := (cantorSet_subset_unitInterval hz).1
            linarith [hy.2]
        have hlen := ih (3 * a) (3 * b) hsub'
        rw [pow_succ']
        linarith
      · have hsub' : Set.Ioo (3 * a - 2) (3 * b - 2) ⊆ cantorSet := by
          intro y hy
          have hy3 : (2 + y) / 3 ∈ cantorSet := hsub ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [cantorSet_eq_union_halves] at hy3
          rcases hy3 with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
          · have hz1 := (cantorSet_subset_unitInterval hz).2
            linarith [hy.1]
          · have : y = z := by linarith
            rwa [this]
        have hlen := ih (3 * a - 2) (3 * b - 2) hsub'
        rw [pow_succ']
        linarith
    · have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (k + 1) := by positivity
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_332915.main := by
  have hint : interior cantorSet = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    have hsub : Set.Ioo (x - ε) (x + ε) ⊆ cantorSet := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ε))
    have hpow : (n : ℝ) ≤ (3 : ℝ) ^ n := by
      have hlt_pow : ∀ k : ℕ, k < 3 ^ k := by
        intro k
        induction k with
        | zero => norm_num
        | succ m ihm =>
          have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
          rw [pow_succ']
          omega
      exact_mod_cast (hlt_pow n).le
    have hlen := length_Ioo_subset_cantorSet n (x - ε) (x + ε) hsub
    have hgt : (1 / 3 : ℝ) ^ n < 2 * ε := by
      rw [one_div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ n)]
      have h1 : 1 < (n : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hn
      nlinarith
    linarith
  have hdense_real : Dense cantorSetᶜ := by
    rw [dense_iff_closure_eq, closure_compl, hint, Set.compl_empty]
  have hclosed_C : IsClosed (Complex.ofReal '' cantorSet) :=
    (isCompact_cantorSet.image Complex.continuous_ofReal).isClosed
  have hdense_C : Dense (Complex.ofReal '' cantorSet)ᶜ := by
    rw [Metric.dense_iff]
    intro z ε hε
    by_cases hzim : z.im = 0
    · refine ⟨z + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z + (ε / 2 : ℝ) * Complex.I - z = (ε / 2 : ℝ) * Complex.I := by ring
        rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
      · intro hmem
        rcases hmem with ⟨r, _, hr⟩
        have him := congrArg Complex.im hr
        simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, hzim, zero_add] at him
        linarith
    · refine ⟨z, Metric.mem_ball_self hε, ?_⟩
      rintro ⟨r, _, hr⟩
      have him := congrArg Complex.im hr
      simp only [Complex.ofReal_im] at him
      exact hzim him.symm
  exact ⟨⟨isClosed_cantorSet, hint⟩, ⟨isClosed_cantorSet.isOpen_compl, hdense_real⟩,
    ⟨hclosed_C.isOpen_compl, hdense_C⟩⟩
