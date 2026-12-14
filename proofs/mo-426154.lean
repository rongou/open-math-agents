import OMAStatements.S_mo_426154

private lemma poly_sq_ne_mul_add_const {c : ℂ} (hc : c ≠ 0) :
    ∀ n : ℕ, ∀ a₀ a₁ : Polynomial ℂ,
      a₀ ≠ 0 → a₀.natDegree ≤ n →
      a₁ ^ 2 ≠ a₀ ^ 2 * (Polynomial.X ^ 2 + Polynomial.C c) := by
  intro n
  induction n with
  | zero =>
    intro a₀ a₁ ha₀ hdeg heq
    have hdeg1 : (a₁ ^ 2).natDegree = 2 * a₁.natDegree := by
      rw [Polynomial.natDegree_pow]
    have hX2 : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℂ).natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial ℂ).natDegree = 2 := by simp
      have h2 : (Polynomial.C c : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_C c
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · omega
    have hX2_ne : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℂ) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hX2
      omega
    have ha₀_sq_ne : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha₀
    have hdeg_rhs : (a₀ ^ 2 * (Polynomial.X ^ 2 + Polynomial.C c)).natDegree = 2 := by
      rw [Polynomial.natDegree_mul ha₀_sq_ne hX2_ne, Polynomial.natDegree_pow, hX2]
      omega
    have hdeg_a1 : a₁.natDegree = 1 := by
      have h := congrArg Polynomial.natDegree heq
      rw [hdeg1, hdeg_rhs] at h
      omega
    have ha₀_const : a₀ = Polynomial.C (a₀.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have h_exists_r : ∃ r : ℂ, r ^ 2 = -c := IsAlgClosed.exists_pow_nat_eq (-c) (by norm_num)
    rcases h_exists_r with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0] at hr
      simp at hr
      exact hc hr
    have ha1_r : a₁.eval r = 0 := by
      have h := congrArg (Polynomial.eval r) heq
      simp [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add, hr] at h
      exact h
    have ha1_nr : a₁.eval (-r) = 0 := by
      have h := congrArg (Polynomial.eval (-r)) heq
      simp [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add, hr] at h
      exact h
    have ha1_ne : a₁ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg_a1
      omega
    have h_dvd_r : Polynomial.X - Polynomial.C r ∣ a₁ := Polynomial.dvd_iff_isRoot.mpr ha1_r
    rcases h_dvd_r with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact ha1_ne hq
    have hq_deg : q.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne, Polynomial.natDegree_X_sub_C] at h
      omega
    have hq_const : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hq_eval : q.eval (-r) = 0 := by
      have h := congrArg (Polynomial.eval (-r)) hq
      rw [ha1_nr, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      have h2r : -r - r ≠ 0 := by
        intro h0
        apply hr_ne
        linear_combination -h0 / 2
      exact (mul_eq_zero.mp h.symm).resolve_left h2r
    rw [hq_const, Polynomial.eval_C] at hq_eval
    rw [hq_const, hq_eval, map_zero] at hq_ne
    exact hq_ne rfl
  | succ n ih =>
    intro a₀ a₁ ha₀ hdeg heq
    have h_exists_r : ∃ r : ℂ, r ^ 2 = -c := IsAlgClosed.exists_pow_nat_eq (-c) (by norm_num)
    rcases h_exists_r with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0] at hr
      simp at hr
      exact hc hr
    have hfactor : Polynomial.X ^ 2 + Polynomial.C c = (Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r) := by
      have h1 : (Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r) = Polynomial.X ^ 2 - Polynomial.C (r ^ 2) := by
        rw [map_pow]
        ring
      rw [h1, hr, map_neg, sub_neg_eq_add]
    have ha1_r : a₁.eval r = 0 := by
      have h := congrArg (Polynomial.eval r) heq
      simp [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add, hr] at h
      exact h
    rcases Polynomial.dvd_iff_isRoot.mpr ha1_r with ⟨q₁, hq₁⟩
    have h_eq1 : (Polynomial.X - Polynomial.C r) * q₁ ^ 2 = a₀ ^ 2 * (Polynomial.X + Polynomial.C r) := by
      apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r)
      calc
        (Polynomial.X - Polynomial.C r) * ((Polynomial.X - Polynomial.C r) * q₁ ^ 2)
            = ((Polynomial.X - Polynomial.C r) * q₁) ^ 2 := by ring
        _ = a₁ ^ 2 := by rw [← hq₁]
        _ = a₀ ^ 2 * (Polynomial.X ^ 2 + Polynomial.C c) := heq
        _ = (Polynomial.X - Polynomial.C r) * (a₀ ^ 2 * (Polynomial.X + Polynomial.C r)) := by
            rw [hfactor]; ring
    have ha0_r : a₀.eval r = 0 := by
      have h := congrArg (Polynomial.eval r) h_eq1
      simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow] at h
      exact h.resolve_right hr_ne
    rcases Polynomial.dvd_iff_isRoot.mpr ha0_r with ⟨q₀, hq₀⟩
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq₀
      exact ha₀ hq₀
    have hq₀_deg : q₀.natDegree ≤ n := by
      have h := congrArg Polynomial.natDegree hq₀
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq₀_ne, Polynomial.natDegree_X_sub_C] at h
      omega
    have h_eq2 : q₁ ^ 2 = q₀ ^ 2 * (Polynomial.X ^ 2 + Polynomial.C c) := by
      apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero r)
      calc
        (Polynomial.X - Polynomial.C r) * q₁ ^ 2
            = a₀ ^ 2 * (Polynomial.X + Polynomial.C r) := h_eq1
        _ = ((Polynomial.X - Polynomial.C r) * q₀) ^ 2 * (Polynomial.X + Polynomial.C r) := by rw [hq₀]
        _ = (Polynomial.X - Polynomial.C r) * (q₀ ^ 2 * ((Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r))) := by ring
        _ = (Polynomial.X - Polynomial.C r) * (q₀ ^ 2 * (Polynomial.X ^ 2 + Polynomial.C c)) := by rw [← hfactor]
    exact ih q₀ q₁ hq₀_ne hq₀_deg h_eq2

theorem OMA.solution : type_of% @OMA.S_mo_426154.main := by
  refine ⟨(1, 0, -Polynomial.X ^ 2),
    fun k => (1, 0, -(Polynomial.X ^ 2 + Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1)))),
    2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    left
    simp
  · refine ⟨1, Polynomial.X, 1, -Polynomial.X, 1, 1, one_ne_zero, one_ne_zero,
      Or.inl one_ne_zero, Or.inl one_ne_zero, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
  · intro k z
    left
    simp
  · intro k
    unfold OMA.S_mo_426154.morDeg
    simp only [Polynomial.natDegree_one, Polynomial.natDegree_zero, Polynomial.natDegree_neg]
    have hdeg : (Polynomial.X ^ 2 + Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1))).natDegree ≤ 2 := by
      calc (Polynomial.X ^ 2 + Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1))).natDegree
          ≤ max (Polynomial.X ^ 2 : Polynomial ℂ).natDegree (Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1))).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 2 := by simp
    omega
  · intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun k hk z => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hε]
    · simp [hε]
    · simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hdiff : -(z ^ 2 + (1 : ℂ) / ((k : ℂ) + 1)) - -(z ^ 2) = -((1 : ℂ) / ((k : ℂ) + 1)) := by ring
      rw [hdiff, norm_neg, norm_div, norm_one]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hnorm : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
        have hcast : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hk_pos)]
      rw [hnorm, div_lt_iff₀ hk_pos]
      have h1 : 1 / ε < (k : ℝ) + 1 := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
  · intro k ⟨a₀, a₁, b₀, b₁, c₁, c₂, hc₁, hc₂, ha, hb, h1, h2, h3⟩
    have ha₀_ne : a₀ ≠ 0 := by
      intro ha₀
      rw [ha₀, zero_mul, mul_zero, mul_one] at h1
      exact hc₂ h1.symm
    have hb₀_ne : b₀ ≠ 0 := by
      intro hb₀
      rw [hb₀, mul_zero, mul_zero, mul_one] at h1
      exact hc₂ h1.symm
    have h2' : a₀ * b₁ + a₁ * b₀ = 0 := by
      rw [mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc₁
    have hc₂_eq : c₂ = c₁ * (a₀ * b₀) := by
      rw [mul_one] at h1
      exact h1.symm
    have h3' : a₁ * b₁ = -(a₀ * b₀ * (Polynomial.X ^ 2 + Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1)))) := by
      rw [hc₂_eq] at h3
      apply mul_left_cancel₀ hc₁
      linear_combination h3
    have hsq : a₁ ^ 2 = a₀ ^ 2 * (Polynomial.X ^ 2 + Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1))) := by
      apply mul_left_cancel₀ hb₀_ne
      have h_ab : a₀ * b₁ = -(a₁ * b₀) := eq_neg_of_add_eq_zero_left h2'
      calc
        b₀ * a₁ ^ 2 = -(a₁ * -(a₁ * b₀)) := by ring
        _ = -(a₁ * (a₀ * b₁)) := by rw [h_ab]
        _ = -(a₀ * (a₁ * b₁)) := by ring
        _ = -(a₀ * -(a₀ * b₀ * (Polynomial.X ^ 2 + Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1))))) := by rw [h3']
        _ = b₀ * (a₀ ^ 2 * (Polynomial.X ^ 2 + Polynomial.C ((1 : ℂ) / ((k : ℂ) + 1)))) := by ring
    have hc_ne : ((1 : ℂ) / ((k : ℂ) + 1)) ≠ 0 := by
      apply div_ne_zero one_ne_zero
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    exact poly_sq_ne_mul_add_const hc_ne a₀.natDegree a₀ a₁ ha₀_ne le_rfl hsq
