import OMAStatements.S_mo_172318

section

open MeasureTheory

private noncomputable def I_set (k : ℕ) : Set ℝ :=
  Set.Ico ((2 : ℝ) ^ k) ((2 : ℝ) ^ k + ((8 : ℝ) ^ k)⁻¹)

private noncomputable def A_seq (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-x)

private noncomputable def f_fn (x : ℝ) : ℝ :=
  (⋃ k : ℕ, I_set k).indicator (fun _ => (1 : ℝ)) x

private lemma I_set_measurable (k : ℕ) : MeasurableSet (I_set k) :=
  measurableSet_Ico

private lemma I_set_volume (k : ℕ) :
    volume (I_set k) = ENNReal.ofReal (((8 : ℝ) ^ k)⁻¹) := by
  simp [I_set, Real.volume_Ico]

private lemma I_set_indicator_integrable (k : ℕ) :
    Integrable (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) y) volume := by
  rw [integrable_indicator_iff (I_set_measurable k)]
  exact integrableOn_const (by rw [I_set_volume]; exact ENNReal.ofReal_lt_top.ne)

private lemma I_set_indicator_integral (k : ℕ) :
    ∫ y, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) y = 1 := by
  rw [integral_indicator (I_set_measurable k), setIntegral_const, smul_eq_mul]
  rw [Measure.real, I_set_volume, ENNReal.toReal_ofReal (by positivity)]
  have h8 : (8 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h8]

private lemma A_seq_nonneg (n : ℕ) (x : ℝ) : 0 ≤ A_seq n x := by
  unfold A_seq
  apply Finset.sum_nonneg
  intro k _
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

private lemma f_fn_nonneg (x : ℝ) : 0 ≤ f_fn x :=
  Set.indicator_nonneg (fun _ _ => by norm_num) _

private lemma f_fn_integrable_weighted :
    Integrable (fun x => (1 + x ^ 2) * f_fn x) volume := by
  have hmeas_union : MeasurableSet (⋃ k : ℕ, I_set k) :=
    MeasurableSet.iUnion I_set_measurable
  have hEq : (fun x => (1 + x ^ 2) * f_fn x) =
      (⋃ k : ℕ, I_set k).indicator (fun x => 1 + x ^ 2) := by
    ext x
    by_cases hx : x ∈ ⋃ k : ℕ, I_set k <;> simp [f_fn, hx]
  rw [hEq, integrable_indicator_iff hmeas_union]
  refine ⟨(by fun_prop : Measurable (fun x : ℝ => 1 + x ^ 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x => by positivity))]
  calc
    ∫⁻ x in ⋃ k : ℕ, I_set k, ENNReal.ofReal (1 + x ^ 2)
        ≤ ∑' k : ℕ, ∫⁻ x in I_set k, ENNReal.ofReal (1 + x ^ 2) :=
          lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (5 * ((2 : ℝ)⁻¹) ^ k) := by
          apply ENNReal.tsum_le_tsum
          intro k
          have hbound : ∀ x ∈ I_set k, ENNReal.ofReal (1 + x ^ 2) ≤ ENNReal.ofReal (5 * (4 : ℝ) ^ k) := by
            intro x hx
            apply ENNReal.ofReal_le_ofReal
            have hx1 : 0 ≤ x := le_trans (by positivity) hx.1
            have hinv : ((8 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ) ^ k := by
              have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
              exact le_trans (inv_le_one_of_one_le₀ h1) h2
            have hx2 : x ≤ 2 * (2 : ℝ) ^ k := by linarith [hx.2]
            have hsq : x ^ 2 ≤ 4 * (4 : ℝ) ^ k := by
              have : x ^ 2 ≤ (2 * (2 : ℝ) ^ k) ^ 2 := by nlinarith
              calc x ^ 2 ≤ (2 * (2 : ℝ) ^ k) ^ 2 := this
                _ = 4 * (4 : ℝ) ^ k := by
                  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
                  norm_num
            have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            linarith
          calc
            ∫⁻ x in I_set k, ENNReal.ofReal (1 + x ^ 2)
                ≤ ∫⁻ _ in I_set k, ENNReal.ofReal (5 * (4 : ℝ) ^ k) :=
                  setLIntegral_mono_ae (by fun_prop) (ae_of_all _ hbound)
            _ = ENNReal.ofReal (5 * (4 : ℝ) ^ k) * volume (I_set k) := by
                  simp
            _ = ENNReal.ofReal (5 * (4 : ℝ) ^ k) * ENNReal.ofReal (((8 : ℝ) ^ k)⁻¹) := by
                  rw [I_set_volume]
            _ = ENNReal.ofReal (5 * (4 : ℝ) ^ k * ((8 : ℝ) ^ k)⁻¹) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
            _ = ENNReal.ofReal (5 * ((2 : ℝ)⁻¹) ^ k) := by
                  congr 1
                  have : (4 : ℝ) ^ k * ((8 : ℝ) ^ k)⁻¹ = ((2 : ℝ)⁻¹) ^ k := by
                    rw [← div_eq_mul_inv, ← div_pow]
                    norm_num
                  linarith
    _ < ⊤ := by
          have hsum : Summable (fun k : ℕ => 5 * ((2 : ℝ)⁻¹) ^ k) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 5
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
          exact ENNReal.ofReal_lt_top

private lemma f_fn_integrable : Integrable f_fn volume := by
  refine f_fn_integrable_weighted.mono ?_ ?_
  · exact (measurable_const.indicator (MeasurableSet.iUnion I_set_measurable)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (f_fn_nonneg x),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (f_fn_nonneg x))]
    have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
    nlinarith [f_fn_nonneg x]

theorem OMA.solution : type_of% @OMA.S_mo_172318.main := by
  refine ⟨A_seq, f_fn, A_seq_nonneg, f_fn_nonneg, ?_, ?_, f_fn_integrable,
    f_fn_integrable_weighted, ?_⟩
  · -- Uniform local boundedness
    intro R hR
    let N : ℕ := ⌈R⌉₊ + 1
    refine ⟨∑ k ∈ Finset.range N, (8 : ℝ) ^ k, ?_⟩
    intro n x hx
    unfold A_seq
    have hle : ∑ k ∈ Finset.range n, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-x) ≤
        ∑ k ∈ Finset.range N, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-x) := by
      have hsub : ∀ k, N ≤ k → (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-x) = 0 := by
        intro k hk
        apply Set.indicator_of_notMem
        intro hmem
        have h1 : (2 : ℝ) ^ k ≤ -x := hmem.1
        have h2 : -x ≤ R := by linarith [neg_le_abs x, abs_le.mp hx]
        have h3 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
        have h4 : R < (N : ℝ) := by
          have : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
          push_cast [N]
          linarith
        have h5 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      by_cases hn : n ≤ N
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          (fun k _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
      · have hNle : N ≤ n := le_of_not_ge hn
        have hEq : ∑ k ∈ Finset.range n, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-x) =
            ∑ k ∈ Finset.range N, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-x) := by
          symm
          apply Finset.sum_subset (Finset.range_mono hNle)
          intro k _ hkN
          exact hsub k (by simp only [Finset.mem_range, not_lt] at hkN; exact hkN)
        exact le_of_eq hEq
    refine le_trans hle ?_
    apply Finset.sum_le_sum
    intro k _
    by_cases hmem : -x ∈ I_set k
    · simp [hmem]
    · simp [hmem]
  · -- Uniform subquadratic local L^1 growth
    intro R hR ε hε
    refine ⟨max (R + 2) (2 / ε), ?_⟩
    intro ξ hξ n
    have hξ_R : R + 2 ≤ |ξ| := le_trans (le_max_left _ _) hξ
    have hξ_eps : 2 / ε ≤ |ξ| := le_trans (le_max_right _ _) hξ
    have hξ_pos : 0 < |ξ| := by linarith
    let N : ℕ := ⌈R + |ξ|⌉₊ + 1
    have hint_le : (∫ y in Set.Icc (-R) R, A_seq n (ξ - y)) ≤ (N : ℝ) := by
      unfold A_seq
      have hterm_int : ∀ k ∈ Finset.range n,
          IntegrableOn (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)))
            (Set.Icc (-R) R) volume := by
        intro k _
        have h1 : Integrable (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (y - ξ)) volume :=
          (I_set_indicator_integrable k).comp_sub_right ξ
        have h2 : (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y))) =
            (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (y - ξ)) := by
          ext y; ring_nf
        rw [h2]
        exact h1.integrableOn
      rw [integral_finset_sum _ hterm_int]
      have hzero : ∀ k, N ≤ k →
          ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)) = 0 := by
        intro k hk
        have hfun : ∀ y ∈ Set.Icc (-R) R,
            (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)) = 0 := by
          intro y hy
          apply Set.indicator_of_notMem
          intro hmem
          have h1 : (2 : ℝ) ^ k ≤ y - ξ := by linarith [hmem.1]
          have h2 : y - ξ ≤ R + |ξ| := by linarith [hy.2, neg_le_abs ξ]
          have h3 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
          have h4 : R + |ξ| < (N : ℝ) := by
            have : R + |ξ| ≤ (⌈R + |ξ|⌉₊ : ℝ) := Nat.le_ceil _
            push_cast [N]
            linarith
          have h5 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        exact setIntegral_eq_zero_of_forall_eq_zero hfun
      have hle_sum :
          ∑ k ∈ Finset.range n,
            ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)) ≤
          ∑ k ∈ Finset.range N,
            ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)) := by
        by_cases hn : n ≤ N
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            (fun k _ _ => setIntegral_nonneg measurableSet_Icc
              (fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _))
        · have hNle : N ≤ n := le_of_not_ge hn
          have hEq :
              ∑ k ∈ Finset.range n,
                ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)) =
              ∑ k ∈ Finset.range N,
                ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)) := by
            symm
            apply Finset.sum_subset (Finset.range_mono hNle)
            intro k _ hkN
            exact hzero k (by simp only [Finset.mem_range, not_lt] at hkN; exact hkN)
          exact le_of_eq hEq
      refine le_trans hle_sum ?_
      have h1 : ∀ k ∈ Finset.range N,
          ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y)) ≤ 1 := by
        intro k _
        have hEq : (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y))) =
            (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (y - ξ)) := by
          ext y; ring_nf
        rw [hEq]
        have hint : Integrable (fun y => (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (y - ξ)) volume :=
          (I_set_indicator_integrable k).comp_sub_right ξ
        have hle2 :
            ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (y - ξ) ≤
            ∫ y, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (y - ξ) :=
          setIntegral_le_integral hint (ae_of_all _ (fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _))
        have htr : ∫ y, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (y - ξ) = 1 := by
          rw [integral_sub_right_eq_self, I_set_indicator_integral]
        linarith
      calc
        ∑ k ∈ Finset.range N,
            ∫ y in Set.Icc (-R) R, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) (-(ξ - y))
            ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum h1
        _ = (N : ℝ) := by simp
    have hN_bound : (N : ℝ) ≤ 2 * |ξ| := by
      have hceil : (⌈R + |ξ|⌉₊ : ℝ) < R + |ξ| + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast [N]
      linarith
    have hdenom_pos : 0 < 1 + ξ ^ 2 := by positivity
    rw [div_le_iff₀ hdenom_pos]
    have hsq : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
    have h1 : 2 * |ξ| ≤ ε * (|ξ| ^ 2) := by
      have hmul : 2 ≤ ε * |ξ| := by
        rw [div_le_iff₀ hε] at hξ_eps
        linarith
      nlinarith
    nlinarith
  · -- Unboundedness of normalized convolution at 0
    intro C
    have hf_int_nonneg : 0 ≤ ∫ y, f_fn y :=
      integral_nonneg f_fn_nonneg
    have hdenom_pos : 0 < 1 + ∫ y, f_fn y := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (C * (1 + ∫ y, f_fn y))
    refine ⟨n, ?_⟩
    rw [lt_div_iff₀ hdenom_pos]
    have hconv : ∫ y, A_seq n (-y) * f_fn y = (n : ℝ) := by
      have hEq : ∀ y, A_seq n (-y) * f_fn y =
          ∑ k ∈ Finset.range n, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) y := by
        intro y
        unfold A_seq
        simp only [neg_neg]
        by_cases hy : y ∈ ⋃ k : ℕ, I_set k
        · simp [f_fn, hy]
        · have hzero : ∀ k ∈ Finset.range n, (I_set k).indicator (fun _ => (8 : ℝ) ^ k) y = 0 := by
            intro k _
            apply Set.indicator_of_notMem
            intro hmem
            exact hy (Set.mem_iUnion.mpr ⟨k, hmem⟩)
          rw [Finset.sum_eq_zero hzero, zero_mul]
      simp_rw [hEq]
      rw [integral_finset_sum _ (fun k _ => I_set_indicator_integrable k)]
      simp [I_set_indicator_integral]
    rw [hconv]
    exact hn

end
