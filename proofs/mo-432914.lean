import OMAStatements.S_mo_432914

open OMA.S_mo_432914 MeasureTheory Filter Topology

/-! ### Part 1: Integral Recurrence and Properties of `smoothF` -/

private lemma gPow_eq_zero_of_gt_one (k : ℕ) {x : ℝ} (hx : 1 < x) : gPow k x = 0 := by
  unfold gPow
  rw [if_neg (by intro h; linarith [h.2])]

private lemma gPow_eq_of_mem (k : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    gPow k x = (Real.log (1 / x)) ^ k := by
  unfold gPow
  rw [if_pos ⟨h0, h1⟩]

private lemma gPow_zero_eq_unitInd (x : ℝ) : gPow 0 x = unitInd x := by
  unfold gPow unitInd
  split_ifs <;> simp

private lemma smoothF_zero_eq_unitInd (y x : ℝ) : smoothF y 0 x = unitInd x := by
  simp [smoothF, gPow_zero_eq_unitInd]

private lemma intervalIntegrable_gPow_div {y : ℝ} (hy : 1 < y) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun u : ℝ => gPow k (x / u) * u⁻¹) volume 1 y := by
  have h1y : (1 : ℝ) ≤ y := le_of_lt hy
  have hcont_on : ∀ a b : ℝ, 0 < a → a ≤ b → x ≤ a →
      IntervalIntegrable (fun u : ℝ => gPow k (x / u) * u⁻¹) volume a b := by
    intro a b ha hab hxa
    have hcont : ContinuousOn (fun u : ℝ => (Real.log (u / x)) ^ k * u⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le ha hu.1
      have hdiv_pos : 0 < u / x := div_pos hupos hx
      have hdiv : ContinuousAt (fun t : ℝ => t / x) u := continuousAt_id.div_const x
      have h1 : ContinuousAt (fun t : ℝ => (Real.log (t / x)) ^ k) u :=
        (hdiv.log (ne_of_gt hdiv_pos)).pow k
      exact (h1.mul (continuousAt_inv₀ (ne_of_gt hupos))).continuousWithinAt
    refine hcont.intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with u hu
    rw [Set.uIoc_of_le hab] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hle1 : x / u ≤ 1 := (div_le_one hupos).mpr (le_trans hxa (le_of_lt hu.1))
    rw [gPow_eq_of_mem k (div_pos hx hupos) hle1]
    have hinv : 1 / (x / u) = u / x := by field_simp [ne_of_gt hx, ne_of_gt hupos]
    rw [hinv]
  have hzero_on : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun u : ℝ => gPow k (x / u) * u⁻¹) volume a b := by
    intro a b ha hab hbx
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    have hne_pt : ∀ᵐ u ∂volume, u ≠ x := by
      simp [ae_iff]
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne_pt] with u hux hu
    rw [Set.uIoc_of_le hab] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hult : u < x := lt_of_le_of_ne (le_trans hu.2 hbx) hux
    have hgt1 : 1 < x / u := (one_lt_div hupos).mpr hult
    rw [gPow_eq_zero_of_gt_one k hgt1, zero_mul]
  by_cases h1 : x ≤ 1
  · exact hcont_on 1 y zero_lt_one h1y h1
  · push Not at h1
    by_cases h2 : x ≤ y
    · exact (hzero_on 1 x zero_lt_one (le_of_lt h1) le_rfl).trans
        (hcont_on x y hx h2 le_rfl)
    · push Not at h2
      exact hzero_on 1 y zero_lt_one h1y (le_of_lt h2)

private lemma integral_log_div_pow_mul_inv {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x)
    (k : ℕ) :
    ∫ u in a..b, (Real.log (u / x)) ^ k * u⁻¹ =
      ((Real.log (b / x)) ^ (k + 1) - (Real.log (a / x)) ^ (k + 1)) / ((k : ℝ) + 1) := by
  let G : ℝ → ℝ := fun u => (Real.log (u / x)) ^ (k + 1) / ((k : ℝ) + 1)
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt G ((Real.log (u / x)) ^ k * u⁻¹) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hupos : 0 < u := lt_of_lt_of_le ha hu.1
    have hdiv_pos : 0 < u / x := div_pos hupos hx
    have h1 : HasDerivAt (fun t : ℝ => t / x) (1 / x) u := (hasDerivAt_id u).div_const x
    have h2 : HasDerivAt (fun t : ℝ => Real.log (t / x)) ((1 / x) / (u / x)) u :=
      h1.log (ne_of_gt hdiv_pos)
    have h2' : HasDerivAt (fun t : ℝ => Real.log (t / x)) u⁻¹ u := by
      have heq : (1 / x) / (u / x) = u⁻¹ := by field_simp [ne_of_gt hx, ne_of_gt hupos]
      rwa [heq] at h2
    have h3 : HasDerivAt (fun t : ℝ => (Real.log (t / x)) ^ (k + 1))
        (((k : ℝ) + 1) * (Real.log (u / x)) ^ k * u⁻¹) u := by
      simpa [Nat.cast_add, Nat.cast_one] using h2'.fun_pow (k + 1)
    have h4 : HasDerivAt G ((((k : ℝ) + 1) * (Real.log (u / x)) ^ k * u⁻¹) / ((k : ℝ) + 1)) u :=
      h3.div_const ((k : ℝ) + 1)
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsimp : (((k : ℝ) + 1) * (Real.log (u / x)) ^ k * u⁻¹) / ((k : ℝ) + 1) =
        (Real.log (u / x)) ^ k * u⁻¹ := by
      field_simp [hne]
    rwa [hsimp] at h4
  have hint : IntervalIntegrable (fun u : ℝ => (Real.log (u / x)) ^ k * u⁻¹) volume a b := by
    have hcont : ContinuousOn (fun u : ℝ => (Real.log (u / x)) ^ k * u⁻¹) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le ha hu.1
      have hdiv_pos : 0 < u / x := div_pos hupos hx
      have hdiv : ContinuousAt (fun t : ℝ => t / x) u := continuousAt_id.div_const x
      have h1 : ContinuousAt (fun t : ℝ => (Real.log (t / x)) ^ k) u :=
        (hdiv.log (ne_of_gt hdiv_pos)).pow k
      exact (h1.mul (continuousAt_inv₀ (ne_of_gt hupos))).continuousWithinAt
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, sub_div]

private lemma integral_gPow_div {y : ℝ} (hy : 1 < y) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ u in (1 : ℝ)..y, gPow k (x / u) * u⁻¹ =
      ((k : ℝ) + 1)⁻¹ * mulDiff y (gPow (k + 1)) x := by
  have h1y : (1 : ℝ) ≤ y := le_of_lt hy
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hzero_int : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ x →
      ∫ u in a..b, gPow k (x / u) * u⁻¹ = 0 := by
    intro a b ha hab hbx
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
    apply intervalIntegral.integral_congr_ae
    have hne_pt : ∀ᵐ u ∂volume, u ≠ x := by simp [ae_iff]
    filter_upwards [hne_pt] with u hux hu
    rw [Set.uIoc_of_le hab] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hult : u < x := lt_of_le_of_ne (le_trans hu.2 hbx) hux
    have hgt1 : 1 < x / u := (one_lt_div hupos).mpr hult
    rw [gPow_eq_zero_of_gt_one k hgt1, zero_mul]
  have hpos_int : ∀ a b : ℝ, 0 < a → a ≤ b → x ≤ a →
      ∫ u in a..b, gPow k (x / u) * u⁻¹ =
        ((Real.log (b / x)) ^ (k + 1) - (Real.log (a / x)) ^ (k + 1)) / ((k : ℝ) + 1) := by
    intro a b ha hab hxa
    rw [← integral_log_div_pow_mul_inv ha hab hx k]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with u hu
    rw [Set.uIoc_of_le hab] at hu
    have hupos : 0 < u := lt_trans ha hu.1
    have hle1 : x / u ≤ 1 := (div_le_one hupos).mpr (le_trans hxa (le_of_lt hu.1))
    rw [gPow_eq_of_mem k (div_pos hx hupos) hle1]
    have hinv : 1 / (x / u) = u / x := by field_simp [ne_of_gt hx, ne_of_gt hupos]
    rw [hinv]
  by_cases h1 : x ≤ 1
  · rw [hpos_int 1 y zero_lt_one h1y h1]
    unfold mulDiff
    have hxy_le : x / y ≤ 1 := (div_le_one hypos).mpr (le_trans h1 h1y)
    rw [gPow_eq_of_mem (k + 1) (div_pos hx hypos) hxy_le, gPow_eq_of_mem (k + 1) hx h1]
    have hinv : 1 / (x / y) = y / x := by field_simp [ne_of_gt hx, ne_of_gt hypos]
    rw [hinv, div_eq_inv_mul]
  · push Not at h1
    by_cases h2 : x ≤ y
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (1 : ℝ)) (b := x) (c := y)
        ((intervalIntegrable_gPow_div hy k hx).mono_set
          (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt h1, h2⟩))))
        ((intervalIntegrable_gPow_div hy k hx).mono_set
          (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨le_of_lt h1, h2⟩))))
      rw [← hsplit, hzero_int 1 x zero_lt_one (le_of_lt h1) le_rfl, zero_add,
        hpos_int x y hx h2 le_rfl]
      have hxx : x / x = 1 := div_self (ne_of_gt hx)
      rw [hxx, Real.log_one, zero_pow (Nat.succ_ne_zero k), sub_zero]
      unfold mulDiff
      have hxy_le : x / y ≤ 1 := (div_le_one hypos).mpr h2
      rw [gPow_eq_of_mem (k + 1) (div_pos hx hypos) hxy_le, gPow_eq_zero_of_gt_one (k + 1) h1,
        sub_zero]
      have hinv : 1 / (x / y) = y / x := by field_simp [ne_of_gt hx, ne_of_gt hypos]
      rw [hinv, div_eq_inv_mul]
    · push Not at h2
      rw [hzero_int 1 y zero_lt_one h1y (le_of_lt h2)]
      unfold mulDiff
      have hxy_gt : 1 < x / y := (one_lt_div hypos).mpr h2
      rw [gPow_eq_zero_of_gt_one (k + 1) hxy_gt, gPow_eq_zero_of_gt_one (k + 1) h1, sub_self,
        mul_zero]

private lemma intervalIntegrable_mulDiff_iter_gPow {y : ℝ} (hy : 1 < y) (m k : ℕ) :
    ∀ {x : ℝ}, 0 < x →
      IntervalIntegrable (fun u : ℝ => ((mulDiff y)^[m] (gPow k)) (x / u) * u⁻¹) volume 1 y := by
  induction m with
  | zero =>
    intro x hx
    exact intervalIntegrable_gPow_div hy k hx
  | succ m ih =>
    intro x hx
    have hypos : 0 < y := lt_trans zero_lt_one hy
    have hfun : (fun u : ℝ => ((mulDiff y)^[m + 1] (gPow k)) (x / u) * u⁻¹) =
        fun u => ((mulDiff y)^[m] (gPow k)) ((x / y) / u) * u⁻¹ -
          ((mulDiff y)^[m] (gPow k)) (x / u) * u⁻¹ := by
      funext u
      rw [Function.iterate_succ_apply']
      unfold mulDiff
      rw [div_right_comm, sub_mul]
    rw [hfun]
    exact (ih (div_pos hx hypos)).sub (ih hx)

private lemma integral_mulDiff_iter_gPow {y : ℝ} (hy : 1 < y) (m k : ℕ) :
    ∀ {x : ℝ}, 0 < x →
      ∫ u in (1 : ℝ)..y, ((mulDiff y)^[m] (gPow k)) (x / u) * u⁻¹ =
        ((k : ℝ) + 1)⁻¹ * ((mulDiff y)^[m + 1] (gPow (k + 1)) x) := by
  induction m with
  | zero =>
    intro x hx
    exact integral_gPow_div hy k hx
  | succ m ih =>
    intro x hx
    have hypos : 0 < y := lt_trans zero_lt_one hy
    have hfun : (fun u : ℝ => ((mulDiff y)^[m + 1] (gPow k)) (x / u) * u⁻¹) =
        fun u => ((mulDiff y)^[m] (gPow k)) ((x / y) / u) * u⁻¹ -
          ((mulDiff y)^[m] (gPow k)) (x / u) * u⁻¹ := by
      funext u
      rw [Function.iterate_succ_apply']
      unfold mulDiff
      rw [div_right_comm, sub_mul]
    rw [hfun, intervalIntegral.integral_sub
      (intervalIntegrable_mulDiff_iter_gPow hy m k (div_pos hx hypos))
      (intervalIntegrable_mulDiff_iter_gPow hy m k hx),
      ih (div_pos hx hypos), ih hx, ← mul_sub]
    rw [Function.iterate_succ_apply' (mulDiff y) (m + 1)]
    rfl

private lemma smoothF_succ_eq_integral {y : ℝ} (hy : 1 < y) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    smoothF y (k + 1) x =
      (Real.log y)⁻¹ * ∫ u in (1 : ℝ)..y, smoothF y k (x / u) * u⁻¹ := by
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  have hlog_ne : Real.log y ≠ 0 := ne_of_gt hlog_pos
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold smoothF
  have hpull : (fun u : ℝ =>
      (((Real.log y) ^ k * (Nat.factorial k : ℝ))⁻¹ * ((mulDiff y)^[k] (gPow k)) (x / u)) * u⁻¹) =
      fun u => ((Real.log y) ^ k * (Nat.factorial k : ℝ))⁻¹ *
        (((mulDiff y)^[k] (gPow k)) (x / u) * u⁻¹) := by
    funext u; ring
  rw [hpull, intervalIntegral.integral_const_mul, integral_mulDiff_iter_gPow hy k k hx]
  have hfac_succ : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac_succ, pow_succ]
  field_simp [hlog_ne, hfac_ne, hk1_ne]

private lemma intervalIntegrable_smoothF_div {y : ℝ} (hy : 1 < y) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun u : ℝ => smoothF y k (x / u) * u⁻¹) volume 1 y := by
  have hfun : (fun u : ℝ => smoothF y k (x / u) * u⁻¹) =
      fun u => ((Real.log y) ^ k * (Nat.factorial k : ℝ))⁻¹ *
        (((mulDiff y)^[k] (gPow k)) (x / u) * u⁻¹) := by
    funext u
    unfold smoothF
    ring
  rw [hfun]
  exact (intervalIntegrable_mulDiff_iter_gPow hy k k hx).const_mul _

private lemma integral_inv_one_y {y : ℝ} (hy : 1 < y) :
    ∫ u in (1 : ℝ)..y, u⁻¹ = Real.log y := by
  have h0not : (0 : ℝ) ∉ Set.uIcc 1 y := by
    rw [Set.uIcc_of_le (le_of_lt hy)]
    intro h
    linarith [h.1]
  rw [integral_inv h0not, div_one]

private lemma intervalIntegrable_inv_one_y {y : ℝ} (hy : 1 < y) :
    IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 y := by
  have hcont : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc 1 y) := by
    rw [Set.uIcc_of_le (le_of_lt hy)]
    intro u hu
    exact (continuousAt_inv₀ (by linarith [hu.1])).continuousWithinAt
  exact hcont.intervalIntegrable

private lemma smoothF_properties_all {y : ℝ} (hy : 1 < y) (k : ℕ) :
    (∀ x : ℝ, 0 < x → x ≤ 1 → smoothF y k x = 1) ∧
    (∀ x : ℝ, y ^ k < x → smoothF y k x = 0) ∧
    (∀ x : ℝ, 0 < x → 0 ≤ smoothF y k x ∧ smoothF y k x ≤ 1) ∧
    (∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ ≤ x₂ → smoothF y k x₂ ≤ smoothF y k x₁) := by
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have h1y : (1 : ℝ) ≤ y := le_of_lt hy
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  have hlog_ne : Real.log y ≠ 0 := ne_of_gt hlog_pos
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x h0 h1
      rw [smoothF_zero_eq_unitInd, unitInd, if_pos ⟨h0, h1⟩]
    · intro x hx
      rw [pow_zero] at hx
      rw [smoothF_zero_eq_unitInd, unitInd, if_neg (by intro h; linarith [h.2])]
    · intro x _
      rw [smoothF_zero_eq_unitInd, unitInd]
      split_ifs <;> norm_num
    · intro x₁ x₂ h1 h12
      rw [smoothF_zero_eq_unitInd, smoothF_zero_eq_unitInd, unitInd, unitInd]
      split_ifs with ha hb hb <;> try norm_num
      · exfalso
        exact hb ⟨h1, le_trans h12 ha.2⟩
  | succ k ih =>
    obtain ⟨ih1, ih0, ihbd, ihanti⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x h0 h1
      rw [smoothF_succ_eq_integral hy k h0]
      have hcongr : ∫ u in (1 : ℝ)..y, smoothF y k (x / u) * u⁻¹ = ∫ u in (1 : ℝ)..y, u⁻¹ := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with u hu
        rw [Set.uIoc_of_le h1y] at hu
        have hupos : 0 < u := lt_trans zero_lt_one hu.1
        have hle1 : x / u ≤ 1 := (div_le_one hupos).mpr (le_trans h1 (le_of_lt hu.1))
        rw [ih1 (x / u) (div_pos h0 hupos) hle1, one_mul]
      rw [hcongr, integral_inv_one_y hy, inv_mul_cancel₀ hlog_ne]
    · intro x hx
      have hxpos : 0 < x := lt_trans (pow_pos hypos (k + 1)) hx
      rw [smoothF_succ_eq_integral hy k hxpos]
      have hcongr : ∫ u in (1 : ℝ)..y, smoothF y k (x / u) * u⁻¹ = 0 := by
        rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := y) (μ := volume)]
        apply intervalIntegral.integral_congr_ae
        filter_upwards with u hu
        rw [Set.uIoc_of_le h1y] at hu
        have hupos : 0 < u := lt_trans zero_lt_one hu.1
        have hgt : y ^ k < x / u := by
          rw [lt_div_iff₀ hupos]
          calc y ^ k * u ≤ y ^ k * y := mul_le_mul_of_nonneg_left hu.2 (pow_nonneg (le_of_lt hypos) k)
            _ = y ^ (k + 1) := (pow_succ y k).symm
            _ < x := hx
        rw [ih0 (x / u) hgt, zero_mul]
      rw [hcongr, mul_zero]
    · intro x hx
      rw [smoothF_succ_eq_integral hy k hx]
      have hnn : 0 ≤ ∫ u in (1 : ℝ)..y, smoothF y k (x / u) * u⁻¹ := by
        apply intervalIntegral.integral_nonneg h1y
        intro u hu
        have hupos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        exact mul_nonneg (ihbd (x / u) (div_pos hx hupos)).1 (inv_nonneg.mpr (le_of_lt hupos))
      have hle : ∫ u in (1 : ℝ)..y, smoothF y k (x / u) * u⁻¹ ≤ ∫ u in (1 : ℝ)..y, u⁻¹ := by
        apply intervalIntegral.integral_mono_on h1y
          (intervalIntegrable_smoothF_div hy k hx) (intervalIntegrable_inv_one_y hy)
        intro u hu
        have hupos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
        have hbd1 : smoothF y k (x / u) ≤ 1 := (ihbd (x / u) (div_pos hx hupos)).2
        calc smoothF y k (x / u) * u⁻¹ ≤ 1 * u⁻¹ :=
              mul_le_mul_of_nonneg_right hbd1 (inv_nonneg.mpr (le_of_lt hupos))
          _ = u⁻¹ := one_mul _
      rw [integral_inv_one_y hy] at hle
      refine ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt hlog_pos)) hnn, ?_⟩
      calc (Real.log y)⁻¹ * ∫ u in (1 : ℝ)..y, smoothF y k (x / u) * u⁻¹
          ≤ (Real.log y)⁻¹ * Real.log y :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hlog_pos))
        _ = 1 := inv_mul_cancel₀ hlog_ne
    · intro x₁ x₂ h1 h12
      have h2 : 0 < x₂ := lt_of_lt_of_le h1 h12
      rw [smoothF_succ_eq_integral hy k h1, smoothF_succ_eq_integral hy k h2]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hlog_pos))
      apply intervalIntegral.integral_mono_on h1y
        (intervalIntegrable_smoothF_div hy k h2) (intervalIntegrable_smoothF_div hy k h1)
      intro u hu
      have hupos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      exact mul_le_mul_of_nonneg_right
        (ihanti (x₁ / u) (x₂ / u) (div_pos h1 hupos) (div_le_div_of_nonneg_right h12 (le_of_lt hupos)))
        (inv_nonneg.mpr (le_of_lt hupos))

private lemma smoothF_eq_zero_of_ge {y : ℝ} (hy : 1 < y) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ} (hx : y ^ k ≤ x) : smoothF y k x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have h1y : (1 : ℝ) ≤ y := le_of_lt hy
  have hxpos : 0 < x := lt_of_lt_of_le (pow_pos hypos (m + 1)) hx
  rw [smoothF_succ_eq_integral hy m hxpos]
  have hcongr : ∫ u in (1 : ℝ)..y, smoothF y m (x / u) * u⁻¹ = 0 := by
    rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := y) (μ := volume)]
    apply intervalIntegral.integral_congr_ae
    have hne_y : ∀ᵐ u ∂volume, u ≠ y := by simp [ae_iff]
    filter_upwards [hne_y] with u huy hu
    rw [Set.uIoc_of_le h1y] at hu
    have hupos : 0 < u := lt_trans zero_lt_one hu.1
    have hult : u < y := lt_of_le_of_ne hu.2 huy
    have hgt : y ^ m < x / u := by
      rw [lt_div_iff₀ hupos]
      calc y ^ m * u < y ^ m * y := mul_lt_mul_of_pos_left hult (pow_pos hypos m)
        _ = y ^ (m + 1) := (pow_succ y m).symm
        _ ≤ x := hx
    rw [(smoothF_properties_all hy m).2.1 (x / u) hgt, zero_mul]
  rw [hcongr, mul_zero]

/-! ### Part 2: Exact Mellin Transform Formula -/

private lemma log_inv_pow_le_rpow (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → (Real.log (1 / x)) ^ k ≤ C * x ^ (-σ) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, zero_le_one, fun x hx h1 => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h1 (by linarith)
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let α : ℝ := σ / (k : ℝ)
    have hα : 0 < α := div_pos hσ hkpos
    refine ⟨(α⁻¹) ^ k, by positivity, fun x hx h1 => ?_⟩
    have hnn_log : 0 ≤ Real.log (1 / x) := Real.log_nonneg ((one_le_div hx).mpr h1)
    have h1x_pos : 0 < (1 / x) ^ α := Real.rpow_pos_of_pos (div_pos zero_lt_one hx) α
    have hlog_le : α * Real.log (1 / x) ≤ (1 / x) ^ α := by
      have h1' : Real.log ((1 / x) ^ α) ≤ (1 / x) ^ α - 1 := Real.log_le_sub_one_of_pos h1x_pos
      rw [Real.log_rpow (div_pos zero_lt_one hx)] at h1'
      linarith
    have hstep : Real.log (1 / x) ≤ α⁻¹ * (1 / x) ^ α := by
      calc Real.log (1 / x) = α⁻¹ * (α * Real.log (1 / x)) := by field_simp [ne_of_gt hα]
        _ ≤ α⁻¹ * (1 / x) ^ α := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (le_of_lt hα))
    have hpow := pow_le_pow_left₀ hnn_log hstep k
    rw [mul_pow, ← Real.rpow_natCast ((1 / x) ^ α) k, ← Real.rpow_mul (le_of_lt (div_pos zero_lt_one hx))] at hpow
    have hαk : α * (k : ℝ) = σ := div_mul_cancel₀ σ (ne_of_gt hkpos)
    rw [hαk, one_div, Real.inv_rpow (le_of_lt hx), ← Real.rpow_neg (le_of_lt hx)] at hpow
    simpa [one_div] using hpow

private lemma mellinConvergent_gPow (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => (gPow k x : ℂ)) s := by
  unfold MellinConvergent
  have hsub : ∀ x ∈ Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) • (gPow k x : ℂ) =
        Set.indicator (Set.Ioc (0 : ℝ) 1)
          (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((Real.log (1 / t)) ^ k : ℂ)) x := by
    intro x hx
    by_cases h1 : x ≤ 1
    · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
      rw [Set.indicator_of_mem hxIoc, gPow_eq_of_mem k hx h1, smul_eq_mul]
      push_cast
      rfl
    · push Not at h1
      rw [Set.indicator_of_notMem (by intro h; linarith [h.2]), gPow_eq_zero_of_gt_one k h1]
      simp
  rw [integrableOn_congr_fun hsub measurableSet_Ioi]
  rw [integrableOn_indicator_iff measurableSet_Ioc]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
    ext x; simp
  rw [hinter]
  obtain ⟨C, hCnn, hC⟩ := log_inv_pow_le_rpow k (show 0 < s.re / 2 by linarith)
  have hdom_int : IntegrableOn (fun t : ℝ => C * t ^ (s.re / 2 - 1)) (Set.Ioc 0 1) volume := by
    have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := s.re / 2 - 1) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hr
    exact hr.const_mul C
  refine hdom_int.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((Real.log (1 / t)) ^ k : ℂ))
        (Set.Ioo (0 : ℝ) 1) := by
      intro t ht
      have h1 : ContinuousAt (fun u : ℝ => (u : ℂ) ^ (s - 1)) t := by
        have hslit : (t : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left; simp [ht.1]
        exact (((hasDerivAt_id (t : ℂ)).cpow_const hslit).continuousAt).comp
          Complex.continuous_ofReal.continuousAt
      have h2 : ContinuousAt (fun u : ℝ => ((Real.log (1 / u)) ^ k : ℂ)) t := by
        have hlog : ContinuousAt (fun u : ℝ => Real.log (1 / u)) t :=
          (continuousAt_const.div continuousAt_id (ne_of_gt ht.1)).log
            (ne_of_gt (div_pos zero_lt_one ht.1))
        exact (Complex.continuous_ofReal.continuousAt.comp hlog).pow k
      exact (h1.mul h2).continuousWithinAt
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    simp only [Complex.sub_re, Complex.one_re, Complex.norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ((one_le_div ht.1).mpr ht.2))]
    calc t ^ (s.re - 1) * (Real.log (1 / t)) ^ k
        ≤ t ^ (s.re - 1) * (C * t ^ (-(s.re / 2))) :=
          mul_le_mul_of_nonneg_left (hC t ht.1 ht.2) (Real.rpow_nonneg (le_of_lt ht.1) _)
      _ = C * (t ^ (s.re - 1) * t ^ (-(s.re / 2))) := by ring
      _ = C * t ^ (s.re / 2 - 1) := by
        rw [← Real.rpow_add ht.1]
        congr 2
        ring

private lemma mellin_gPow_eq_integral_Ioc (k : ℕ) (s : ℂ) :
    mellin (fun x : ℝ => (gPow k x : ℂ)) s =
      ∫ x in Set.Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ) := by
  unfold mellin
  have hsub : ∀ x ∈ Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (s - 1) • (gPow k x : ℂ) =
        Set.indicator (Set.Ioc (0 : ℝ) 1)
          (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((Real.log (1 / t)) ^ k : ℂ)) x := by
    intro x hx
    by_cases h1 : x ≤ 1
    · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
      rw [Set.indicator_of_mem hxIoc, gPow_eq_of_mem k hx h1, smul_eq_mul]
      push_cast; rfl
    · push Not at h1
      rw [Set.indicator_of_notMem (by intro h; linarith [h.2]), gPow_eq_zero_of_gt_one k h1]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hsub, setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by
    ext x; simp
  rw [hinter]

private lemma tendsto_integral_Ioc_of_integrableOn {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioc (0 : ℝ) 1) volume) :
    Tendsto (fun ε : ℝ => ∫ x in ε..1, f x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (∫ x in Set.Ioc (0 : ℝ) 1, f x)) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (fun x => ‖f x‖) (l := nhdsWithin (0 : ℝ) (Set.Ioi 0))
    (F := fun ε x => Set.indicator (Set.Ioc ε 1) f x) (f := f) (a := (0 : ℝ)) (b := 1)
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT zero_lt_one
  have heq : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∫ x in ε..1, f x = ∫ x in (0 : ℝ)..1, Set.indicator (Set.Ioc ε 1) f x := by
    filter_upwards [hIoo] with ε hε
    rw [intervalIntegral.integral_of_le (le_of_lt hε.2), intervalIntegral.integral_of_le zero_le_one,
      setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc ε 1 = Set.Ioc ε 1 := by
      ext x; simp; intro hx h1; exact ⟨lt_trans hε.1 hx, h1⟩
    rw [hinter]
  have hlim : Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..1, Set.indicator (Set.Ioc ε 1) f x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (∫ x in (0 : ℝ)..1, f x)) := by
    refine h ?_ ?_ ?_ ?_
    · filter_upwards [hIoo] with ε _
      exact (hf.aestronglyMeasurable.indicator measurableSet_Ioc).mono_set
        (by rw [Set.uIoc_of_le zero_le_one])
    · filter_upwards [hIoo] with ε _
      filter_upwards with x _
      exact norm_indicator_le_norm_self f x
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact hf.norm
    · filter_upwards with x hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      have hev_x : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          Set.indicator (Set.Ioc ε 1) f x = f x := by
        filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
        have hxIoc : x ∈ Set.Ioc ε 1 := ⟨hε.2, hx.2⟩
        exact Set.indicator_of_mem hxIoc f
      exact tendsto_const_nhds.congr' (hev_x.mono fun _ h => h.symm)
  rw [intervalIntegral.integral_of_le zero_le_one] at hlim
  exact hlim.congr' (heq.mono fun _ h => h.symm)

private lemma mellin_gPow_formula (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x : ℝ => (gPow k x : ℂ)) s = (Nat.factorial k : ℂ) / s ^ (k + 1) := by
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    simp at hs
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT zero_lt_one
  induction k with
  | zero =>
    rw [mellin_gPow_eq_integral_Ioc]
    have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ 0 : ℂ))
        (Set.Ioc 0 1) volume := by
      have hm := mellinConvergent_gPow 0 hs
      unfold MellinConvergent at hm
      have heq : Set.EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ 0 : ℂ))
          (fun x : ℝ => (x : ℂ) ^ (s - 1) • (gPow 0 x : ℂ)) (Set.Ioc 0 1) := by
        intro x hx
        dsimp only
        rw [gPow_eq_of_mem 0 hx.1 hx.2, smul_eq_mul]
        push_cast; rfl
      exact (hm.mono_set (fun x hx => hx.1)).congr_fun heq.symm measurableSet_Ioc
    have hlim := tendsto_integral_Ioc_of_integrableOn hint
    have hval : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∫ x in ε..1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ 0 : ℂ) =
          (1 - (ε : ℂ) ^ s) / s := by
      filter_upwards [hIoo] with ε hε
      have hderiv : ∀ x ∈ Set.uIcc ε 1,
          HasDerivAt (fun t : ℝ => (t : ℂ) ^ s / s)
            ((x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ 0 : ℂ)) x := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt hε.2)] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
        have hslit : (x : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left; simp [hxpos]
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
          have h := ((hasDerivAt_id (x : ℂ)).cpow_const (c := s) hslit).comp_ofReal
          simpa using h
        have h2 := h1.div_const s
        have hsimp : s * (x : ℂ) ^ (s - 1) / s = (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ 0 : ℂ) := by
          simp [mul_div_cancel_left₀ _ hs_ne]
        rwa [hsimp] at h2
      have hint_ε : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ 0 : ℂ))
          volume ε 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hε.2)]
        exact hint.mono_set (Set.Ioc_subset_Ioc_left (le_of_lt hε.1))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ε]
      simp [sub_div]
    have hrhs_lim : Tendsto (fun ε : ℝ => (1 - (ε : ℂ) ^ s) / s)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 / s)) := by
      have hpow0 : Tendsto (fun ε : ℝ => (ε : ℂ) ^ s) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hev_n : ∀ᶠ (ε : ℝ) in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖(ε : ℂ) ^ s‖ = ε ^ s.re := by
          filter_upwards [hIoo] with ε hε
          exact Complex.norm_cpow_eq_rpow_re_of_pos hε.1 s
        have h0 : Tendsto (fun ε : ℝ => ε ^ s.re) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
          have hc := ((Real.continuous_rpow_const (le_of_lt hs)).continuousAt (x := 0)).tendsto
          rw [Real.zero_rpow (ne_of_gt hs)] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        exact h0.congr' (hev_n.mono fun _ h => h.symm)
      have h1 : Tendsto (fun ε : ℝ => ((1 : ℂ) - (ε : ℂ) ^ s) / s)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (((1 : ℂ) - 0) / s)) :=
        ((tendsto_const_nhds (x := (1 : ℂ))).sub hpow0).div_const s
      simpa [sub_zero] using h1
    have heq := tendsto_nhds_unique hlim (hrhs_lim.congr' (hval.mono fun _ h => h.symm))
    simpa using heq
  | succ k ih =>
    rw [mellin_gPow_eq_integral_Ioc]
    have hint_succ : IntegrableOn
        (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ (k + 1) : ℂ))
        (Set.Ioc 0 1) volume := by
      have hm := mellinConvergent_gPow (k + 1) hs
      unfold MellinConvergent at hm
      have heq : Set.EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ (k + 1) : ℂ))
          (fun x : ℝ => (x : ℂ) ^ (s - 1) • (gPow (k + 1) x : ℂ)) (Set.Ioc 0 1) := by
        intro x hx
        dsimp only
        rw [gPow_eq_of_mem (k + 1) hx.1 hx.2, smul_eq_mul]
        push_cast; rfl
      exact (hm.mono_set (fun x hx => hx.1)).congr_fun heq.symm measurableSet_Ioc
    have hint_k : IntegrableOn
        (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ))
        (Set.Ioc 0 1) volume := by
      have hm := mellinConvergent_gPow k hs
      unfold MellinConvergent at hm
      have heq : Set.EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ))
          (fun x : ℝ => (x : ℂ) ^ (s - 1) • (gPow k x : ℂ)) (Set.Ioc 0 1) := by
        intro x hx
        dsimp only
        rw [gPow_eq_of_mem k hx.1 hx.2, smul_eq_mul]
        push_cast; rfl
      exact (hm.mono_set (fun x hx => hx.1)).congr_fun heq.symm measurableSet_Ioc
    have hlim_succ := tendsto_integral_Ioc_of_integrableOn hint_succ
    have hlim_k := tendsto_integral_Ioc_of_integrableOn hint_k
    have hibp_ev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∫ x in ε..1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ (k + 1) : ℂ) =
          -(((Real.log (1 / ε)) ^ (k + 1) : ℂ) * ((ε : ℂ) ^ s / s)) +
            (((k : ℂ) + 1) / s) * ∫ x in ε..1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ) := by
      filter_upwards [hIoo] with ε hε
      let u : ℝ → ℂ := fun x => ((Real.log (1 / x)) ^ (k + 1) : ℂ)
      let u' : ℝ → ℂ := fun x => -(((k : ℂ) + 1) * ((Real.log (1 / x)) ^ k : ℂ) * (x : ℂ)⁻¹)
      let v : ℝ → ℂ := fun x => (x : ℂ) ^ s / s
      let v' : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1)
      have hu : ∀ x ∈ Set.uIcc ε 1, HasDerivAt u (u' x) x := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt hε.2)] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
        have hxne : x ≠ 0 := ne_of_gt hxpos
        have hinv : HasDerivAt (fun t : ℝ => 1 / t) (-(x ^ 2)⁻¹) x := by
          simpa using (hasDerivAt_inv hxne)
        have hlog : HasDerivAt (fun t : ℝ => Real.log (1 / t)) (-(x⁻¹)) x := by
          have h1 := hinv.log (ne_of_gt (div_pos zero_lt_one hxpos))
          have hsimp : -(x ^ 2)⁻¹ / (1 / x) = -(x⁻¹) := by field_simp [hxne]
          rwa [hsimp] at h1
        have hpow : HasDerivAt (fun t : ℝ => (Real.log (1 / t)) ^ (k + 1))
            (((k : ℝ) + 1) * (Real.log (1 / x)) ^ k * -(x⁻¹)) x := by
          simpa [Nat.cast_add, Nat.cast_one] using hlog.fun_pow (k + 1)
        have hcomp : HasDerivAt u ((((k : ℝ) + 1) * (Real.log (1 / x)) ^ k * -(x⁻¹) : ℝ) : ℂ) x := by
          have hc := hpow.ofReal_comp
          have hfn : (fun t : ℝ => (((Real.log (1 / t)) ^ (k + 1) : ℝ) : ℂ)) = u := by
            funext t; simp [u]
          rwa [hfn] at hc
        have hsimp : ((((k : ℝ) + 1) * (Real.log (1 / x)) ^ k * -(x⁻¹) : ℝ) : ℂ) = u' x := by
          simp only [u']
          push_cast
          ring
        rwa [hsimp] at hcomp
      have hv : ∀ x ∈ Set.uIcc ε 1, HasDerivAt v (v' x) x := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt hε.2)] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
        have hslit : (x : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; left; simp [hxpos]
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
          simpa using ((hasDerivAt_id (x : ℂ)).cpow_const (c := s) hslit).comp_ofReal
        have h2 := h1.div_const s
        have hsimp : s * (x : ℂ) ^ (s - 1) / s = v' x := mul_div_cancel_left₀ _ hs_ne
        rwa [hsimp] at h2
      have hu'_int : IntervalIntegrable u' volume ε 1 := by
        have hcont : ContinuousOn u' (Set.uIcc ε 1) := by
          rw [Set.uIcc_of_le (le_of_lt hε.2)]
          intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
          have h1 : ContinuousAt (fun t : ℝ => Real.log (1 / t)) x :=
            (Real.continuousAt_log (ne_of_gt (div_pos zero_lt_one hxpos))).comp
              (continuousAt_const.div continuousAt_id (ne_of_gt hxpos))
          have h2 : ContinuousAt (fun t : ℝ => ((Real.log (1 / t)) ^ k : ℂ)) x :=
            (Complex.continuous_ofReal.continuousAt.comp h1).pow k
          have h3 : ContinuousAt (fun t : ℝ => (t : ℂ)⁻¹) x :=
            (continuousAt_inv₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos))).comp
              Complex.continuous_ofReal.continuousAt
          exact ((continuousAt_const.mul h2).mul h3).neg.continuousWithinAt
        exact hcont.intervalIntegrable
      have hv'_int : IntervalIntegrable v' volume ε 1 := by
        have hcont : ContinuousOn v' (Set.uIcc ε 1) := by
          rw [Set.uIcc_of_le (le_of_lt hε.2)]
          intro x hx
          have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
          have hslit : (x : ℂ) ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff]; left; simp [hxpos]
          exact ((((hasDerivAt_id (x : ℂ)).cpow_const hslit).continuousAt).comp
            Complex.continuous_ofReal.continuousAt).continuousWithinAt
        exact hcont.intervalIntegrable
      have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
      have hu1 : u 1 = 0 := by simp [u]
      rw [hu1, zero_mul, zero_sub] at hibp
      have hlhs : ∫ x in ε..1, u x * v' x =
          ∫ x in ε..1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ (k + 1) : ℂ) := by
        apply intervalIntegral.integral_congr
        intro x _; simp only [u, v']; ring
      have hrhs : ∫ x in ε..1, u' x * v x =
          -((((k : ℂ) + 1) / s) * ∫ x in ε..1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt hε.2)] at hx
        have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
        have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hxpos)
        have hpow_eq : (x : ℂ) ^ s * (x : ℂ)⁻¹ = (x : ℂ) ^ (s - 1) := by
          rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxne, sub_eq_add_neg]
        simp only [u', v]
        calc -(((k : ℂ) + 1) * ((Real.log (1 / x)) ^ k : ℂ) * (x : ℂ)⁻¹) * ((x : ℂ) ^ s / s)
            = -((((k : ℂ) + 1) / s) * (((x : ℂ) ^ s * (x : ℂ)⁻¹) * ((Real.log (1 / x)) ^ k : ℂ))) := by ring
          _ = -((((k : ℂ) + 1) / s) * ((x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ))) := by rw [hpow_eq]
      rw [hlhs, hrhs, sub_neg_eq_add] at hibp
      exact hibp
    have hbdry0 : Tendsto (fun ε : ℝ => -(((Real.log (1 / ε)) ^ (k + 1) : ℂ) * ((ε : ℂ) ^ s / s)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      obtain ⟨C, hCnn, hC⟩ := log_inv_pow_le_rpow (k + 1) (show 0 < s.re / 2 by linarith)
      have hest : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ‖-(((Real.log (1 / ε)) ^ (k + 1) : ℂ) * ((ε : ℂ) ^ s / s))‖ ≤
            (C / ‖s‖) * ε ^ (s.re / 2) := by
        filter_upwards [hIoo] with ε hε
        rw [norm_neg, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hε.1 s]
        simp only [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg ((one_le_div hε.1).mpr (le_of_lt hε.2)))]
        have h1 := hC ε hε.1 (le_of_lt hε.2)
        have hmul : (Real.log (1 / ε)) ^ (k + 1) * (ε ^ s.re / ‖s‖) ≤
            (C * ε ^ (-(s.re / 2))) * (ε ^ s.re / ‖s‖) :=
          mul_le_mul_of_nonneg_right h1 (div_nonneg (Real.rpow_nonneg (le_of_lt hε.1) _) (norm_nonneg s))
        calc (Real.log (1 / ε)) ^ (k + 1) * (ε ^ s.re / ‖s‖)
            ≤ (C * ε ^ (-(s.re / 2))) * (ε ^ s.re / ‖s‖) := hmul
          _ = (C / ‖s‖) * (ε ^ (-(s.re / 2)) * ε ^ s.re) := by ring
          _ = (C / ‖s‖) * ε ^ (s.re / 2) := by
            rw [← Real.rpow_add hε.1]
            congr 2; ring
      have h0 : Tendsto (fun ε : ℝ => (C / ‖s‖) * ε ^ (s.re / 2))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
        have hc := ((Real.continuous_rpow_const (show 0 ≤ s.re / 2 by linarith)).continuousAt (x := 0)).tendsto
        rw [Real.zero_rpow (by linarith)] at hc
        simpa using (hc.mono_left nhdsWithin_le_nhds).const_mul (C / ‖s‖)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hest h0
    have hrhs_lim : Tendsto
        (fun ε : ℝ => -(((Real.log (1 / ε)) ^ (k + 1) : ℂ) * ((ε : ℂ) ^ s / s)) +
          (((k : ℂ) + 1) / s) * ∫ x in ε..1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((((k : ℂ) + 1) / s) * ∫ x in Set.Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * ((Real.log (1 / x)) ^ k : ℂ))) := by
      simpa using hbdry0.add (hlim_k.const_mul (((k : ℂ) + 1) / s))
    have heq := tendsto_nhds_unique hlim_succ (hrhs_lim.congr' (hibp_ev.mono fun _ h => h.symm))
    rw [heq, ← mellin_gPow_eq_integral_Ioc, ih]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp [hs_ne]
    ring

private lemma mellinConvergent_comp_mul_right_aux {f : ℝ → ℂ} {s : ℂ} {a : ℝ} (ha : 0 < a)
    (hf : MellinConvergent f s) : MellinConvergent (fun t : ℝ => f (t * a)) s := by
  unfold MellinConvergent at hf ⊢
  have heq : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f (t * a))
      (fun t : ℝ => (a : ℂ) ^ (1 - s) • (fun u : ℝ => (u : ℂ) ^ (s - 1) • f u) (a * t))
      (Set.Ioi 0) := by
    intro t ht
    dsimp only
    rw [mul_comm a t, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (le_of_lt ht) (le_of_lt ha), ← mul_smul]
    have hmul : (a : ℂ) ^ (1 - s) * ((t : ℂ) ^ (s - 1) * (a : ℂ) ^ (s - 1)) = (t : ℂ) ^ (s - 1) := by
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
      rw [mul_left_comm, ← Complex.cpow_add _ _ ha_ne]
      have : (1 - s) + (s - 1) = 0 := by ring
      rw [this, Complex.cpow_zero, mul_one]
    rw [hmul]
  rw [integrableOn_congr_fun heq measurableSet_Ioi]
  have hcomp : IntegrableOn (fun t : ℝ => (fun u : ℝ => (u : ℂ) ^ (s - 1) • f u) (a * t))
      (Set.Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => (u : ℂ) ^ (s - 1) • f u) 0 ha).mpr
      (by simpa [mul_zero] using hf)
  exact hcomp.smul ((a : ℂ) ^ (1 - s))

private lemma mellinConvergent_mulDiff {y : ℝ} (hy : 1 < y) {h : ℝ → ℝ} {s : ℂ}
    (hh : MellinConvergent (fun x : ℝ => (h x : ℂ)) s) :
    MellinConvergent (fun x : ℝ => (mulDiff y h x : ℂ)) s := by
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have h1 : MellinConvergent (fun x : ℝ => (h (x * y⁻¹) : ℂ)) s :=
    mellinConvergent_comp_mul_right_aux (inv_pos.mpr hypos) hh
  unfold MellinConvergent at h1 hh ⊢
  have hfun : (fun t : ℝ => (t : ℂ) ^ (s - 1) • (mulDiff y h t : ℂ)) =
      fun t : ℝ => (t : ℂ) ^ (s - 1) • (h (t * y⁻¹) : ℂ) - (t : ℂ) ^ (s - 1) • (h t : ℂ) := by
    funext t
    simp [mulDiff, div_eq_mul_inv]
    ring
  rw [hfun]
  exact h1.sub hh

private lemma mellin_mulDiff {y : ℝ} (hy : 1 < y) {h : ℝ → ℝ} {s : ℂ}
    (hh : MellinConvergent (fun x : ℝ => (h x : ℂ)) s) :
    mellin (fun x : ℝ => (mulDiff y h x : ℂ)) s =
      ((y : ℂ) ^ s - 1) * mellin (fun x : ℝ => (h x : ℂ)) s := by
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have h1 : MellinConvergent (fun x : ℝ => (h (x * y⁻¹) : ℂ)) s :=
    mellinConvergent_comp_mul_right_aux (inv_pos.mpr hypos) hh
  have hsub_mellin : mellin (fun x : ℝ => (mulDiff y h x : ℂ)) s =
      mellin (fun x : ℝ => (h (x * y⁻¹) : ℂ)) s - mellin (fun x : ℝ => (h x : ℂ)) s := by
    unfold mellin
    have hfun : (fun t : ℝ => (t : ℂ) ^ (s - 1) • (mulDiff y h t : ℂ)) =
        fun t : ℝ => (t : ℂ) ^ (s - 1) • (h (t * y⁻¹) : ℂ) - (t : ℂ) ^ (s - 1) • (h t : ℂ) := by
      funext t
      simp [mulDiff, div_eq_mul_inv]
      ring
    rw [hfun, integral_sub h1 hh]
  rw [hsub_mellin, mellin_comp_mul_right (fun x : ℝ => (h x : ℂ)) s (inv_pos.mpr hypos)]
  have hpow : ((y⁻¹ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    have harg : (y : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (le_of_lt hypos)]
      exact ne_of_lt Real.pi_pos
    rw [if_neg harg, Complex.cpow_neg, inv_inv]
  rw [smul_eq_mul, hpow]
  ring

private lemma mellin_mulDiff_iter_gPow {y : ℝ} (hy : 1 < y) (m k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x : ℝ => (((mulDiff y)^[m] (gPow k)) x : ℂ)) s ∧
    mellin (fun x : ℝ => (((mulDiff y)^[m] (gPow k)) x : ℂ)) s =
      ((y : ℂ) ^ s - 1) ^ m * ((Nat.factorial k : ℂ) / s ^ (k + 1)) := by
  induction m with
  | zero =>
    exact ⟨mellinConvergent_gPow k hs, by simpa using mellin_gPow_formula k hs⟩
  | succ m ih =>
    have hstep_fun : (fun x : ℝ => (((mulDiff y)^[m + 1] (gPow k)) x : ℂ)) =
        fun x => (mulDiff y ((mulDiff y)^[m] (gPow k)) x : ℂ) := by
      funext x
      rw [Function.iterate_succ_apply']
    rw [hstep_fun]
    refine ⟨mellinConvergent_mulDiff hy ih.1, ?_⟩
    rw [mellin_mulDiff hy ih.1, ih.2, pow_succ]
    ring

private lemma mellinSmooth_eq_formula {y : ℝ} (hy : 1 < y) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellinSmooth y k s = mellinFormula y k s := by
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs
  have hlog_ne : (Real.log y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos hy))
  have hfac_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  unfold mellinSmooth smoothF mellinFormula
  have hfun : (fun x : ℝ => ((((Real.log y) ^ k * (Nat.factorial k : ℝ))⁻¹ *
      ((mulDiff y)^[k] (gPow k) x) : ℝ) : ℂ)) =
      fun x => (((Real.log y : ℂ) ^ k * (Nat.factorial k : ℂ))⁻¹) •
        (((mulDiff y)^[k] (gPow k) x) : ℂ) := by
    funext x
    simp only [smul_eq_mul]
    push_cast
    rfl
  rw [hfun, mellin_const_smul, (mellin_mulDiff_iter_gPow hy k k hs).2, smul_eq_mul]
  rw [div_pow, mul_pow, pow_succ]
  field_simp [hs_ne, hlog_ne, hfac_ne]

/-! ### Part 3: Exact L^1 Error Formula -/

private lemma integrableOn_smoothF_Ioi {y : ℝ} (hy : 1 < y) (k : ℕ) :
    IntegrableOn (smoothF y k) (Set.Ioi (0 : ℝ)) volume := by
  have hm := (mellin_mulDiff_iter_gPow hy k k (s := 1) (by simp)).1
  unfold MellinConvergent at hm
  have hfun : (fun x : ℝ => (smoothF y k x : ℂ)) =
      fun x : ℝ => (((Real.log y : ℂ) ^ k * (Nat.factorial k : ℂ))⁻¹) *
        ((x : ℂ) ^ ((1 : ℂ) - 1) • (((mulDiff y)^[k] (gPow k) x) : ℂ)) := by
    funext x
    unfold smoothF
    simp only [sub_self, Complex.cpow_zero, one_smul]
    push_cast
    rfl
  have hc : IntegrableOn (fun x : ℝ => (smoothF y k x : ℂ)) (Set.Ioi (0 : ℝ)) volume := by
    rw [hfun]
    exact hm.const_mul _
  exact hc.re

private lemma integral_l1_error {y : ℝ} (hy : 1 < y) {k : ℕ} (_hk : 1 ≤ k) :
    ∫ x in Set.Ioi (0 : ℝ), |smoothF y k x - unitInd x| =
      ((y - 1) / Real.log y) ^ k - 1 := by
  have hprops := smoothF_properties_all hy k
  have habs : Set.EqOn (fun x => |smoothF y k x - unitInd x|)
      (fun x => smoothF y k x - unitInd x) (Set.Ioi (0 : ℝ)) := by
    intro x hx
    dsimp only
    by_cases h1 : x ≤ 1
    · rw [hprops.1 x hx h1, unitInd, if_pos ⟨hx, h1⟩, sub_self, abs_zero]
    · push Not at h1
      rw [unitInd, if_neg (by intro h; linarith [h.2]), sub_zero, abs_of_nonneg (hprops.2.2.1 x hx).1]
  have hint_ind : IntegrableOn unitInd (Set.Ioi (0 : ℝ)) volume := by
    have heq : Set.EqOn unitInd (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ))) (Set.Ioi 0) := by
      intro x hx
      by_cases h1 : x ≤ 1
      · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
        rw [unitInd, if_pos ⟨hx, h1⟩, Set.indicator_of_mem hxIoc]
      · push Not at h1
        rw [unitInd, if_neg (by intro h; linarith [h.2]), Set.indicator_of_notMem (by intro h; linarith [h.2])]
    rw [integrableOn_congr_fun heq measurableSet_Ioi, integrableOn_indicator_iff measurableSet_Ioc]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 := by
      ext x; simp
    rw [hinter]
    exact integrableOn_const (by simp)
  have hint_f := integrableOn_smoothF_Ioi hy k
  rw [setIntegral_congr_fun measurableSet_Ioi habs, integral_sub hint_f hint_ind]
  have hind_val : ∫ x in Set.Ioi (0 : ℝ), unitInd x = 1 := by
    have heq : Set.EqOn unitInd (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ))) (Set.Ioi 0) := by
      intro x hx
      by_cases h1 : x ≤ 1
      · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h1⟩
        rw [unitInd, if_pos ⟨hx, h1⟩, Set.indicator_of_mem hxIoc]
      · push Not at h1
        rw [unitInd, if_neg (by intro h; linarith [h.2]), Set.indicator_of_notMem (by intro h; linarith [h.2])]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioc]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 := by
      ext x; simp
    rw [hinter, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioc]
    simp
  have hf_val : ∫ x in Set.Ioi (0 : ℝ), smoothF y k x = ((y - 1) / Real.log y) ^ k := by
    have hm1 := mellinSmooth_eq_formula hy k (s := 1) (by simp)
    unfold mellinSmooth mellin mellinFormula at hm1
    simp only [sub_self, Complex.cpow_zero, one_smul, Complex.cpow_one, div_one, one_mul] at hm1
    have hcoe : ((∫ x in Set.Ioi (0 : ℝ), smoothF y k x : ℝ) : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ), (smoothF y k x : ℂ) := by
      exact (integral_ofReal).symm
    rw [← hcoe] at hm1
    apply Complex.ofReal_injective
    rw [hm1]
    push_cast
    rfl
  rw [hf_val, hind_val]

/-! ### Part 4: Derivative & Critical-Line Bound -/

private lemma hasDerivAt_mellinFormula {y : ℝ} (hy : 1 < y) (k : ℕ) {s : ℂ} (hs : s ≠ 0) :
    HasDerivAt (mellinFormula y k)
      (((Real.log y : ℂ) ^ k)⁻¹ *
        (-((k : ℂ) + 1) * s ^ (-((k + 2 : ℕ) : ℤ)) * ((y : ℂ) ^ s - 1) ^ k +
          s ^ (-((k + 1 : ℕ) : ℤ)) * ((k : ℂ) * ((y : ℂ) ^ s - 1) ^ (k - 1) *
            ((y : ℂ) ^ s * (Real.log y : ℂ))))) s := by
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hlog_ne : (Real.log y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos hy))
  have heq : mellinFormula y k = fun z : ℂ =>
      ((Real.log y : ℂ) ^ k)⁻¹ * (z ^ (-((k + 1 : ℕ) : ℤ)) * ((y : ℂ) ^ z - 1) ^ k) := by
    funext z
    unfold mellinFormula
    by_cases hz : z = 0
    · subst hz
      rw [zpow_neg, zpow_natCast, zero_pow (Nat.succ_ne_zero k)]
      simp
    · rw [div_pow, mul_pow, zpow_neg, zpow_natCast, pow_succ]
      field_simp [hz, hlog_ne]
  rw [heq]
  have h1 : HasDerivAt (fun z : ℂ => z ^ (-((k + 1 : ℕ) : ℤ)))
      (-((k : ℂ) + 1) * s ^ (-((k + 2 : ℕ) : ℤ))) s := by
    have hd := hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) s (Or.inl hs)
    have hexp : (-((k + 1 : ℕ) : ℤ) - 1) = -((k + 2 : ℕ) : ℤ) := by omega
    rw [hexp] at hd
    simpa [Int.cast_neg, Nat.cast_add, Nat.cast_one] using hd
  have h2 : HasDerivAt (fun z : ℂ => ((y : ℂ) ^ z - 1) ^ k)
      ((k : ℂ) * ((y : ℂ) ^ s - 1) ^ (k - 1) * ((y : ℂ) ^ s * (Real.log y : ℂ))) s := by
    have hyne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hypos)
    have hpow : HasDerivAt (fun z : ℂ => (y : ℂ) ^ z) ((y : ℂ) ^ s * Complex.log (y : ℂ)) s := by
      simpa using (hasDerivAt_id s).const_cpow (Or.inl hyne)
    have hlog_eq : Complex.log (y : ℂ) = (Real.log y : ℂ) := (Complex.ofReal_log (le_of_lt hypos)).symm
    rw [hlog_eq] at hpow
    have hsub := hpow.sub_const 1
    simpa using hsub.fun_pow k
  exact (h1.mul h2).const_mul _

private lemma deriv_mellinSmooth_eq_formula {y : ℝ} (hy : 1 < y) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    deriv (mellinSmooth y k) s = deriv (mellinFormula y k) s := by
  have hev : mellinSmooth y k =ᶠ[nhds s] mellinFormula y k := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact mellinSmooth_eq_formula hy k hz
  exact hev.deriv_eq

private lemma norm_deriv_mellinSmooth_le {y : ℝ} (hy : 1 < y) {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ ≤
      ((Real.log y) ^ k)⁻¹ *
        (((k : ℝ) + 1) * (y + 1) ^ k / t ^ (k + 2) +
         (k : ℝ) * (y + 1) ^ (k - 1) * y * Real.log y / t ^ (k + 1)) := by
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  have hs_re : 0 < s.re := by simp [s]
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re
  have hypos : 0 < y := lt_trans zero_lt_one hy
  have hlog_pos : 0 < Real.log y := Real.log_pos hy
  rw [deriv_mellinSmooth_eq_formula hy k hs_re, (hasDerivAt_mellinFormula hy k hs_ne).deriv]
  have hs_norm : t ≤ ‖s‖ := by
    have him : s.im = t := by simp [s]
    calc t = s.im := him.symm
      _ ≤ |s.im| := le_abs_self _
      _ ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hys_norm : ‖(y : ℂ) ^ s‖ = y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hypos s]
    have hre1 : s.re = 1 := by simp [s]
    rw [hre1, Real.rpow_one]
  have hsub_norm : ‖(y : ℂ) ^ s - 1‖ ≤ y + 1 := by
    calc ‖(y : ℂ) ^ s - 1‖ ≤ ‖(y : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = y + 1 := by rw [hys_norm, norm_one]
  have hterm1 : ‖-((k : ℂ) + 1) * s ^ (-((k + 2 : ℕ) : ℤ)) * ((y : ℂ) ^ s - 1) ^ k‖ ≤
      ((k : ℝ) + 1) * (y + 1) ^ k / t ^ (k + 2) := by
    rw [norm_mul, norm_mul, norm_neg, norm_zpow, zpow_neg, zpow_natCast, norm_pow]
    have hk1_norm : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      have : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hk1_norm]
    have hinv_le : (‖s‖ ^ (k + 2))⁻¹ ≤ (t ^ (k + 2))⁻¹ :=
      inv_anti₀ (pow_pos ht (k + 2)) (pow_le_pow_left₀ (le_of_lt ht) hs_norm (k + 2))
    have hpow_le : ‖(y : ℂ) ^ s - 1‖ ^ k ≤ (y + 1) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hsub_norm k
    calc ((k : ℝ) + 1) * (‖s‖ ^ (k + 2))⁻¹ * ‖(y : ℂ) ^ s - 1‖ ^ k
        ≤ ((k : ℝ) + 1) * (t ^ (k + 2))⁻¹ * (y + 1) ^ k := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) hpow_le
            (pow_nonneg (norm_nonneg _) k) (by positivity)
      _ = ((k : ℝ) + 1) * (y + 1) ^ k / t ^ (k + 2) := by ring
  have hterm2 : ‖s ^ (-((k + 1 : ℕ) : ℤ)) * ((k : ℂ) * ((y : ℂ) ^ s - 1) ^ (k - 1) *
      ((y : ℂ) ^ s * (Real.log y : ℂ)))‖ ≤
      (k : ℝ) * (y + 1) ^ (k - 1) * y * Real.log y / t ^ (k + 1) := by
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_zpow, zpow_neg, zpow_natCast, norm_pow,
      hys_norm, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlog_pos), Complex.norm_natCast]
    have hinv_le : (‖s‖ ^ (k + 1))⁻¹ ≤ (t ^ (k + 1))⁻¹ :=
      inv_anti₀ (pow_pos ht (k + 1)) (pow_le_pow_left₀ (le_of_lt ht) hs_norm (k + 1))
    have hpow_le : ‖(y : ℂ) ^ s - 1‖ ^ (k - 1) ≤ (y + 1) ^ (k - 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hsub_norm (k - 1)
    calc (‖s‖ ^ (k + 1))⁻¹ * ((k : ℝ) * ‖(y : ℂ) ^ s - 1‖ ^ (k - 1) * (y * Real.log y))
        ≤ (t ^ (k + 1))⁻¹ * ((k : ℝ) * (y + 1) ^ (k - 1) * (y * Real.log y)) := by
          refine mul_le_mul hinv_le ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg k)) (by positivity)
      _ = (k : ℝ) * (y + 1) ^ (k - 1) * y * Real.log y / t ^ (k + 1) := by ring
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlog_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg (le_of_lt hlog_pos) k))
  exact le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)

/-! ### Part 5: Closed-Form Upper Bound on the PNT Smoothing Objective -/

private lemma integral_Ioi_inv_pow {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, (t ^ (m + 1))⁻¹ = ((m : ℝ) * T ^ m)⁻¹ := by
  have hfun : ∀ t ∈ Set.Ioi T, (t ^ (m + 1))⁻¹ = t ^ (-((m + 1 : ℕ) : ℝ)) := by
    intro t ht
    rw [Real.rpow_neg (le_of_lt (lt_trans hT ht)), Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have hlt : -((m + 1 : ℕ) : ℝ) < -1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    push_cast
    linarith
  rw [integral_Ioi_rpow_of_lt hlt hT]
  have hexp : -((m + 1 : ℕ) : ℝ) + 1 = -(m : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_neg (le_of_lt hT), Real.rpow_natCast]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT_ne : T ^ m ≠ 0 := ne_of_gt (pow_pos hT m)
  field_simp [hm_ne, hT_ne]

private lemma integrableOn_Ioi_inv_pow {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t ^ (m + 1))⁻¹) (Set.Ioi T) volume := by
  have hfun : Set.EqOn (fun t : ℝ => (t ^ (m + 1))⁻¹)
      (fun t : ℝ => t ^ (-((m + 1 : ℕ) : ℝ))) (Set.Ioi T) := by
    intro t ht
    dsimp only
    rw [Real.rpow_neg (le_of_lt (lt_trans hT ht)), Real.rpow_natCast]
  rw [integrableOn_congr_fun hfun measurableSet_Ioi]
  have hlt : -((m + 1 : ℕ) : ℝ) < -1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    push_cast
    linarith
  exact integrableOn_Ioi_rpow_of_lt hlt hT

private lemma integral_Ioi_sub_div_pow {m : ℕ} (hm : 1 ≤ m) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ => (t - T) / t ^ (m + 2)) (Set.Ioi T) volume ∧
    ∫ t in Set.Ioi T, (t - T) / t ^ (m + 2) =
      1 / ((m : ℝ) * ((m : ℝ) + 1) * T ^ m) := by
  have hfun : Set.EqOn (fun t : ℝ => (t - T) / t ^ (m + 2))
      (fun t : ℝ => (t ^ (m + 1))⁻¹ - T * (t ^ (m + 2))⁻¹) (Set.Ioi T) := by
    intro t ht
    dsimp only
    have htne : t ≠ 0 := ne_of_gt (lt_trans hT ht)
    rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ]
    field_simp [htne]
  have hi1 : IntegrableOn (fun t : ℝ => (t ^ (m + 1))⁻¹) (Set.Ioi T) volume :=
    integrableOn_Ioi_inv_pow hm hT
  have hi2 : IntegrableOn (fun t : ℝ => T * (t ^ (m + 2))⁻¹) (Set.Ioi T) volume :=
    (integrableOn_Ioi_inv_pow (show 1 ≤ m + 1 by omega) hT).const_mul T
  refine ⟨(hi1.sub hi2).congr_fun hfun.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_sub hi1 hi2,
    integral_const_mul, integral_Ioi_inv_pow hm hT,
    integral_Ioi_inv_pow (show 1 ≤ m + 1 by omega) hT]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hT_ne : T ≠ 0 := ne_of_gt hT
  rw [pow_succ]
  push_cast
  field_simp [hm_ne, hm1_ne, hT_ne]
  ring

private lemma continuousOn_deriv_mellinSmooth_crit {y : ℝ} (hy : 1 < y) (k : ℕ) {T : ℝ} (_hT : 0 < T) :
    ContinuousOn (fun t : ℝ => ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T))
      (Set.Ioi T) := by
  let D : ℂ → ℂ := fun s =>
    ((Real.log y : ℂ) ^ k)⁻¹ *
      (-((k : ℂ) + 1) * s ^ (-((k + 2 : ℕ) : ℤ)) * ((y : ℂ) ^ s - 1) ^ k +
        s ^ (-((k + 1 : ℕ) : ℤ)) * ((k : ℂ) * ((y : ℂ) ^ s - 1) ^ (k - 1) *
          ((y : ℂ) ^ s * (Real.log y : ℂ))))
  have heq : Set.EqOn (fun t : ℝ => ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T))
      (fun t : ℝ => ‖D (1 + (t : ℂ) * Complex.I)‖ * (t - T)) (Set.Ioi T) := by
    intro t _
    have hs_re : 0 < (1 + (t : ℂ) * Complex.I).re := by simp
    dsimp only
    have hs_ne : (1 + (t : ℂ) * Complex.I) ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re
    rw [deriv_mellinSmooth_eq_formula hy k hs_re, (hasDerivAt_mellinFormula hy k hs_ne).deriv]
  rw [continuousOn_congr heq]
  intro t _
  have hs_ne : (1 + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have : (1 + (t : ℂ) * Complex.I).re = 0 := by rw [h0]; simp
    simp at this
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one hy))
  have hs_cont : ContinuousAt (fun u : ℝ => 1 + (u : ℂ) * Complex.I) t := by fun_prop
  have hz1 : ContinuousAt (fun z : ℂ => z ^ (-((k + 2 : ℕ) : ℤ))) (1 + (t : ℂ) * Complex.I) :=
    continuousAt_zpow₀ _ _ (Or.inl hs_ne)
  have hz2 : ContinuousAt (fun z : ℂ => z ^ (-((k + 1 : ℕ) : ℤ))) (1 + (t : ℂ) * Complex.I) :=
    continuousAt_zpow₀ _ _ (Or.inl hs_ne)
  have hypow : ContinuousAt (fun z : ℂ => (y : ℂ) ^ z) (1 + (t : ℂ) * Complex.I) :=
    ((hasDerivAt_id (1 + (t : ℂ) * Complex.I)).const_cpow (Or.inl hy_ne)).continuousAt
  have hD_cont : ContinuousAt D (1 + (t : ℂ) * Complex.I) := by
    unfold D
    exact continuousAt_const.mul
      (((continuousAt_const.mul hz1).mul ((hypow.sub continuousAt_const).pow k)).add
        (hz2.mul ((continuousAt_const.mul ((hypow.sub continuousAt_const).pow (k - 1))).mul
          (hypow.mul continuousAt_const))))
  have hD_comp : ContinuousAt (fun u : ℝ => D (1 + (u : ℂ) * Complex.I)) t :=
    ContinuousAt.comp (g := D) (f := fun u : ℝ => 1 + (u : ℂ) * Complex.I) hD_cont hs_cont
  exact (hD_comp.norm.mul (continuousAt_id.sub continuousAt_const)).continuousWithinAt

theorem OMA.solution : type_of% @OMA.S_mo_432914.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y k hy hk
    have hp := smoothF_properties_all hy k
    exact ⟨hp.1, fun x hx => smoothF_eq_zero_of_ge hy hk hx, hp.2.2.1, hp.2.2.2⟩
  · intro y k s hy _ hs
    exact mellinSmooth_eq_formula hy k hs
  · intro y k hy hk
    exact integral_l1_error hy hk
  · intro y k t hy hk ht
    exact norm_deriv_mellinSmooth_le hy hk ht
  · intro y k c T hy hk hc hT
    rw [integral_l1_error hy (by omega), mul_assoc c]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_of_lt hc))
    have hypos : 0 < y := lt_trans zero_lt_one hy
    have hlog_pos : 0 < Real.log y := Real.log_pos hy
    have hlog_ne : Real.log y ≠ 0 := ne_of_gt hlog_pos
    let A : ℝ := ((Real.log y) ^ k)⁻¹ * (((k : ℝ) + 1) * (y + 1) ^ k)
    let B : ℝ := ((Real.log y) ^ k)⁻¹ * ((k : ℝ) * (y + 1) ^ (k - 1) * y * Real.log y)
    have h1 := integral_Ioi_sub_div_pow (m := k) (by omega) hT
    have h2 := integral_Ioi_sub_div_pow (m := k - 1) (by omega) hT
    have hk_sub : (k - 1) + 2 = k + 1 := by omega
    rw [hk_sub] at h2
    let dom : ℝ → ℝ := fun t => A * ((t - T) / t ^ (k + 2)) + B * ((t - T) / t ^ (k + 1))
    have hdom_int : IntegrableOn dom (Set.Ioi T) volume :=
      (h1.1.const_mul A).add (h2.1.const_mul B)
    have hle_pt : ∀ t ∈ Set.Ioi T,
        ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T) ≤ dom t := by
      intro t ht
      have htpos : 0 < t := lt_trans hT ht
      have hsub_nn : 0 ≤ t - T := sub_nonneg.mpr (le_of_lt ht)
      have hbd := norm_deriv_mellinSmooth_le hy (k := k) (by omega) htpos
      calc ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T)
          ≤ (((Real.log y) ^ k)⁻¹ *
              (((k : ℝ) + 1) * (y + 1) ^ k / t ^ (k + 2) +
               (k : ℝ) * (y + 1) ^ (k - 1) * y * Real.log y / t ^ (k + 1))) * (t - T) :=
            mul_le_mul_of_nonneg_right hbd hsub_nn
        _ = dom t := by dsimp [dom, A, B]; ring
    have hlhs_int : IntegrableOn
        (fun t : ℝ => ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T))
        (Set.Ioi T) volume := by
      refine hdom_int.mono'
        ((continuousOn_deriv_mellinSmooth_crit hy k hT).aestronglyMeasurable measurableSet_Ioi) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      have hnn : 0 ≤ ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T) :=
        mul_nonneg (norm_nonneg _) (sub_nonneg.mpr (le_of_lt ht))
      rw [Real.norm_of_nonneg hnn]
      exact hle_pt t ht
    have hmono : ∫ t in Set.Ioi T,
          ‖deriv (mellinSmooth y k) (1 + (t : ℂ) * Complex.I)‖ * (t - T) ≤
        ∫ t in Set.Ioi T, dom t :=
      setIntegral_mono_on hlhs_int hdom_int measurableSet_Ioi hle_pt
    have hdom_eval : ∫ t in Set.Ioi T, dom t =
        ((y + 1) / Real.log y) ^ (k - 1) *
          ((y + 1) / ((k : ℝ) * Real.log y * T ^ k) +
           y / (((k : ℝ) - 1) * T ^ (k - 1))) := by
      change ∫ t in Set.Ioi T, (A * ((t - T) / t ^ (k + 2)) + B * ((t - T) / t ^ (k + 1))) = _
      rw [integral_add (h1.1.const_mul A) (h2.1.const_mul B),
        integral_const_mul, integral_const_mul, h1.2, h2.2]
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
        linarith
      have hT_ne : T ≠ 0 := ne_of_gt hT
      have hpow_y : (y + 1) ^ k = (y + 1) ^ (k - 1) * (y + 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have hpow_log : (Real.log y) ^ k = (Real.log y) ^ (k - 1) * Real.log y := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      dsimp [A, B]
      rw [hk_cast, hpow_y, hpow_log, div_pow]
      field_simp [hlog_ne, hk_ne, hk1_ne, hkm1_ne, hT_ne]
      ring
    exact le_trans hmono (le_of_eq hdom_eval)
