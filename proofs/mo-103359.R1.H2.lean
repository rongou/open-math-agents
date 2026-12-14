import OMAReductions.R_mo_103359_R1
open Real

-- Step mo-103359.R1.H2: hypothesis H2 of reduction mo-103359.R1
-- Credit: @sonyafarmer54-art
-- H2 := the change in normalization preserves any finite limit of nonnegative real gaps
--
-- Proof. Write a = log q, c = log p, u = (p - q) / a. From log (p / q) <= p / q - 1 we get
-- q (c - a) <= p - q, and a <= q. Hence 1 - u / c <= a / c <= 1, so a / c tends to 1 because u / c
-- tends to 0. Finally u * (a / c) - u / c <= p / c - q / a <= u * (a / c), and both bounds tend to
-- the limit of u.

theorem OMA.solution : OMA.R_mo_103359_R1.H2 := by
  intro p q α hq hp hpq hu
  -- pointwise facts about the two logarithms
  have key : ∀ i, 0 < log (q i) ∧ log (q i) ≤ log (p i) ∧
      q i * (log (p i) - log (q i)) ≤ p i - q i ∧ log (q i) ≤ q i ∧ 0 < q i := by
    intro i
    obtain ⟨h1, h2⟩ := hpq i
    have hq0 : 0 < q i := by linarith
    have hp0 : 0 < p i := by linarith
    refine ⟨log_pos h1, log_le_log hq0 h2, ?_, ?_, hq0⟩
    · have h3 : log (p i / q i) ≤ p i / q i - 1 :=
        log_le_sub_one_of_pos (div_pos hp0 hq0)
      rw [log_div hp0.ne' hq0.ne'] at h3
      have h4 : q i * (p i / q i - 1) = p i - q i := by
        field_simp
      calc q i * (log (p i) - log (q i)) ≤ q i * (p i / q i - 1) :=
            mul_le_mul_of_nonneg_left h3 hq0.le
        _ = p i - q i := h4
    · have h5 := log_le_sub_one_of_pos hq0
      linarith
  -- 1 / log p tends to 0, hence so does the gap times 1 / log p
  have hlogp : Filter.Tendsto (fun i => log (p i)) Filter.atTop Filter.atTop :=
    tendsto_log_atTop.comp hp
  have hw : Filter.Tendsto (fun i => 1 / log (p i)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlogp
  have huw : Filter.Tendsto (fun i => (p i - q i) / log (q i) * (1 / log (p i)))
      Filter.atTop (nhds 0) := by
    have h := hu.mul hw
    rwa [mul_zero] at h
  -- log q / log p tends to 1
  have hr : Filter.Tendsto (fun i => log (q i) / log (p i)) Filter.atTop (nhds 1) := by
    have lower : Filter.Tendsto
        (fun i => 1 - (p i - q i) / log (q i) * (1 / log (p i)))
        Filter.atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop (α := ℕ))).sub huw
      rwa [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds ?_ ?_
    · intro i
      dsimp only
      obtain ⟨ha, hac, hk, haq, hq0⟩ := key i
      have hc : 0 < log (p i) := lt_of_lt_of_le ha hac
      have hane := ha.ne'
      have hcne := hc.ne'
      have el : 1 - (p i - q i) / log (q i) * (1 / log (p i)) =
          (log (q i) * log (p i) - (p i - q i)) /
            (log (q i) * log (p i)) := by
        field_simp
      have er : log (q i) / log (p i) =
          (log (q i) * log (q i)) / (log (q i) * log (p i)) := by
        field_simp
      rw [el, er]
      apply div_le_div_of_nonneg_right _ (mul_pos ha hc).le
      nlinarith [mul_le_mul_of_nonneg_right haq (sub_nonneg.mpr hac), hk]
    · intro i
      dsimp only
      obtain ⟨ha, hac, hk, haq, hq0⟩ := key i
      exact (div_le_one (lt_of_lt_of_le ha hac)).mpr hac
  -- the two bounds for the squeeze
  have hur : Filter.Tendsto
      (fun i => (p i - q i) / log (q i) * (log (q i) / log (p i)))
      Filter.atTop (nhds α) := by
    have h := hu.mul hr
    rwa [mul_one] at h
  have hlow : Filter.Tendsto
      (fun i => (p i - q i) / log (q i) * (log (q i) / log (p i)) -
        (p i - q i) / log (q i) * (1 / log (p i)))
      Filter.atTop (nhds α) := by
    have h := hur.sub huw
    rwa [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hur ?_ ?_
  · intro i
    dsimp only
    obtain ⟨ha, hac, hk, haq, hq0⟩ := key i
    have hc : 0 < log (p i) := lt_of_lt_of_le ha hac
    have hane := ha.ne'
    have hcne := hc.ne'
    have el : (p i - q i) / log (q i) * (log (q i) / log (p i)) -
        (p i - q i) / log (q i) * (1 / log (p i)) =
        ((p i - q i) * log (q i) - (p i - q i)) /
          (log (q i) * log (p i)) := by
      field_simp
    have er : p i / log (p i) - q i / log (q i) =
        (p i * log (q i) - q i * log (p i)) /
          (log (q i) * log (p i)) := by
      field_simp
    rw [el, er]
    apply div_le_div_of_nonneg_right _ (mul_pos ha hc).le
    nlinarith [hk]
  · intro i
    dsimp only
    obtain ⟨ha, hac, hk, haq, hq0⟩ := key i
    have hc : 0 < log (p i) := lt_of_lt_of_le ha hac
    have hane := ha.ne'
    have hcne := hc.ne'
    have el : (p i - q i) / log (q i) * (log (q i) / log (p i)) =
        ((p i - q i) * log (q i)) / (log (q i) * log (p i)) := by
      field_simp
    have er : p i / log (p i) - q i / log (q i) =
        (p i * log (q i) - q i * log (p i)) /
          (log (q i) * log (p i)) := by
      field_simp
    rw [el, er]
    apply div_le_div_of_nonneg_right _ (mul_pos ha hc).le
    nlinarith [mul_le_mul_of_nonneg_left hac hq0.le]

