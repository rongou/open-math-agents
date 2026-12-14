import OMAReductions.R_Erdos945_erdos_945_variants_equivalence_R1

-- Credit: @mrcoven94
/-!
# Erdős 945, from a bounded exponent to a constant
Increasing the exponent by one leaves room for rounding both interval endpoints.
-/

open Filter Real Erdos945

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_equivalence_R1.H1 := by
  rintro ⟨O, hO, hF⟩
  obtain ⟨M₀, hM₀⟩ := hO.bound
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound : ∀ᶠ y : ℝ in atTop, (F y : ℝ) ≤ log y ^ M := by
    filter_upwards [hF, hM₀, tendsto_log_atTop.eventually_ge_atTop 1] with y hy ho hl
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at ho
    exact hy.trans (rpow_le_rpow_of_exponent_le hl ((le_abs_self _).trans
      (ho.trans (le_max_left _ _))))
  obtain ⟨A, hA⟩ := eventually_atTop.1 hbound
  let C := M + 1
  refine ⟨C, by unfold C; positivity, ?_⟩
  have hsmall : Tendsto (fun x : ℝ => log x ^ C / x) atTop (nhds 0) := by
    simpa only [rpow_one] using (isLittleO_log_rpow_rpow_atTop C one_pos).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop (max 2 ((2 : ℝ) ^ M + 3)),
    hsmall.eventually (gt_mem_nhds one_pos)] with x hAx hx hl hs
  obtain ⟨hl, hgap⟩ := max_le_iff.mp hl
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < log x := by linarith
  let y := x + log x ^ C
  have hxy : x ≤ y := le_add_of_nonneg_right (by positivity)
  have hlog : log y ≤ 2 * log x := by
    have hy : y ≤ 2 * x := by unfold y; linarith [(div_lt_iff₀ hx0).mp hs]
    refine (log_le_log (hx0.trans_le hxy) hy).trans ?_
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hlen : (F y : ℝ) + 2 ≤ log x ^ C := by
    have hb := (hA y (hAx.trans hxy)).trans
      (rpow_le_rpow (log_nonneg (by linarith : 1 ≤ y)) hlog hM)
    rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hl0.le] at hb
    rw [show C = M + 1 from rfl, rpow_add_one hl0.ne']
    linarith [mul_le_mul_of_nonneg_right hgap (rpow_nonneg hl0.le M),
      one_le_rpow (by linarith : 1 ≤ log x) hM]
  let n := ⌊x⌋₊
  let k := ⌊log x ^ C⌋₊ - 1
  have hk : F y < k := by
    have : F y + 2 ≤ ⌊log x ^ C⌋₊ := Nat.le_floor (by push_cast; exact hlen)
    omega
  have hend : (n : ℝ) + k ≤ y := add_le_add (Nat.floor_le hx0.le)
    ((Nat.cast_le.mpr (Nat.sub_le _ 1)).trans (Nat.floor_le (by positivity)))
  have hfail : ¬ Set.InjOn τ (Set.Ioc n (n + k)) := by
    intro hinj
    apply hk.not_ge
    unfold F
    refine le_csSup ⟨⌊y⌋₊, ?_⟩ ⟨n, hend, hinj⟩
    rintro j ⟨m, hm, -⟩
    exact Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg m)).trans hm)
  have hmem (a : ℕ) (ha : a ∈ Set.Ioc n (n + k)) : (a : ℝ) ∈ Set.Icc x y := by
    exact ⟨(Nat.lt_floor_add_one x).le.trans (by exact_mod_cast ha.1 : (n : ℝ) + 1 ≤ a),
      le_trans (by exact_mod_cast ha.2 : (a : ℝ) ≤ (n : ℝ) + k) hend⟩
  unfold Set.InjOn at hfail
  push Not at hfail
  obtain ⟨a, ha, b, hb, heq, hne⟩ := hfail
  exact ⟨a, b, hne, hmem a ha, hmem b hb, heq⟩
