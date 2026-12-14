import OMAStatements.S_mo_189314

/- Crux. For every n : ℕ, χ : Rn n → ℝ, v w : H n with (v, w) ∈ mGraph χ,
and s : ℝ with s < 1, powerNormSq χ s v ≤ ENNReal.ofReal (2 * (‖v‖ ^ 2 + ‖w‖ ^ 2)).
The two graph pairs (v, w) and (0, 0) bound the integrand at small and large t.
-/

open OMA.S_mo_189314 MeasureTheory
open scoped ENNReal ContDiff Topology

private lemma power_bound {n : ℕ} {χ : Rn n → ℝ} {v w : H n}
    (h : (v, w) ∈ mGraph χ) {s : ℝ} (hs : s < 1) :
    powerNormSq χ s v ≤ ENNReal.ofReal (2 * (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
  have hzero : ((0 : H n), (0 : H n)) ∈ mGraph χ := by
    apply subset_closure
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, Lp.coeFn_zero ℂ 2 volume, ?_⟩
    rw [show mTest χ (fun _ => 0) = 0 by funext x; simp [mTest]]
    exact Lp.coeFn_zero ℂ 2 volume
  have hsmall : powerGraph χ 1 v w := ⟨v, rfl, h⟩
  have hlarge : powerGraph χ 1 0 0 := ⟨0, rfl, hzero⟩
  let B := 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2)
  have hB : 0 ≤ B := by unfold B; positivity
  have ht_bound (t : ℝ) (ht : 0 < t) :
      kSq χ 1 v t ≤ ENNReal.ofReal B * ENNReal.ofReal (t / (1 + t)) := by
    rw [← ENNReal.ofReal_mul hB, ← mul_div_assoc]
    unfold kSq
    rcases le_total t 1 with h₁ | h₁
    · refine iInf_le_of_le v (iInf_le_of_le w (iInf_le_of_le hsmall ?_))
      apply ENNReal.ofReal_le_ofReal
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      rw [le_div_iff₀ (by positivity)]
      unfold B
      nlinarith [mul_nonneg (mul_nonneg ht.le (sq_nonneg ‖w‖)) (sub_nonneg.mpr h₁),
        mul_nonneg ht.le (sq_nonneg ‖v‖)]
    · refine iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le_of_le hlarge ?_))
      apply ENNReal.ofReal_le_ofReal
      simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      rw [le_div_iff₀ (by positivity)]
      unfold B
      nlinarith [mul_nonneg (sq_nonneg ‖v‖) (sub_nonneg.mpr h₁),
        mul_nonneg ht.le (sq_nonneg ‖w‖)]
  unfold powerNormSq
  rw [Nat.floor_eq_zero.mpr hs]
  apply ENNReal.div_le_of_le_mul
  unfold weightedIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [mul_left_comm]
  exact mul_le_mul_right (ht_bound t ht) _

private lemma lap_cont {n : ℕ} {f : Rn n → ℂ} (hf : ContDiff ℝ ∞ f) :
    Continuous (Laplacian.laplacian f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  let e := stdOrthonormalBasis ℝ (Rn n) i
  have hc : Continuous (fun x => iteratedFDeriv ℝ 2 f x) :=
    hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Rn n) ℂ ![e, e]).continuous.comp hc

private lemma test_pair {n : ℕ} {χ : Rn n → ℝ} (hχ : IsCutoff χ) :
    ∃ (u : Rn n → ℂ) (hu : MemLp u 2 volume) (w : H n),
      ContinuousAt u 0 ∧ u 0 = 1 ∧ (hu.toLp u, w) ∈ mGraph χ := by
  let u : Rn n → ℂ := fun x => χ x
  have hd : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hχ.1
  have hc : HasCompactSupport u :=
    hχ.2.1.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hu : MemLp u 2 volume := hd.continuous.memLp_of_hasCompactSupport hc
  have hg : ContDiff ℝ ∞ (fun x => u x * u x) := hd.mul hd
  have hm : Continuous (mTest χ u) :=
    hd.continuous.mul (hg.continuous.sub (lap_cont hg))
  have hs : HasCompactSupport (mTest χ u) :=
    hc.mul_right (f' := fun x => u x * u x - Laplacian.laplacian (fun y => u y * u y) x)
  have hw : MemLp (mTest χ u) 2 volume := hm.memLp_of_hasCompactSupport hs
  refine ⟨u, hu, hw.toLp _, hd.continuous.continuousAt, ?_, ?_⟩
  · simp [u, hχ.2.2.2.self_of_nhds]
  · apply subset_closure
    exact ⟨u, hd, hc, hu.coeFn_toLp, hw.coeFn_toLp⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_189314.main) := by
  intro h
  let b : ContDiffBump (0 : Rn 1) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : IsCutoff b :=
    ⟨b.contDiff, b.hasCompactSupport, fun _ => ⟨b.nonneg, b.le_one⟩, b.eventuallyEq_one⟩
  obtain ⟨C, hC, hineq⟩ := h 1 (by decide) b hb
  obtain ⟨u, hu, w, hcont, hu0, hgraph⟩ := test_pair hb
  let B := 2 * (‖hu.toLp u‖ ^ 2 + ‖w‖ ^ 2)
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨δ, hδ, hδ'⟩ := exists_between
    (show (0 : ℝ) < min (1 / 2) (C / (Real.sqrt B + 1)) by positivity)
  obtain ⟨hhalf, hfrac⟩ := lt_min_iff.mp hδ'
  have hs : (↑(1 : ℕ) : ℝ) / 4 + δ ^ 2 < 1 := by
    push_cast
    nlinarith
  have hq : powerNormSq b (↑(1 : ℕ) / 4 + δ ^ 2) (hu.toLp u) ≤ ENNReal.ofReal B :=
    power_bound hgraph hs
  have hlower := hineq (δ ^ 2) (sq_pos_of_pos hδ) u hu hcont
    (lt_of_le_of_lt hq ENNReal.ofReal_lt_top)
  have hupper := Real.sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq)
  rw [ENNReal.toReal_ofReal hB] at hupper
  rw [hu0, norm_one, mul_one, Real.rpow_neg (sq_nonneg δ), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hδ.le, ← div_eq_mul_inv] at hlower
  have hle := (div_le_iff₀ hδ).mp (hlower.trans hupper)
  have hlt := (lt_div_iff₀ (show 0 < Real.sqrt B + 1 by positivity)).mp hfrac
  nlinarith
