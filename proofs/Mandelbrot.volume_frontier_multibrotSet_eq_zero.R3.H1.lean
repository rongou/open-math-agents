import OMAReductions.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3

open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_multibrotSet_eq_zero_R3.H1 := by
  intro h n
  have orbit : ∀ (c : ℂ) (k : ℕ), (fun z : ℂ => z ^ n + (starRingEnd ℂ) c)^[k] 0 =
      (starRingEnd ℂ) ((fun z : ℂ => z ^ n + c)^[k] 0) := by
    intro c k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp only [map_add, map_pow]
  have hM : ∀ c : ℂ, (starRingEnd ℂ) c ∈ Mandelbrot.multibrotSet n ↔
      c ∈ Mandelbrot.multibrotSet n := by
    intro c
    simp only [Mandelbrot.multibrotSet, Set.mem_ofPred_eq,
      ← tendsto_norm_atTop_iff_cobounded, orbit, Complex.norm_conj]
  have hpre : (Complex.conjLIE.toHomeomorph : ℂ → ℂ) ⁻¹' Mandelbrot.multibrotSet n =
      Mandelbrot.multibrotSet n := by
    ext c
    simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toHomeomorph, Complex.conjLIE_apply]
    exact hM c
  have hF : ∀ c : ℂ, (starRingEnd ℂ) c ∈ frontier (Mandelbrot.multibrotSet n) ↔
      c ∈ frontier (Mandelbrot.multibrotSet n) := by
    intro c
    have key := Complex.conjLIE.toHomeomorph.preimage_frontier (Mandelbrot.multibrotSet n)
    rw [hpre] at key
    have hc : c ∈ (Complex.conjLIE.toHomeomorph : ℂ → ℂ) ⁻¹' frontier (Mandelbrot.multibrotSet n) ↔
        c ∈ frontier (Mandelbrot.multibrotSet n) := by
      rw [key]
    simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toHomeomorph,
      Complex.conjLIE_apply] at hc
    exact hc
  have hbound : ∀ m : ℕ, volume (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im}) ≤
      ENNReal.ofReal (1 / ((m : ℝ) + 1)) * (NNReal.pi : ENNReal) := by
    intro m
    obtain ⟨N, z, r, hr, hcov, hsum⟩ := h n m
    calc volume (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im})
        ≤ volume (⋃ i : Fin N, Metric.closedBall (z i) (r i)) := measure_mono hcov
      _ ≤ ∑ i : Fin N, volume (Metric.closedBall (z i) (r i)) :=
        measure_iUnion_fintype_le _ _
      _ = ∑ i : Fin N, ENNReal.ofReal (r i ^ 2) * (NNReal.pi : ENNReal) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.volume_closedBall, ENNReal.ofReal_pow (hr i)]
      _ = ENNReal.ofReal (∑ i : Fin N, r i ^ 2) * (NNReal.pi : ENNReal) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg (r i)]
      _ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) * (NNReal.pi : ENNReal) := by
        gcongr
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1)) * (NNReal.pi : ENNReal))
      atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ENNReal.ofReal_zero] at h0
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1)) * (NNReal.pi : ENNReal))
        atTop (𝓝 (0 * (NNReal.pi : ENNReal))) :=
      ENNReal.Tendsto.mul_const h0 (Or.inr ENNReal.coe_ne_top)
    rwa [zero_mul] at h1
  have hU : volume (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im}) = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim hbound)
  have hcover : frontier (Mandelbrot.multibrotSet n) ⊆
      (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im}) ∪
        Complex.conjLIE ⁻¹' (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im}) := by
    intro c hc
    by_cases him : 0 ≤ c.im
    · exact Or.inl ⟨hc, him⟩
    · refine Or.inr ?_
      show Complex.conjLIE c ∈ frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im}
      rw [Complex.conjLIE_apply]
      refine ⟨(hF c).2 hc, ?_⟩
      show 0 ≤ ((starRingEnd ℂ) c).im
      rw [Complex.conj_im]
      exact neg_nonneg.mpr (not_le.mp him).le
  have hU' : volume (Complex.conjLIE ⁻¹'
      (frontier (Mandelbrot.multibrotSet n) ∩ {c : ℂ | 0 ≤ c.im})) = 0 :=
    Complex.conjLIE.measurePreserving.quasiMeasurePreserving.preimage_null hU
  exact measure_mono_null hcover (measure_union_null hU hU')
