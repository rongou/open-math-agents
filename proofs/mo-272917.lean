import OMAStatements.S_mo_272917
open OMA.S_mo_272917 Filter MeasureTheory Set Function
open scoped Topology FourierTransform
namespace OMA

lemma swift_seq {D : Type*} [TopologicalSpace D] [Mul D] [Star D] [Norm D]
    (e : ℕ → D) (hl : ∀ x, Tendsto (fun n => e n * x) atTop (𝓝 x))
    (hr : ∀ x, Tendsto (fun n => x * e n) atTop (𝓝 x))
    (hp : ∀ n, ‖e n‖ ≤ 1 ∧ ∃ d : D, e n = star d * d) : IsSequentialApproximateUnit e := by
  exact ⟨{ tendsto_mul_left := hr, tendsto_mul_right := hl, neBot := inferInstance }, hp⟩

lemma swift_mul {D : Type*} [NonUnitalNormedRing D]
    {ι : Type*} {l : Filter ι} {d x : ι → D} {y : D}
    (hd : ∀ i, ‖d i‖ ≤ 1) (hx : Tendsto x l (𝓝 y))
    (hy : Tendsto (fun i => d i * y) l (𝓝 y)) : Tendsto (fun i => d i * x i) l (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx hy ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using hx.add hy)
  calc
    ‖d i * x i - y‖ = ‖d i * (x i - y) + (d i * y - y)‖ := by rw [mul_sub]; abel_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_right (hd i) (norm_nonneg (x i - y)))) le_rfl)

lemma swift_closed {D : Type*} [NonUnitalNormedRing D]
    {ι : Type*} {l : Filter ι} {d : ι → D} (hd : ∀ i, ‖d i‖ ≤ 1) :
    IsClosed {y | Tendsto (fun i => d i * y) l (𝓝 y)} := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  rw [Metric.mem_closure_iff] at hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨z, hz, hz'⟩ := hy (ε / 4) (by positivity)
  have hzlim := Metric.tendsto_nhds.mp hz (ε / 4) (by positivity)
  filter_upwards [hzlim] with i hi
  rw [dist_eq_norm] at hz' hi ⊢
  have h : ‖d i * (y - z)‖ ≤ ‖y - z‖ := (norm_mul_le _ _).trans (by simpa using mul_le_mul_of_nonneg_right (hd i) (norm_nonneg (y - z)))
  calc
    ‖d i * y - y‖ = ‖d i * (y - z) + ((d i * z - z) + -(y - z))‖ := by rw [mul_sub]; abel_nf
    _ ≤ ‖d i * (y - z)‖ + (‖d i * z - z‖ + ‖y - z‖) := by
      simpa only [norm_neg] using (norm_add_le (d i * (y - z)) _).trans
        (add_le_add le_rfl (norm_add_le (d i * z - z) (-(y - z))))
    _ < ε := by linarith

lemma swift_clm {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) : ∃ F : A →L[ℂ] B, ∀ x, F x = f x := by
  let L : A →ₗ[ℂ] B := ⟨⟨f, map_add f⟩, map_smul f⟩
  refine ⟨L.mkContinuous 1 ?_, fun _ => rfl⟩
  intro x
  change ‖f x‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le f x

lemma swift_cont {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) : Continuous f := by
  obtain ⟨F, hF⟩ := swift_clm f
  simpa only [funext hF] using F.continuous

lemma swift_inv_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv_atTop_zero.comp
  apply tendsto_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop N] with n hn
  change b ≤ (n : ℝ) + 1
  linarith [Nat.cast_le (α := ℝ).mpr hn]

lemma swift_avg_shift {A : Type*} [NonUnitalCStarAlgebra A] {α : ℝ → (A →⋆ₙₐ[ℂ] A)}
    (hα : IsFlow α) (t R : ℝ) (hR : 0 < R) (x : A) (hx : ‖x‖ ≤ 1) :
    ‖α t (R⁻¹ • (∫ s in 0..R, α s x)) - R⁻¹ • (∫ s in 0..R, α s x)‖ ≤ R⁻¹ * (2 * |t|) := by
  obtain ⟨F, hF⟩ := swift_clm (α t)
  have hi (a b : ℝ) : IntervalIntegrable (fun s => α s x) volume a b := (hα.2.2 x).intervalIntegrable a b
  rw [← hF]
  change ‖(F.restrictScalars ℝ) (R⁻¹ • (∫ s in 0..R, α s x)) - _‖ ≤ _
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  change R⁻¹ * ‖F (∫ s in 0..R, α s x) - _‖ ≤ _
  rw [← F.intervalIntegral_comp_comm (hi 0 R)]
  simp_rw [hF, ← hα.2.1, add_comm t]
  rw [intervalIntegral.integral_comp_add_right (fun s => α s x) t]
  simp only [zero_add]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
  have eqn : (∫ s in t..R+t, α s x) - (∫ s in 0..R, α s x) =
      (∫ s in R..R+t, α s x) - (∫ s in 0..t, α s x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (R+t))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 R) (hi R (R+t))
    calc _ = ((∫ s in 0..t, α s x) + (∫ s in t..R+t, α s x)) -
        ((∫ s in 0..R, α s x) + (∫ s in 0..t, α s x)) := by abel
      _ = _ := by rw [h1, ← h2]; abel
  rw [eqn]
  have hb (a b : ℝ) : ‖∫ s in a..b, α s x‖ ≤ |b - a| := by
    simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1) (f := fun s => α s x) (fun s _ => (NonUnitalStarAlgHom.norm_apply_le (α s) x).trans hx))
  have hRt := hb R (R+t)
  rw [add_sub_cancel_left] at hRt
  exact (norm_sub_le _ _).trans (by have q := hb 0 t; rw [sub_zero] at q; linarith)

lemma swift_avg_lim {A : Type*} [NonUnitalCStarAlgebra A] {α : ℝ → (A →⋆ₙₐ[ℂ] A)}
    (hα : IsFlow α) {e : ℕ → A} (he : IsSequentialApproximateUnit e) (R : ℝ) (hR : 0 < R) (x : A) :
    Tendsto (fun k => (R⁻¹ • (∫ s in 0..R, α s (e k))) * x) atTop (𝓝 x) := by
  let L := (ContinuousLinearMap.mul ℂ A).flip x
  have hl (s : ℝ) : Tendsto (fun k => α s (e k) * x) atTop (𝓝 x) := by
    obtain ⟨F, hF⟩ := swift_clm (α s)
    have h := F.continuous.continuousAt.tendsto.comp (he.1.tendsto_mul_right (α (-s) x))
    have h' : Tendsto (fun k => F (e k * α (-s) x)) atTop (𝓝 (F (α (-s) x))) := h
    have hs : α s (α (-s) x) = x := by rw [← hα.2.1, add_neg_cancel, hα.1]
    simpa only [hF, map_mul, hs] using h'
  let f (k : ℕ) (s : ℝ) := α s (e k) * x - x
  have hm k : Continuous (f k) := ((hα.2.2 (e k)).mul continuous_const).sub continuous_const
  have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 R)) := by infer_instance
  have hI : Tendsto (fun k => ∫ s in Ioc 0 R, f k s) atTop (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc 0 R))
      (f := fun _ => (0 : A)) (fun _ => 2 * ‖x‖)
      (Eventually.of_forall fun k => (hm k).aestronglyMeasurable)
      (Eventually.of_forall fun k => ae_of_all _ fun s => (norm_sub_le _ _).trans (by
        have hb := (norm_mul_le (α s (e k)) x).trans (mul_le_mul_of_nonneg_right ((NonUnitalStarAlgHom.norm_apply_le (α s) (e k)).trans (he.2 k).1) (norm_nonneg x))
        linarith))
      (integrable_const _) (ae_of_all _ fun s => by simpa [f] using (hl s).sub_const x)
    simpa using ht
  have heq (k : ℕ) : (R⁻¹ • (∫ s in 0..R, α s (e k))) * x - x = R⁻¹ • (∫ s in Ioc 0 R, f k s) := by
    rw [smul_mul_assoc]
    change R⁻¹ • L (∫ s in 0..R, α s (e k)) - x = _
    have h1 : IntervalIntegrable (fun s => α s (e k)) volume 0 R := (hα.2.2 (e k)).intervalIntegrable 0 R
    rw [← L.intervalIntegral_comp_comm h1]
    change R⁻¹ • (∫ s in 0..R, α s (e k) * x) - x = _
    rw [← intervalIntegral.integral_of_le hR.le]
    have h : Continuous (fun s => α s (e k) * x) := (hα.2.2 (e k)).mul continuous_const
    have h2 : IntervalIntegrable (fun s => α s (e k) * x) volume 0 R := h.intervalIntegrable 0 R
    have hc : IntervalIntegrable (fun _ : ℝ => x) volume 0 R := intervalIntegrable_const
    change _ = R⁻¹ • (∫ s in 0..R, α s (e k) * x - x)
    rw [intervalIntegral.integral_sub h2 hc,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have ht : Tendsto (fun k => (R⁻¹ • (∫ s in 0..R, α s (e k))) * x - x) atTop (𝓝 0) := by
    simpa only [heq, smul_zero] using hI.const_smul R⁻¹
  simpa only [sub_add_cancel, zero_add] using ht.add_const x

set_option maxHeartbeats 3000000 in
lemma swift_diag {A : Type*} [NonUnitalCStarAlgebra A] {α : ℝ → (A →⋆ₙₐ[ℂ] A)}
    {e : ℕ → A} (he : IsSequentialApproximateUnit e) (hα : IsFlow α) :
    ∃ a : ℕ → A, IsSequentialApproximateUnit a ∧ ∀ C : Set ℝ, IsCompact C →
      TendstoUniformlyOn (fun j t => α t (a j) - a j) (fun _ => (0 : A)) atTop C := by
  let R (n : ℕ) : ℝ := n + 1
  have hR n : 0 < R n := by dsimp [R]; positivity
  have hRlim : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := swift_inv_lim
  let d (n k : ℕ) : A := (R n)⁻¹ • (∫ s in 0..R n, α s (e k))
  have hnorm n k : ‖d n k‖ ≤ 1 := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R n) (C := 1)
      (f := fun s => α s (e k)) (fun s _ => (NonUnitalStarAlgHom.norm_apply_le (α s) (e k)).trans (he.2 k).1)
    simp only [one_mul, sub_zero, abs_of_pos (hR n)] at hb
    dsimp [d]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR n).le)]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hR n).le)).trans_eq (inv_mul_cancel₀ (hR n).ne')
  have hstar n k : star (d n k) = d n k := by
    obtain ⟨w, hw⟩ := (he.2 k).2
    have hes : star (e k) = e k := by rw [hw, star_mul, star_star]
    dsimp [d]
    rw [star_smul, star_trivial]
    congr 1
    have hi : IntervalIntegrable (fun s => α s (e k)) volume 0 (R n) := (hα.2.2 (e k)).intervalIntegrable 0 (R n)
    have h := ((starL ℝ : A ≃L[ℝ] A).toContinuousLinearMap).intervalIntegral_comp_comm hi
    simpa only [ContinuousLinearEquiv.coe_coe, starL_apply, ← map_star, hes] using h.symm
  have hk n : ∃ k, ∀ m ≤ n, ‖d n k * e m - e m‖ < (R n)⁻¹ := by
    have hevt (m : ℕ) : ∀ᶠ k in atTop, ‖d n k * e m - e m‖ < (R n)⁻¹ := by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (swift_avg_lim hα he (R n) (hR n) (e m)) _ (inv_pos.mpr (hR n))
    have hfinite (b : ℕ) : ∀ᶠ k in atTop, ∀ m ≤ b, ‖d n k * e m - e m‖ < (R n)⁻¹ := by
      induction b with
      | zero => exact (hevt 0).mono fun k hk m hm => Nat.eq_zero_of_le_zero hm ▸ hk
      | succ b ih =>
        filter_upwards [ih, hevt (b+1)] with k hk hlast m hm
        rcases lt_or_eq_of_le hm with h | rfl
        · exact hk m (Nat.lt_succ_iff.mp h)
        · exact hlast
    exact (hfinite n).exists
  choose k hk using hk
  let p n := d n (k n)
  have hp (x : A) : Tendsto (fun n => p n * x) atTop (𝓝 x) := by
    have ht m : Tendsto (fun n => p n * e m) atTop (𝓝 (e m)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop m).mono fun n hn => (hk n m hn).le) hRlim
    have hpclosed := swift_closed (l := atTop) (d := p) (fun n => hnorm n (k n))
    have hin m : e m * x ∈ {y | Tendsto (fun n => p n * y) atTop (𝓝 y)} := by
      change Tendsto (fun n => p n * (e m * x)) atTop (𝓝 (e m * x))
      simpa only [mul_assoc] using (ht m).mul_const x
    have ht' : Tendsto (fun m => e m * x) atTop (𝓝 x) := he.1.tendsto_mul_right x
    exact hpclosed.mem_of_tendsto ht' (Eventually.of_forall hin)
  let a n := star (p n) * p n
  have ha' n : a n = p n * p n := by rw [show a n = star (p n) * p n from rfl, hstar]
  have hlim (x : A) : Tendsto (fun n => a n * x) atTop (𝓝 x) := by
    simpa only [ha', mul_assoc] using swift_mul (d := p) (fun n => hnorm n (k n)) (hp x) (hp x)
  refine ⟨a, swift_seq a hlim (fun x => ?_) (fun n => ⟨?_, p n, rfl⟩), ?_⟩
  · simpa only [a, star_mul, star_star] using (hlim (star x)).star
  · rw [ha']; exact (norm_mul_le _ _).trans (mul_le_one₀ (hnorm n (k n)) (norm_nonneg _) (hnorm n (k n)))
  · intro C hC
    obtain ⟨M, hM⟩ := hC.isBounded.subset_closedBall (0 : ℝ)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hm := hRlim.mul_const (4 * M)
    simp only [zero_mul] at hm
    filter_upwards [Metric.tendsto_nhds.mp hm ε hε] with n hn t ht
    rw [dist_zero_right] at hn
    rw [dist_zero_left]
    have ht' : |t| ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM ht
    have hh := swift_avg_shift hα t (R n) (hR n) (e (k n)) (he.2 _).1
    have hp1 := hnorm n (k n)
    have hp2 := (NonUnitalStarAlgHom.norm_apply_le (α t) (p n)).trans hp1
    rw [ha', map_mul, show α t (p n) * α t (p n) - p n * p n = α t (p n) * (α t (p n) - p n) + (α t (p n) - p n) * p n by noncomm_ring]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) ?_
    have hx : ‖α t (p n) - p n‖ ≤ (R n)⁻¹ * (2 * M) := hh.trans (by gcongr)
    calc
      _ ≤ ‖α t (p n) - p n‖ + ‖α t (p n) - p n‖ := by
        simpa only [one_mul, mul_one] using add_le_add (mul_le_mul_of_nonneg_right hp2 (norm_nonneg (α t (p n) - p n))) (mul_le_mul_of_nonneg_left hp1 (norm_nonneg (α t (p n) - p n)))
      _ ≤ _ := add_le_add hx hx
      _ < ε := by
        rw [show (R n)⁻¹ * (2 * M) + (R n)⁻¹ * (2 * M) = (R n)⁻¹ * (4 * M) by ring]
        exact (Real.le_norm_self _).trans_lt hn

set_option maxHeartbeats 2000000 in
lemma swift_spectral : ∃ (G : ℕ → ZeroAtInftyContinuousMap ℝ ℂ) (g : ℕ → ℝ → ℂ),
    IsSequentialApproximateUnit G ∧ ∀ j, Continuous (g j) ∧ Integrable (g j) ∧
      (∀ ξ, G j ξ = FourierTransform.fourier (g j) ξ) ∧ HasCompactSupport (G j : ℝ → ℂ) := by
  let b (j : ℕ) : ContDiffBump (0 : ℝ) := ⟨j + 1, j + 2, by positivity, by linarith⟩
  let d (j : ℕ) (x : ℝ) : ℂ := (b j x : ℝ)
  have hd j : Continuous (d j) := Complex.continuous_ofReal.comp (b j).continuous
  have hdc j : HasCompactSupport (d j) := (b j).hasCompactSupport.mono (by
    intro x hx
    contrapose! hx
    exact notMem_support.mpr (Complex.ofReal_eq_zero.mpr (notMem_support.mp hx)))
  let D (j : ℕ) : ZeroAtInftyContinuousMap ℝ ℂ := ⟨⟨d j, hd j⟩, by
    intro s hs
    apply Filter.mem_cocompact.mpr
    refine ⟨tsupport (d j), hdc j, ?_⟩
    intro x hx
    change d j x ∈ s
    rw [image_eq_zero_of_notMem_tsupport hx]
    exact mem_of_mem_nhds hs⟩
  let G (j : ℕ) := star (D j) * D j
  have hG j x : G j x = d j x * d j x := by
    change star ((b j x : ℝ) : ℂ) * ((b j x : ℝ) : ℂ) = _
    simp [d]
  have hdx j x : ‖d j x‖ ≤ 1 := by
    simpa [d, Real.norm_eq_abs, abs_of_nonneg (b j).nonneg] using (b j).le_one (x := x)
  have hGx j x : ‖G j x‖ ≤ 1 := by
    rw [hG, norm_mul]
    exact mul_le_one₀ (hdx j x) (norm_nonneg _) (hdx j x)
  have hG₁ j : ‖G j‖ ≤ 1 := (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).2 (hGx j)
  have hc j : HasCompactSupport (G j : ℝ → ℂ) := (hdc j).mono (by
    intro x hx
    contrapose! hx
    simp [hG, notMem_support.mp hx])
  have hs j : ContDiff ℝ (↑(⊤ : ℕ∞)) (G j : ℝ → ℂ) := by
    rw [show (G j : ℝ → ℂ) = fun x => d j x * d j x from funext (hG j)]
    exact (Complex.ofRealCLM.contDiff.comp (b j).contDiff).mul (Complex.ofRealCLM.contDiff.comp (b j).contDiff)
  let q j := (hc j).toSchwartzMap (hs j)
  let p j := FourierTransformInv.fourierInv (q j)
  have hl (f : ZeroAtInftyContinuousMap ℝ ℂ) : Tendsto (fun j => G j * f) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hf : ∀ᶠ x : ℝ in cocompact ℝ, ‖f x‖ < ε / 3 := by
      simpa [Metric.mem_ball, dist_zero_right] using f.zero_at_infty' (Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < ε / 3))
    obtain ⟨K, hK, hk⟩ := Filter.mem_cocompact.mp hf
    obtain ⟨N, hN⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_gt N
    refine ⟨n, fun j hj => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (show 0 ≤ 2 * (ε / 3) by positivity)).2 ?_) (by linarith)
    intro x
    change ‖G j x * f x - f x‖ ≤ _
    by_cases hx : x ∈ K
    · have hb : b j x = 1 := (b j).one_of_mem_closedBall (le_trans (hN hx) (by change N ≤ (j : ℝ) + 1; exact by linarith [Nat.cast_le (α := ℝ).mpr hj]))
      simp [hG, d, hb, show 0 ≤ ε / 3 by positivity]
    · have hfx : ‖f x‖ < ε / 3 := hk hx
      exact (norm_sub_le _ _).trans (by rw [norm_mul]; nlinarith [hGx j x, norm_nonneg (f x)])
  refine ⟨G, fun j => ⇑(p j), swift_seq G hl (fun f => ?_) (fun j => ⟨hG₁ j, D j, rfl⟩),
    fun j => ⟨(p j).continuous, (p j).integrable, ?_, hc j⟩⟩
  · simpa only [mul_comm f] using hl f
  · intro ξ
    rw [← SchwartzMap.fourier_coe]
    change q j ξ = _
    rw [show FourierTransform.fourier (p j) = q j from by simp [p]]

lemma swift_int {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (F : ℝ → H →L[ℂ] H) (v : ℝ → ℝ) (hv : Integrable v)
    (hF : ∀ x : H, Continuous (fun t => F t x)) (hb : ∀ t, ‖F t‖ ≤ v t) :
    ∃ T, IsIntegratedOperator F T ∧ ‖T‖ ≤ ∫ t, v t := by
  have hI x : Integrable (fun t => F t x) := by
    apply (hv.mul_const ‖x‖).mono' (hF x).aestronglyMeasurable
    exact ae_of_all _ fun t => ((F t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg x))
  have hL x : ‖∫ t, F t x‖ ≤ (∫ t, v t) * ‖x‖ := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_mul_const]
    exact integral_mono (hI x).norm (hv.mul_const _) (fun t => ((F t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg x)))
  let L : H →ₗ[ℂ] H := {
    toFun := fun x => ∫ t, F t x
    map_add' := fun x y => by simp only [map_add, integral_add (hI x) (hI y)]
    map_smul' := fun c x => by simp [integral_smul] }
  exact ⟨L.mkContinuous _ hL, fun _ => rfl, L.mkContinuous_norm_le (integral_nonneg fun t => (norm_nonneg _).trans (hb t)) hL⟩

lemma swift_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {F : ℝ → H →L[ℂ] H} {T : H →L[ℂ] H} (hT : IsIntegratedOperator F T)
    (v : ℝ → ℝ) (hv : Integrable v)
    (hF : ∀ x : H, Continuous (fun t => F t x)) (hb : ∀ t, ‖F t‖ ≤ v t) :
    ‖T‖ ≤ ∫ t, v t := by
  obtain ⟨S, hS, hSb⟩ := swift_int F v hv hF hb
  have : T = S := ContinuousLinearMap.ext fun x => (hT x).trans (hS x).symm
  rwa [this]

lemma swift_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) : ‖U‖ ≤ 1 := by
  have hs : star U * U = 1 := (Unitary.mem_iff.mp hU).1
  have h := congrArg norm hs
  rw [CStarRing.norm_star_mul_self] at h
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simp
  nlinarith [norm_nonneg U]

section
variable {A H : Type*} [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {α : ℝ → A →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {U : ℝ → (H →L[ℂ] H)}

lemma swift_comm (hU : IsCovariant α π U) (hα : IsFlow α) (a : A)
    {g : ℝ → ℂ} (hg : Continuous g) (hgi : Integrable g)
    {T : H →L[ℂ] H} (hT : IsIntegratedOperator (fun t => g t • U t) T) :
    ‖π a * T - T * π a‖ ≤ ∫ t, ‖g t‖ * ‖α t a - a‖ := by
  have hn t := swift_unitary (hU.2.1 t)
  have hI (x : H) : Integrable (fun t => g t • U t x) := by
    refine (hgi.norm.mul_const ‖x‖).mono' (hg.smul (hU.2.2.2.2.1 x)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_smul]
    gcongr
    exact ((U t).le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (hn t) (norm_nonneg x))
  have heq t : U t * π a = π (α t a) * U t := by
    rw [← hU.2.2.2.2.2, mul_assoc, (Unitary.mem_iff.mp (hU.2.1 t)).1, mul_one]
  have hFc (x : H) : Continuous (fun t => (g t • (π (a - α t a) * U t)) x) := by
    change Continuous (fun t => g t • π (a - α t a) (U t x))
    exact hg.smul (((swift_cont π).comp (continuous_const.sub (hα.2.2 a))).clm_apply (hU.2.2.2.2.1 x))
  have hbound (t : ℝ) : ‖g t • (π (a - α t a) * U t)‖ ≤ ‖g t‖ * ‖α t a - a‖ := by
    rw [norm_smul]
    gcongr
    exact (norm_mul_le _ _).trans (by rw [← norm_sub_rev]; calc
      ‖π (a - α t a)‖ * ‖U t‖ ≤ ‖π (a - α t a)‖ * 1 := mul_le_mul_of_nonneg_left (hn t) (norm_nonneg _)
      _ ≤ _ := by simpa using NonUnitalStarAlgHom.norm_apply_le π (a - α t a))
  have hv : Integrable (fun t => ‖g t‖ * ‖α t a - a‖) := by
    refine (hgi.norm.mul_const (2 * ‖a‖)).mono' (hg.norm.mul ((hα.2.2 a).sub continuous_const).norm).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le _ _).trans (by rw [two_mul]; gcongr; exact NonUnitalStarAlgHom.norm_apply_le _ _)
  apply swift_bound (F := fun t => g t • (π (a - α t a) * U t)) _ _ hv hFc hbound
  intro x
  change π a (T x) - T (π a x) = _
  rw [hT x, hT (π a x)]
  change π a (∫ t, g t • U t x) - (∫ t, g t • U t (π a x)) = _
  rw [← (π a).integral_comp_comm (hI x)]
  rw [← integral_sub ((π a).integrable_comp (hI x)) (hI (π a x))]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  have ht := congrArg (fun L : H →L[ℂ] H => L x) (heq t)
  change U t (π a x) = π (α t a) (U t x) at ht
  change π a (g t • U t x) - g t • U t (π a x) = g t • π (a - α t a) (U t x)
  simp only [map_smul, ht, map_sub, ContinuousLinearMap.sub_apply, smul_sub]

lemma swift_final_seq (hα : IsFlow α) {e : ℕ → A} (he : IsSequentialApproximateUnit e)
    (hi : ∀ C : Set ℝ, IsCompact C → TendstoUniformlyOn (fun j t => α t (e j) - e j) (fun _ => (0 : A)) atTop C)
    {g : ℕ → ℝ → ℂ} (hg : ∀ j, Continuous (g j) ∧ Integrable (g j))
    {T : ℕ → H →L[ℂ] H}
    (hc : ∀ j n, ‖π (e n) * T j - T j * π (e n)‖ ≤ ∫ t, ‖g j t‖ * ‖α t (e n) - e n‖) :
    ∃ a : ℕ → A, IsSequentialApproximateUnit a ∧
      (∀ C : Set ℝ, IsCompact C → TendstoUniformlyOn (fun j t => α t (a j) - a j) (fun _ => (0 : A)) atTop C) ∧
      Tendsto (fun j => ‖π (a j) * T j - T j * π (a j)‖) atTop (𝓝 0) := by
  have hh j : Tendsto (fun n => ‖π (e n) * T j - T j * π (e n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (hc j) ?_
    have hlim t : Tendsto (fun n => ‖g j t‖ * ‖α t (e n) - e n‖) atTop (𝓝 0) := by
      have h := (hi {t} isCompact_singleton).tendsto_at (mem_singleton t)
      simpa using h.norm.const_mul ‖g j t‖
    have hm n : Continuous (fun t => ‖g j t‖ * ‖α t (e n) - e n‖) := (hg j).1.norm.mul ((hα.2.2 (e n)).sub continuous_const).norm
    have hb n t : ‖‖g j t‖ * ‖α t (e n) - e n‖‖ ≤ ‖g j t‖ * 2 := by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (norm_sub_le _ _).trans (by linarith [NonUnitalStarAlgHom.norm_apply_le (α t) (e n), (he.2 n).1])
    simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
      (Eventually.of_forall fun n => (hm n).aestronglyMeasurable) (Eventually.of_forall fun n => ae_of_all _ (hb n))
      ((hg j).2.norm.mul_const 2) (ae_of_all _ hlim)
  have hex j : ∃ n, j ≤ n ∧ ‖π (e n) * T j - T j * π (e n)‖ < ((j : ℝ) + 1)⁻¹ := by
    have hhj := Metric.tendsto_nhds.mp (hh j) (((j : ℝ) + 1)⁻¹) (by positivity)
    exact ((eventually_ge_atTop j).and (hhj.mono fun n hn => by simpa [dist_zero_right] using hn)).exists
  choose N hN using hex
  have hNlim : Tendsto N atTop atTop := tendsto_atTop.2 fun n => (eventually_ge_atTop n).mono fun j hj => hj.trans (hN j).1
  refine ⟨e ∘ N, swift_seq _ (fun x => ?_) (fun x => ?_) (fun n => he.2 (N n)), ?_, ?_⟩
  · exact (show Tendsto (fun n => e n * x) atTop (𝓝 x) from he.1.tendsto_mul_right x).comp hNlim
  · exact (show Tendsto (fun n => x * e n) atTop (𝓝 x) from he.1.tendsto_mul_left x).comp hNlim
  · intro C hC
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => hNlim.eventually (Metric.tendstoUniformlyOn_iff.mp (hi C hC) ε hε)
  · exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (hN j).2.le) swift_inv_lim

lemma swift_cov_fun (hUc : ∀ x, Continuous (fun t => U t x)) (f : ℝ → A) (hf : Continuous f) (x : H) :
    Continuous (fun t => (π (f t) * U t) x) :=
  ((swift_cont π).comp hf).clm_apply (hUc x)

lemma swift_cov_bound (hU : ∀ t, ‖U t‖ ≤ 1) (f : ℝ → A) (t : ℝ) :
    ‖π (f t) * U t‖ ≤ ‖f t‖ := (norm_mul_le _ _).trans (by
      calc ‖π (f t)‖ * ‖U t‖ ≤ ‖π (f t)‖ * 1 := mul_le_mul_of_nonneg_left (hU t) (norm_nonneg _)
           _ ≤ _ := by simpa using NonUnitalStarAlgHom.norm_apply_le π (f t))

lemma swift_cov_integrable (hU : ∀ t, ‖U t‖ ≤ 1) (hUc : ∀ x, Continuous (fun t => U t x))
    (q : ℝ → A) (hqc : Continuous q) (hq : Integrable q) (x : H) :
    Integrable (fun t => (π (q t) * U t) x) := by
  refine (hq.norm.mul_const ‖x‖).mono' (swift_cov_fun (π := π) hUc q hqc x).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  exact ((π (q t) * U t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (swift_cov_bound hU q t) (norm_nonneg _))

set_option maxHeartbeats 2000000 in
lemma swift_right_trans (hU : ∀ t, ‖U t‖ ≤ 1)
    (hUm : ∀ s t, U (s + t) = U s * U t) (hUc : ∀ x, Continuous (fun t => U t x))
    (f : CompactlySupportedContinuousMap ℝ A) {S : H →L[ℂ] H}
    (hS : IsIntegratedOperator (fun t => π (f t) * U t) S) :
    Tendsto (fun t => S * U t) (𝓝 0) (𝓝 S) := by
  let F (s t : ℝ) := f (t - s) - f t
  have hfi : Integrable (f : ℝ → A) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hFc s : Continuous (F s) := (f.continuous.comp (continuous_id.sub continuous_const)).sub f.continuous
  have hn s : Integrable (fun t => ‖F s t‖) := ((hfi.comp_sub_right s).sub hfi).norm
  have hshift (s : ℝ) : IsIntegratedOperator (fun t => π (F s t) * U t) (S * U s - S) := by
    intro x
    change S (U s x) - S x = _
    rw [hS (U s x), hS x]
    let W (t : ℝ) := (π (f (t-s)) * U t) x
    have heq (t : ℝ) : (π (f t) * U t) (U s x) = W (t+s) := by
      simp only [W, add_sub_cancel_right, hUm, ContinuousLinearMap.mul_apply]
    simp only [heq, integral_add_right_eq_self]
    have hw : Integrable W := swift_cov_integrable (π := π) hU hUc (fun t => f (t-s))
      (f.continuous.comp (continuous_id.sub continuous_const)) (hfi.comp_sub_right s) x
    have hf' : Integrable (fun t => (π (f t) * U t) x) :=
      swift_cov_integrable (π := π) hU hUc (f : ℝ → A) f.continuous hfi x
    rw [← integral_sub hw hf']
    apply integral_congr_ae
    exact ae_of_all _ fun t => by simp [F, W, sub_mul]
  have hl : Tendsto (fun s => ∫ t, ‖F s t‖) (𝓝 0) (𝓝 0) := by
    obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    let K := Metric.closedBall (0 : ℝ) (R + 1)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKi : Integrable (K.indicator (fun _ => 2 * M)) :=
      (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
    have hb : ∀ᶠ s : ℝ in 𝓝 0, ∀ᵐ t : ℝ, ‖‖F s t‖‖ ≤ K.indicator (fun _ => 2 * M) t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 by norm_num)] with s hs
      refine ae_of_all _ fun t => ?_
      rw [norm_norm]
      by_cases ht : t ∈ K
      · simp only [indicator_of_mem ht]; exact (norm_sub_le _ _).trans (by linarith [hM (t-s), hM t])
      · have ht1 : t ∉ tsupport (f : ℝ → A) := by
          intro h
          apply ht
          change dist t 0 ≤ R + 1
          exact (show dist t 0 ≤ R from hR h).trans (by linarith)
        have ht2 : t - s ∉ tsupport (f : ℝ → A) := by
          intro h
          apply ht
          have h1 := hR h
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          rw [Metric.mem_ball, dist_zero_right] at hs
          change dist t 0 ≤ R + 1
          rw [dist_zero_right, show t = (t-s)+s by ring]
          exact (norm_add_le _ _).trans (by linarith)
        simp [F, indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport ht1, image_eq_zero_of_notMem_tsupport ht2]
    have hlim t : Tendsto (fun s => ‖F s t‖) (𝓝 0) (𝓝 0) := by
      have h : Continuous (fun s => ‖F s t‖) := ((f.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
      simpa [F] using (h.continuousAt (x := (0 : ℝ))).tendsto
    simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
      (Eventually.of_forall fun s => (hFc s).norm.aestronglyMeasurable) hb hKi (ae_of_all _ hlim)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => swift_bound (hshift s) _ (hn s)
    (swift_cov_fun hUc _ (hFc s)) (swift_cov_bound hU _)) hl

lemma swift_left_coeff {e : ℕ → A} (he : IsSequentialApproximateUnit e)
    (hU : ∀ t, ‖U t‖ ≤ 1) (hUc : ∀ x, Continuous (fun t => U t x))
    (f : CompactlySupportedContinuousMap ℝ A) {S : H →L[ℂ] H}
    (hS : IsIntegratedOperator (fun t => π (f t) * U t) S) :
    Tendsto (fun n => π (e n) * S) atTop (𝓝 S) := by
  let F (n : ℕ) (t : ℝ) := e n * f t - f t
  have hFc n : Continuous (F n) := (continuous_const.mul f.continuous).sub f.continuous
  have hFn n t : ‖F n t‖ ≤ 2 * ‖f t‖ := by
    have hb := (norm_mul_le (e n) (f t)).trans (mul_le_mul_of_nonneg_right (he.2 n).1 (norm_nonneg (f t)))
    exact (norm_sub_le _ _).trans (by linarith)
  have hfi : Integrable (f : ℝ → A) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hmaj : Integrable (fun t => 2 * ‖f t‖) := hfi.norm.const_mul 2
  have hI (x : H) : Integrable (fun t => (π (f t) * U t) x) :=
    swift_cov_integrable hU hUc _ f.continuous hfi x
  have hLn (n : ℕ) : IsIntegratedOperator (fun t => π (F n t) * U t) (π (e n) * S - S) := by
    intro x
    change π (e n) (S x) - S x = _
    rw [hS x, ← (π (e n)).integral_comp_comm (hI x), ← integral_sub ((π (e n)).integrable_comp (hI x)) (hI x)]
    exact integral_congr_ae (ae_of_all _ (fun t => by simp [F, sub_mul]))
  have hlim t : Tendsto (fun n => ‖F n t‖) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => e n * f t) atTop (𝓝 (f t)) := he.1.tendsto_mul_right _
    simpa [F] using (hh.sub_const (f t)).norm
  have hlimI : Tendsto (fun n => ∫ t, ‖F n t‖) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
      (Eventually.of_forall fun n => (hFc n).norm.aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun t => by simpa using hFn n t) hmaj (ae_of_all _ hlim)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlimI
  intro n
  exact swift_bound (hLn n) _ (hmaj.mono' (hFc n).norm.aestronglyMeasurable (ae_of_all _ fun t => by simpa using hFn n t))
    (swift_cov_fun hUc _ (hFc n)) (swift_cov_bound hU _)
end

lemma swift_bumps : ∃ k : ℕ → ℝ → ℝ, ∀ n, Continuous (k n) ∧ HasCompactSupport (k n) ∧ Integrable (k n) ∧
    (∀ t, 0 ≤ k n t) ∧ (∫ t, k n t) = 1 ∧ ∀ t, k n t ≠ 0 → ‖t‖ < ((n : ℝ) + 1)⁻¹ := by
  let b (n : ℕ) : ContDiffBump (0 : ℝ) := ⟨((n : ℝ) + 1)⁻¹ / 2, ((n : ℝ) + 1)⁻¹, by positivity, by linarith [show 0 < ((n : ℝ) + 1)⁻¹ by positivity]⟩
  refine ⟨fun n => (b n).normed volume, fun n => ⟨(b n).continuous_normed, (b n).hasCompactSupport_normed, (b n).integrable_normed, (b n).nonneg_normed, (b n).integral_normed, ?_⟩⟩
  intro t ht
  have hh : t ∈ support ((b n).normed volume) := ht
  rw [(b n).support_normed_eq] at hh
  simpa [b, Metric.mem_ball, dist_zero_right] using hh

lemma swift_bump_lim {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {k : ℕ → ℝ → ℝ} (hk : ∀ n, Integrable (k n) ∧ (∀ t, 0 ≤ k n t) ∧ (∫ t, k n t) = 1 ∧ ∀ t, k n t ≠ 0 → ‖t‖ < ((n : ℝ) + 1)⁻¹)
    {F : ℝ → H →L[ℂ] H} {T : ℕ → H →L[ℂ] H}
    (hi : ∀ n x, Integrable (fun t => k n t • F t x))
    (hT : ∀ n, IsIntegratedOperator (fun t => k n t • F t) (T n))
    {S : H →L[ℂ] H} (hS : Tendsto F (𝓝 0) (𝓝 S)) :
    Tendsto T atTop (𝓝 S) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhds_nhds.mp hS (ε / 2) (by positivity)
  have hnδ : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < δ :=
    (Metric.tendsto_nhds.mp swift_inv_lim δ hδ).mono (fun n hn => by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hn; exact hn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnδ
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hv t : ‖k n t • (F t - S)‖ ≤ k n t * (ε / 2) := by
    by_cases ht : k n t = 0
    · simp [ht]
    rw [norm_smul, Real.norm_of_nonneg ((hk n).2.1 t)]
    apply mul_le_mul_of_nonneg_left _ ((hk n).2.1 t)
    have hd : dist t 0 < δ := by rw [dist_zero_right]; exact lt_trans ((hk n).2.2.2 t ht) (hN n hn)
    exact le_of_lt (by simpa only [dist_eq_norm] using hbound hd)
  apply lt_of_le_of_lt _ (show ε / 2 < ε by linarith)
  have hV x : (T n - S) x = ∫ t, (k n t • (F t - S)) x := by
    change T n x - S x = ∫ t, k n t • (F t x - S x)
    rw [hT n x]
    change (∫ t, k n t • F t x) - S x = _
    simp_rw [smul_sub]
    rw [integral_sub (hi n x) ((hk n).1.smul_const _), integral_smul_const, (hk n).2.2.1, one_smul]
  have hh x : Integrable (fun t => (k n t • (F t - S)) x) := by
    change Integrable (fun t => k n t • (F t x - S x))
    simp_rw [smul_sub]
    exact (hi n x).sub ((hk n).1.smul_const _)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [hV x]
  calc
    ‖∫ t, (k n t • (F t - S)) x‖ ≤ ∫ t, ‖(k n t • (F t - S)) x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (k n t * (ε / 2)) * ‖x‖ := integral_mono (hh x).norm (((hk n).1.mul_const _).mul_const _)
      (fun t => ((k n t • (F t - S)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hv t) (norm_nonneg _)))
    _ = _ := by rw [integral_mul_const, integral_mul_const, (hk n).2.2.1, one_mul]

section
variable {A H : Type*} [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {α : ℝ → A →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {U : ℝ → (H →L[ℂ] H)}

set_option maxHeartbeats 6000000 in
lemma swift_cross {B : NonUnitalStarSubalgebra ℂ (H →L[ℂ] H)}
    (hU : IsCovariant α π U)
    (hB : (B : Set (H →L[ℂ] H)) = closure {T | ∃ f : CompactlySupportedContinuousMap ℝ A,
      IsIntegratedOperator (fun t => π (f t) * U t) T})
    {e : ℕ → A} (he : IsSequentialApproximateUnit e) :
    ∃ b : ℕ → ↥B, IsSequentialApproximateUnit b := by
  have hUn t := swift_unitary (hU.2.1 t)
  obtain ⟨k, hk⟩ := swift_bumps
  have heN (n : ℕ) := (NonUnitalStarAlgHom.norm_apply_le π (e n)).trans (he.2 n).1
  have transfer {s : Set (H →L[ℂ] H)} (hs : IsClosed s)
      (hf : ∀ (f : CompactlySupportedContinuousMap ℝ A) (S : H →L[ℂ] H),
        IsIntegratedOperator (fun t => π (f t) * U t) S → S ∈ s)
      (S : H →L[ℂ] H) (hS : S ∈ B) : S ∈ s := by
    rw [← SetLike.mem_coe, hB] at hS
    apply closure_minimal _ hs hS
    intro y hy
    have hy' : ∃ f : CompactlySupportedContinuousMap ℝ A, IsIntegratedOperator (fun t => π (f t) * U t) y := hy
    obtain ⟨f, hh⟩ := hy'
    exact hf f y hh
  have hL {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun n => π (e n) * S) atTop (𝓝 S) := by
    exact transfer (swift_closed (l := atTop) heN)
      (fun f _ h => swift_left_coeff he hUn hU.2.2.2.2.1 f h) S hS
  have hR {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun n => S * π (e n)) atTop (𝓝 S) := by
    have hst n : star (e n) = e n := by obtain ⟨d, hd⟩ := (he.2 n).2; rw [hd, star_mul, star_star]
    simpa only [star_mul, star_star, ← map_star, hst] using (hL (B.star_mem' hS)).star
  have hRt {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun t => S * U t) (𝓝 0) (𝓝 S) := by
    have hc := swift_closed (l := 𝓝 (0 : ℝ)) (d := fun t => star (U t)) (by simpa using hUn)
    let Z : Set (H →L[ℂ] H) := {V | Tendsto (fun t => V * U t) (𝓝 0) (𝓝 V)}
    let Y : Set (H →L[ℂ] H) := {V | Tendsto (fun t => star (U t) * V) (𝓝 0) (𝓝 V)}
    have hEq : Z = (fun V : H →L[ℂ] H => star V) ⁻¹' Y := by
      apply Set.ext
      intro V
      change Tendsto (fun t => V * U t) (𝓝 0) (𝓝 V) ↔ Tendsto (fun t => star (U t) * star V) (𝓝 0) (𝓝 (star V))
      exact ⟨fun h => by simpa only [star_mul] using h.star, fun h => by simpa only [star_mul, star_star] using h.star⟩
    have hc' : IsClosed Z := by rw [hEq]; exact hc.preimage continuous_star
    exact transfer hc' (fun f _ h => swift_right_trans hUn hU.2.2.2.1 hU.2.2.2.2.1 f h) S hS
  have hLt {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun t => U t * S) (𝓝 0) (𝓝 S) := by
    have hs t : star (U (-t)) = U t := by
      have h := hU.2.2.2.1 (-t) t
      rw [neg_add_cancel, hU.2.2.1] at h
      calc star (U (-t)) = star (U (-t)) * (U (-t) * U t) := by rw [← h, mul_one]
           _ = U t := by rw [← mul_assoc, (Unitary.mem_iff.mp (hU.2.1 (-t))).1, one_mul]
    have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
      simpa only [neg_zero] using h.neg
    simpa only [comp_apply, star_mul, star_star, hs] using ((hRt (B.star_mem' hS)).comp ht).star
  have hi n x : Integrable (fun t => k n t • U t x) := by
    refine ((hk n).2.2.1.mul_const ‖x‖).mono' ((hk n).1.smul (hU.2.2.2.2.1 x)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_smul, Real.norm_of_nonneg ((hk n).2.2.2.1 t)]
    apply mul_le_mul_of_nonneg_left _ ((hk n).2.2.2.1 t)
    exact ((U t).le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right (hUn t) (norm_nonneg x))
  have hQe n : ∃ Q, IsIntegratedOperator (fun t => k n t • U t) Q ∧ ‖Q‖ ≤ 1 := by
    have hbound t : ‖k n t • U t‖ ≤ k n t := by
      rw [norm_smul, Real.norm_of_nonneg ((hk n).2.2.2.1 t)]
      simpa using mul_le_mul_of_nonneg_left (hUn t) ((hk n).2.2.2.1 t)
    simpa only [(hk n).2.2.2.2.1] using swift_int _ _ (hk n).2.2.1 (fun x => (hk n).1.smul (hU.2.2.2.2.1 x)) hbound
  choose Q hQ hQN using hQe
  have hQL {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun n => Q n * S) atTop (𝓝 S) :=
    swift_bump_lim (fun n => (hk n).2.2) (F := fun t => U t * S) (fun n x => hi n (S x)) (fun n x => hQ n (S x)) (hLt hS)
  have hQR {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun n => S * Q n) atTop (𝓝 S) := by
    let SL := S.restrictScalars ℝ
    refine swift_bump_lim (fun n => (hk n).2.2) (F := fun t => S * U t) (T := fun n => S * Q n) (fun n x => ?_) (fun n x => ?_) (hRt hS)
    · change Integrable (fun t => k n t • SL (U t x))
      simpa only [map_smul] using SL.integrable_comp (hi n x)
    · change SL (Q n x) = ∫ t, k n t • SL (U t x)
      rw [hQ n x]
      change SL (∫ t, k n t • U t x) = _
      rw [← SL.integral_comp_comm (hi n x)]
      simp only [map_smul]
  let D n := π (e n) * Q n
  have hDN n : ‖D n‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ (heN n) (norm_nonneg _) (hQN n))
  have hDB n : D n ∈ B := by
    let f : CompactlySupportedContinuousMap ℝ A := ⟨⟨fun t => k n t • e n, (hk n).1.smul continuous_const⟩,
      (hk n).2.1.mono (by intro t ht; contrapose! ht; exact notMem_support.mpr (by simp [notMem_support.mp ht]))⟩
    rw [← SetLike.mem_coe, hB]
    apply subset_closure
    refine ⟨f, fun x => ?_⟩
    let L := (π (e n)).restrictScalars ℝ
    change L (Q n x) = _
    rw [hQ n x]
    change L (∫ t, k n t • U t x) = _
    rw [← L.integral_comp_comm (hi n x)]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    change L (k n t • U t x) = π (k n t • e n) (U t x)
    have hπ : π (k n t • e n) = k n t • π (e n) := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    rw [map_smul, hπ]
    rfl
  have hDL {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun n => D n * S) atTop (𝓝 S) := by
    simpa only [D, mul_assoc] using swift_mul heN (hQL hS) (hL hS)
  have hDS {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun n => star (D n) * S) atTop (𝓝 S) := by
    have hA : Tendsto (fun n => star (π (e n)) * S) atTop (𝓝 S) := by
      simpa only [star_mul, star_star] using (hR (B.star_mem' hS)).star
    have hQ' : Tendsto (fun n => star (Q n) * S) atTop (𝓝 S) := by
      simpa only [star_mul, star_star] using (hQR (B.star_mem' hS)).star
    simpa only [D, star_mul, mul_assoc] using swift_mul (d := fun n => star (Q n)) (by simpa using hQN) hA hQ'
  let d (n : ℕ) : B := ⟨D n, hDB n⟩
  let b (n : ℕ) : B := star (d n) * d n
  have hb {S : H →L[ℂ] H} (hS : S ∈ B) : Tendsto (fun n => (star (D n) * D n) * S) atTop (𝓝 S) := by
    simpa only [mul_assoc] using swift_mul (d := fun n => star (D n)) (by simpa using hDN) (hDL hS) (hDS hS)
  refine ⟨b, swift_seq b (fun S => ?_) (fun S => ?_) (fun n => ⟨?_, d n, rfl⟩)⟩
  · exact tendsto_subtype_rng.2 (hb S.property)
  · apply tendsto_subtype_rng.2
    change Tendsto (fun n => (S : H →L[ℂ] H) * (star (D n) * D n)) atTop (𝓝 (S : H →L[ℂ] H))
    simpa only [star_mul, star_star] using (hb (B.star_mem' S.property)).star
  · change ‖star (D n) * D n‖ ≤ 1
    exact (norm_mul_le _ _).trans (by simpa using mul_le_one₀ (hDN n) (norm_nonneg _) (hDN n))
end
end OMA

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_272917.main := by
  intro A _ α hα he H _ _ _ π U B hB
  obtain ⟨e, he⟩ := he
  have hU := hB.1
  constructor
  · exact OMA.swift_cross hU hB.2.1 he
  · obtain ⟨G, g, hG, hg⟩ := OMA.swift_spectral
    obtain ⟨p, hp, hpi⟩ := OMA.swift_diag he hα
    have hTe j : ∃ T, IsIntegratedOperator (fun t => g j t • U t) T := by
      have hc (x : H) : Continuous (fun t => (g j t • U t) x) := (hg j).1.smul (hU.2.2.2.2.1 x)
      obtain ⟨T, hT, _⟩ := OMA.swift_int _ (fun t => ‖g j t‖) (hg j).2.1.norm hc (fun t => by
        rw [norm_smul]; simpa using mul_le_mul_of_nonneg_left (OMA.swift_unitary (hU.2.1 t)) (norm_nonneg (g j t)))
      exact ⟨T, hT⟩
    choose T hT using hTe
    obtain ⟨a, ha, hai, hac⟩ := OMA.swift_final_seq (π := π) hα hp hpi
      (fun j => ⟨(hg j).1, (hg j).2.1⟩) (fun j n => OMA.swift_comm hU hα (p n) (hg j).1 (hg j).2.1 (hT j))
    exact ⟨a, g, G, T, ha, hG, hai, fun j => ⟨(hg j).2.1, (hg j).2.2.1, (hg j).2.2.2, hT j⟩, hac⟩
