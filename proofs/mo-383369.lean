import OMAStatements.S_mo_383369

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.Galerkin

private noncomputable def primitive (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, g u

private theorem primitive_nonneg {g : ℝ → ℝ} (hg : Monotone g) (hg0 : g 0 = 0)
    (t : ℝ) : 0 ≤ primitive g t := by
  by_cases ht : 0 ≤ t
  · exact intervalIntegral.integral_nonneg ht fun u hu => hg0 ▸ hg hu.1
  · rw [primitive, intervalIntegral.integral_symm t 0, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg (le_of_not_ge ht) fun u hu =>
      neg_nonneg.mpr (hg0 ▸ hg hu.2)

private theorem hasFDerivAt_integral_primitive {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace (E →L[ℝ] ℝ)]
    [BorelSpace (E →L[ℝ] ℝ)] [SecondCountableTopology (E →L[ℝ] ℝ)]
    (μ : Measure X) [IsFiniteMeasure μ] {L : X → E →L[ℝ] ℝ} (hL : Measurable L)
    {M : ℝ} (hM : 0 ≤ M) (hLM : ∀ x, ‖L x‖ ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) (c : E) :
    Integrable (fun x => g (L x c) • L x) μ ∧
      HasFDerivAt (fun v => ∫ x, primitive g (L x v) ∂μ)
        (∫ x, g (L x c) • L x ∂μ) c := by
  have hP (t : ℝ) : HasDerivAt (primitive g) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hPc : Continuous (primitive g) :=
    continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hEval (v : E) : Measurable (fun x => L x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp hL
  let s := Metric.closedBall c 1
  let K := Metric.closedBall (0 : ℝ) (M * (‖c‖ + 1))
  have hs : s ∈ 𝓝 c := Metric.closedBall_mem_nhds c zero_lt_one
  have hc : c ∈ s := mem_of_mem_nhds hs
  have hK : IsCompact K := isCompact_closedBall _ _
  have hLK (v : E) (hv : v ∈ s) (x : X) : L x v ∈ K := by
    have hv' : ‖v - c‖ ≤ 1 := by
      simpa only [s, Metric.mem_closedBall, dist_eq_norm] using hv
    have hvnorm : ‖v‖ ≤ ‖c‖ + 1 := by
      calc
        ‖v‖ = ‖v - c + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖v - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ ‖c‖ + 1 := by linarith
    change L x v ∈ Metric.closedBall 0 _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((L x).le_of_opNorm_le (hLM x) v).trans (mul_le_mul_of_nonneg_left hvnorm hM)
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hPc.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have hF (v : E) : AEStronglyMeasurable (fun x => primitive g (L x v)) μ :=
    (hPc.measurable.comp (hEval v)).aestronglyMeasurable
  let D (v : E) (x : X) := g (L x v) • L x
  have hDmeas : AEStronglyMeasurable (D c) μ :=
    ((hg.measurable.comp (hEval c)).smul hL).aestronglyMeasurable
  have hDbound (v : E) (hv : v ∈ s) (x : X) : ‖D v x‖ ≤ max C 0 * M := by
    calc
      ‖D v x‖ ≤ ‖g (L x v)‖ * ‖L x‖ := norm_smul_le (g (L x v)) (L x)
      _ ≤ max C 0 * M :=
        mul_le_mul ((hC _ (hLK v hv x)).trans (le_max_left _ _)) (hLM x)
          (norm_nonneg _) (le_max_right _ _)
  have hDint : Integrable (fun _ : X => max C 0 * M) μ := integrable_const _
  refine ⟨hDint.mono' hDmeas (Eventually.of_forall (hDbound c hc)), ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := D) hs
    (Eventually.of_forall hF) ?_ hDmeas (Eventually.of_forall fun x v hv => hDbound v hv x)
    hDint ?_
  · exact (integrable_const A).mono' (hF c) (Eventually.of_forall fun x => hA _ (hLK c hc x))
  · exact Eventually.of_forall fun x v _ =>
      (hP (L x v)).comp_hasFDerivAt v (L x).hasFDerivAt

private theorem exists_min_quadratic_add {ι : Type*} [Fintype ι]
    (d q : ι → ℝ) (hd : ∀ i, 0 < d i) {N : (ι → ℝ) → ℝ}
    (hN : Continuous N) (hN0 : ∀ v, 0 ≤ N v) :
    ∃ c : ι → ℝ, IsMinOn (fun v => (∑ i, d i * (v i - q i) ^ 2) + N v) univ c := by
  let E (v : ι → ℝ) := (∑ i, d i * (v i - q i) ^ 2) + N v
  have hE : Continuous E := by
    apply Continuous.add _ hN
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (((continuous_apply i).sub continuous_const).pow 2)
  let S := {v | E v ≤ E q}
  have hS : IsCompact S := by
    let K := univ.pi (fun i => Metric.closedBall (q i) (Real.sqrt (E q / d i)))
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    apply hK.of_isClosed_subset (isClosed_le hE continuous_const)
    intro v hv i _
    change v i ∈ Metric.closedBall (q i) _
    rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ (hd i), mul_comm]
    calc
      d i * (v i - q i) ^ 2 ≤ ∑ j, d j * (v j - q j) ^ 2 :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hd j).le (sq_nonneg (v j - q j)))
          (Finset.mem_univ i)
      _ ≤ E v := le_add_of_nonneg_right (hN0 v)
      _ ≤ E q := hv
  obtain ⟨c, hc, hmin⟩ := hS.exists_isMinOn ⟨q, show E q ≤ E q from le_rfl⟩ hE.continuousOn
  refine ⟨c, isMinOn_univ_iff.mpr fun v => ?_⟩
  by_cases hv : v ∈ S
  · exact hmin hv
  · exact (show E c ≤ E q from hc).trans (le_of_not_ge hv)

end OMA.Galerkin

open OMA.S_mo_383369 OMA.Galerkin

theorem OMA.solution : type_of% @OMA.S_mo_383369.main := by
  classical
  intro X _ μ _ k φ eigenvalue b ζ hφ hB he hζ _ _ hmono _ _
  obtain ⟨B, hB0, hB⟩ := hB
  let g (t : ℝ) := ζ t * t
  have hg : Continuous g := hζ.mul continuous_id
  let L (x : X) : (Fin k → ℝ) →L[ℝ] ℝ :=
    ∑ i, φ i x • ContinuousLinearMap.proj i
  have hLapply (x : X) (v : Fin k → ℝ) : L x v = expansion φ v x := by
    simp only [L, expansion, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
  have hL : Measurable L := Finset.measurable_sum _ fun i _ => (hφ i).smul measurable_const
  have hLnorm (x : X) : ‖L x‖ ≤ (k : ℝ) * B := by
    apply (L x).opNorm_le_bound (mul_nonneg (Nat.cast_nonneg k) hB0)
    intro v
    rw [hLapply, expansion]
    calc
      ‖∑ i, v i * φ i x‖ ≤ ∑ i, ‖v i * φ i x‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin k, ‖v‖ * B :=
        Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (norm_le_pi_norm v i) (hB i x) (norm_nonneg _) (norm_nonneg _)
      _ = (k : ℝ) * B * ‖v‖ := by simp; ring
  let N (v : Fin k → ℝ) := ∫ x, primitive g (L x v) ∂μ
  have hN (v : Fin k → ℝ) :=
    hasFDerivAt_integral_primitive μ hL (mul_nonneg (Nat.cast_nonneg k) hB0) hLnorm hg v
  have hNcont : Continuous N :=
    continuous_iff_continuousAt.mpr fun v => (hN v).2.continuousAt
  have hN0 (v : Fin k → ℝ) : 0 ≤ N v :=
    integral_nonneg fun x => primitive_nonneg hmono (mul_zero _) (L x v)
  let q (i : Fin k) := b i / eigenvalue i
  let d (i : Fin k) := eigenvalue i / 2
  obtain ⟨c, hmin⟩ := exists_min_quadratic_add d q (fun i => half_pos (he i)) hNcont hN0
  let DQ : (Fin k → ℝ) →L[ℝ] ℝ :=
    ∑ i, (2 * d i * (c i - q i)) • ContinuousLinearMap.proj i
  have hQ : HasFDerivAt (fun v => ∑ i, d i * (v i - q i) ^ 2) DQ c := by
    apply HasFDerivAt.fun_sum
    intro i _
    have hi := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).hasFDerivAt
      (x := c)).sub_const (q i)
    simpa [smul_smul, mul_assoc, mul_left_comm] using (hi.pow 2).const_mul (d i)
  have hzero := (hmin.isLocalMin univ_mem).hasFDerivAt_eq_zero (hQ.add (hN c).2)
  refine ⟨c, fun i => ?_⟩
  let e : Fin k → ℝ := Pi.single i 1
  have htest := DFunLike.congr_fun hzero e
  have hsingle (a : Fin k → ℝ) : (∑ j, a j * e j) = a i := by
    dsimp only [e]
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [Pi.single_eq_of_ne hji, mul_zero])
      (fun hi => (hi (Finset.mem_univ i)).elim), Pi.single_eq_same, mul_one]
  have hLsingle (x : X) : L x e = φ i x := by
    rw [show L x e = ∑ j, φ j x * e j by
      simp only [L, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]]
    exact hsingle (fun j => φ j x)
  rw [add_apply, zero_apply, ContinuousLinearMap.integral_apply (hN c).1] at htest
  simp only [DQ, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hsingle, hLsingle, hLapply, g] at htest
  have hq : eigenvalue i * q i = b i := by
    dsimp [q]
    field_simp [(he i).ne']
  dsimp [d] at htest
  linarith only [htest, hq]
