import OMAStatements.S_mo_214402

/- Crux. For every pair of real spaces W and H, with W a separable Banach space
and H a separable Hilbert space, every abstract Wiener inclusion i : H → W with
law μ, every measurable space X with a finite measure ν, and every linear
e : W → (X → ℝ) whose values are measurable, suppose that for every ε, δ > 0
there is η > 0 such that ν {x | ε ≤ |e w x|} < ofReal δ whenever ‖w‖ < η.
Then there is K > 0 such that for every finite index type J and every h : J → H,
ν {x | ∃ j : J, K * ‖h j‖ < |e (i (h j)) x|} ≤ ν univ / 2. -/

open MeasureTheory Filter Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Topology
namespace OMA
noncomputable section

private lemma eval_tendsto {X W : Type} [MeasurableSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ν : Measure X} [IsFiniteMeasure ν]
    (e : W →ₗ[ℝ] (X → ℝ))
    (small : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ w : W, ‖w‖ < η →
      ν {x | ε ≤ |e w x|} < ENNReal.ofReal δ)
    {u : ℕ → W} {w : W} (hu : Tendsto u atTop (𝓝 w)) :
    TendstoInMeasure ν (fun n => e (u n)) atTop (e w) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  apply ENNReal.tendsto_atTop_zero.mpr
  intro δ hδ
  rw [← eventually_atTop]
  obtain ⟨η, hη, hs⟩ := small ε hε (if δ = ∞ then 1 else δ.toReal) (by
    split_ifs with hd
    · norm_num
    · exact ENNReal.toReal_pos hδ.ne' hd)
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp hu).eventually_lt_const hη
  filter_upwards [h] with n hn
  have hh := hs (u n - w) hn
  simp only [map_sub, Pi.sub_apply, Real.norm_eq_abs] at hh ⊢
  split_ifs at hh with hd
  · simp [hd]
  · exact (by simpa [ENNReal.ofReal_toReal hd] using hh : _ < δ).le

private def dualPull {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : H →L[ℝ] W) : StrongDual ℝ W →ₗ[ℝ] H :=
  { toFun := fun φ => (InnerProductSpace.toDual ℝ H).symm (φ.comp i)
    map_add' := by
      intro a b
      rw [show (a + b).comp i = a.comp i + b.comp i by ext x; rfl, map_add]
    map_smul' := by
      intro a b
      rw [show (a • b).comp i = a • b.comp i by ext x; simp, map_smulₛₗ]
      simp }

private lemma dualPull_inner {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : H →L[ℝ] W) (φ : StrongDual ℝ W) (h : H) :
    inner ℝ (dualPull i φ) h = φ (i h) := by
  exact InnerProductSpace.toDual_symm_apply

private lemma dualPull_dense {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : H →L[ℝ] W) (hi : Function.Injective i) : DenseRange (dualPull i) := by
  let K := (LinearMap.range (dualPull i)).topologicalClosure
  suffices hk : K = ⊤ by
    intro h
    change h ∈ (K : Set H)
    simp [hk]
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro h hh
  have hz : i h = 0 := by
    by_contra hn
    obtain ⟨φ, _, hφ⟩ := exists_dual_vector ℝ (i h) (by simpa using hn)
    have hh' := (K.mem_orthogonal h).mp hh (dualPull i φ)
      (Submodule.le_topologicalClosure _ ⟨φ, rfl⟩)
    rw [dualPull_inner, hφ] at hh'
    exact hn (norm_eq_zero.mp hh')
  exact hi (by simpa using hz)


section Gaussian
variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [TopologicalSpace.SeparableSpace W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
variable {i : H →L[ℝ] W} {μ : Measure W} [IsProbabilityMeasure μ]
variable (char : ∀ φ : StrongDual ℝ W,
    ∫ w : W, Complex.exp (Complex.I * (φ w : ℂ)) ∂μ =
      Complex.exp (-((‖φ.comp i‖ ^ 2 / 2 : ℝ) : ℂ)))

include char in
private lemma reflect_law (S : W →L[ℝ] W) (T : H ≃ₗᵢ[ℝ] H)
    (hS : ∀ h, S (i h) = i (T h)) : μ.map S = μ := by
  haveI : IsFiniteMeasure (μ.map S) := Measure.isFiniteMeasure_map μ S
  apply Measure.ext_of_charFunDual
  funext φ
  have hn : ‖(φ.comp S).comp i‖ = ‖φ.comp i‖ := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro h
      change ‖φ (S (i h))‖ ≤ _
      rw [hS]
      simpa only [ContinuousLinearMap.comp_apply, T.norm_map] using (φ.comp i).le_opNorm (T h)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro h
      simpa only [ContinuousLinearMap.comp_apply, hS, T.apply_symm_apply, T.symm.norm_map]
        using ((φ.comp S).comp i).le_opNorm (T.symm h)
  simp only [charFunDual_apply, mul_comm _ Complex.I]
  rw [integral_map S.continuous.measurable.aemeasurable
    (show AEStronglyMeasurable (fun v => Complex.exp (Complex.I * (φ v : ℂ))) _ by fun_prop)]
  change (∫ w : W, Complex.exp (Complex.I * ((φ.comp S) w : ℂ)) ∂μ) = _
  rw [char (φ.comp S), char φ, hn]

include char in
private lemma gaussian_tail (φ : StrongDual ℝ W) (hφ : 2 < ‖φ.comp i‖) :
    (1 / 8 : ℝ≥0∞) ≤ μ {w | 1 ≤ |φ w|} := by
  let B := {w : W | 1 ≤ |φ w|}
  have hB : MeasurableSet B := measurableSet_le measurable_const φ.continuous.measurable.abs
  have hcos : (∫ w, Real.cos (φ w) ∂μ) = Real.exp (-(‖φ.comp i‖ ^ 2 / 2)) := by
    have hnorm : ∀ w : W, ‖Complex.exp (Complex.I * (φ w : ℂ))‖ ≤ (1 : ℝ) := by
      intro w
      rw [Complex.norm_exp]
      simp
    have hint : Integrable (fun w => Complex.exp (Complex.I * (φ w : ℂ))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall hnorm)
    have hh := integral_re hint
    rw [char φ, ← Complex.ofReal_neg] at hh
    change (∫ w, (Complex.exp (Complex.I * (φ w : ℂ))).re ∂μ) =
      (Complex.exp ((-(‖φ.comp i‖ ^ 2 / 2) : ℝ) : ℂ)).re at hh
    rw [Complex.exp_ofReal_re] at hh
    simpa [Complex.exp_re] using hh
  have hci : Integrable (fun w => Real.cos (φ w)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (φ w))
  have hii : Integrable (B.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator hB
  have hle : (1 / 2 : ℝ) - (3 / 2 : ℝ) * μ.real B ≤ ∫ w, Real.cos (φ w) ∂μ := by
    have hi := integral_mono ((integrable_const (1 / 2 : ℝ)).sub (hii.const_mul (3 / 2))) hci
      (show ∀ w, (1 / 2 : ℝ) - (3 / 2 : ℝ) * B.indicator (fun _ => 1) w ≤ Real.cos (φ w) by
        intro w
        by_cases hw : w ∈ B
        · simp only [Set.indicator_of_mem hw]
          linarith [Real.neg_one_le_cos (φ w)]
        · simp only [Set.indicator_of_notMem hw, mul_zero, sub_zero]
          have h : |φ w| < 1 := lt_of_not_ge hw
          have hsq : (φ w) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (φ w)]
          linarith [Real.one_sub_sq_div_two_le_cos (x := φ w)])
    change (∫ w, (1 / 2 : ℝ) - (3 / 2 : ℝ) * B.indicator (fun _ => 1) w ∂μ) ≤ _ at hi
    rw [integral_sub (integrable_const _) (hii.const_mul _), integral_const_mul,
      integral_indicator hB] at hi
    simpa [measureReal_def] using hi
  have hep : Real.exp (-(‖φ.comp i‖ ^ 2 / 2)) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 4)]
    calc
      (4 : ℝ) ≤ Real.exp 2 := by
        have hx := Real.add_one_le_exp (1 : ℝ)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have hre : (1 / 8 : ℝ) ≤ μ.real B := by linarith [hcos, hep]
  have ht := ENNReal.ofReal_le_ofReal hre
  rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ B),
    show ENNReal.ofReal (1 / 8 : ℝ) = (1 / 8 : ℝ≥0∞) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
      simp] at ht

private lemma norm_tail_exists (μ : Measure W) [IsProbabilityMeasure μ] :
    ∃ R : ℝ, 0 ≤ R ∧ μ {w | R < ‖w‖} ≤ 1 / 128 := by
  let A (n : ℕ) : Set W := {w | (n : ℝ) < ‖w‖}
  have ha : Antitone A := by
    intro m n hmn w hw
    exact lt_of_le_of_lt (show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn) hw
  have hA : ∀ n, MeasurableSet (A n) := fun n => measurableSet_lt measurable_const continuous_norm.measurable
  have he : (⋂ n, A n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨n, hn⟩ := exists_nat_gt ‖w‖
    exact (not_lt_of_ge hn.le) (Set.mem_iInter.mp hw n)
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hA n).nullMeasurableSet) ha
    ⟨0, measure_ne_top μ _⟩
  rw [he, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 128 by norm_num)).exists
  exact ⟨n, by positivity, hn.le⟩

private lemma norm_tail_proj (P S : W →L[ℝ] W) (hS : ∀ w, S w = (2 : ℝ) • P w - w)
    (hmap : μ.map S = μ) (R : ℝ) :
    μ {w | R < ‖P w‖} ≤ 2 * μ {w | R < ‖w‖} := by
  let A := {w : W | R < ‖w‖}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_norm.measurable
  have hs : {w | R < ‖P w‖} ⊆ A ∪ S ⁻¹' A := by
    intro w hw
    by_contra hn
    have hx : ‖w‖ ≤ R := le_of_not_gt fun hv => hn (Or.inl hv)
    have hy : ‖S w‖ ≤ R := le_of_not_gt fun hv => hn (Or.inr hv)
    have h := norm_add_le (S w) w
    rw [hS, sub_add_cancel, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    change R < ‖P w‖ at hw
    rw [← hS] at h
    linarith
  calc
    _ ≤ μ (A ∪ S ⁻¹' A) := measure_mono hs
    _ ≤ μ A + μ (S ⁻¹' A) := measure_union_le _ _
    _ = _ := by rw [← Measure.map_apply S.continuous.measurable hA, hmap, two_mul]

end Gaussian

private theorem gaussian_eval_bound
    {X W H : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [TopologicalSpace.SeparableSpace W] [MeasurableSpace W] [BorelSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (i : H →L[ℝ] W) (μ : Measure W) (aws : S_mo_214402.IsAbstractWienerSpace W H i μ)
    (e : W →ₗ[ℝ] (X → ℝ)) (me : ∀ w, Measurable (e w))
    (small : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ w : W, ‖w‖ < η →
      ν {x | ε ≤ |e w x|} < ENNReal.ofReal δ) :

    ∃ K > (0 : ℝ), ∀ (J : Type) [Fintype J] (h : J → H),
      ν {x | ∃ j, K * ‖h j‖ < |e (i (h j)) x|} ≤ ν univ / 2 := by
  classical
  obtain ⟨hprob, hi, _, hc⟩ := aws
  letI : IsProbabilityMeasure μ := hprob
  let M := ν univ
  have hMt : M ≠ ∞ := measure_ne_top _ _
  by_cases hM : M = 0
  · refine ⟨1, one_pos, fun J _ h => ?_⟩
    have hz : ν univ = 0 := hM
    exact (measure_mono (Set.subset_univ _)).trans (by simp [hz])
  have hMr : 0 < M.toReal := ENNReal.toReal_pos hM hMt
  obtain ⟨R, hR, hRt⟩ := norm_tail_exists μ
  obtain ⟨η, hη, hηs⟩ := small 1 one_pos (M.toReal / 128) (by positivity)
  let a := η / (R + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have haR : a * R < η := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < R + 1)]
    nlinarith
  have hδ : ENNReal.ofReal (M.toReal / 128) = M / 128 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 128), ENNReal.ofReal_toReal hMt]
    norm_num
  have projBound : ∀ (U : Submodule ℝ H) [FiniteDimensional ℝ U],
      U ≤ LinearMap.range (dualPull i) →
      ∃ D : Set X, ν D ≤ M / 4 ∧ ∀ x ∉ D, ∀ h ∈ U, |e (i h) x| ≤ (2 / a) * ‖h‖ := by
    intro U _ hU
    let b := stdOrthonormalBasis ℝ U
    choose ψ hψ using fun j => hU (b j).property
    let P : W →L[ℝ] W := ∑ j, (ψ j).smulRight (i (b j))
    have hP (w : W) : P w = ∑ j, ψ j w • i (b j) := by
      simp [P, ContinuousLinearMap.sum_apply]
    have hPi (h : H) : P (i h) = i (U.starProjection h) := by
      rw [hP]
      have hp := b.orthogonalProjectionOnto_apply_eq_sum h
      change U.orthogonalProjectionOnto h = _ at hp
      change _ = i ((U.orthogonalProjectionOnto h : U) : H)
      rw [hp, Submodule.coe_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Submodule.coe_smul, map_smul, ← dualPull_inner i (ψ j), hψ j]
    let S : W →L[ℝ] W := (2 : ℝ) • P - ContinuousLinearMap.id ℝ W
    have hS (w : W) : S w = (2 : ℝ) • P w - w := rfl
    have hmap := reflect_law hc S U.reflection fun h => by
      rw [hS, hPi, U.reflection_apply]
      simp [two_smul]
    let C := {w : W | R < ‖P w‖}
    have hC : MeasurableSet C :=
      measurableSet_lt measurable_const P.continuous.norm.measurable
    have hCt : μ C ≤ 1 / 64 := calc
      _ ≤ 2 * μ {w | R < ‖w‖} := norm_tail_proj P S hS hmap R
      _ ≤ 2 * (1 / 128) := by gcongr
      _ = _ := by
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_mul]
    let Φ (x : X) : StrongDual ℝ W := ∑ j, (a * e (i (b j)) x) • ψ j
    have hΦ (x : X) (w : W) : Φ x w = e (a • P w) x := by
      simp only [Φ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, hP, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    let B : Set (W × X) := {p | 1 ≤ |Φ p.2 p.1|}
    have hB : MeasurableSet B := by
      apply measurableSet_le measurable_const
      apply Measurable.abs
      simp only [Φ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun j _ =>
        (me (i (b j))).comp measurable_snd |>.const_mul a |>.mul
          ((ψ j).continuous.measurable.comp measurable_fst)
    have hupper : (μ.prod ν) B ≤ M / 32 := by
      rw [Measure.prod_apply hB]
      calc
        _ ≤ ∫⁻ w, M / 128 + C.indicator (fun _ => M) w ∂μ := by
          apply lintegral_mono
          intro w
          by_cases hw : w ∈ C
          · exact (measure_mono (Set.subset_univ _)).trans (by simp [M, hw, le_add_of_nonneg_left])
          · have hnorm : ‖P w‖ ≤ R := le_of_not_gt hw
            have hn : ‖a • P w‖ < η := by
              rw [norm_smul, Real.norm_of_nonneg ha.le]
              exact (mul_le_mul_of_nonneg_left hnorm ha.le).trans_lt haR
            simpa [B, hΦ, hw, ← hδ] using (hηs (a • P w) hn).le
        _ = M / 128 + M * μ C := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator hC, setLIntegral_const]
        _ ≤ M / 128 + M * (1 / 64) := by gcongr
        _ ≤ _ := by
          apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
          rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
          simp only [ENNReal.toReal_div, ENNReal.toReal_mul]
          norm_num
          linarith
    let G (x : X) := μ ((fun w => (w, x)) ⁻¹' B)
    have hG : Measurable G := by
      exact measurable_measure_prodMk_right hB
    let D := {x | (1 / 8 : ℝ≥0∞) ≤ G x}
    refine ⟨D, ?_, ?_⟩
    · have hlo := mul_meas_ge_le_lintegral₀ (μ := ν) hG.aemeasurable (1 / 8)
      rw [← Measure.prod_apply_symm hB] at hlo
      have ht : (1 / 8 : ℝ≥0∞) * ν D ≤ M / 32 := hlo.trans hupper
      calc
        ν D = 8 * ((1 / 8 : ℝ≥0∞) * ν D) := by
          rw [← mul_assoc]
          have h8 : (8 : ℝ≥0∞) * (1 / 8) = 1 := by
            apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
            norm_num [ENNReal.toReal_mul]
          rw [h8, one_mul]
        _ ≤ 8 * (M / 32) := by gcongr
        _ = M / 4 := by
          apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
          simp only [ENNReal.toReal_div, ENNReal.toReal_mul]
          norm_num
          ring
    · intro x hx h hh
      have hnorm : ‖(Φ x).comp i‖ ≤ 2 := le_of_not_gt fun hgt =>
        hx (gaussian_tail hc (Φ x) hgt)
      have hp : P (i h) = i h := by
        rw [hPi]
        congr 1
        exact congrArg Subtype.val (U.orthogonalProjection_mem_subspace_eq_self ⟨h, hh⟩)
      have hl := ((Φ x).comp i).le_opNorm h
      rw [ContinuousLinearMap.comp_apply, hΦ, hp, map_smul, Pi.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_of_pos ha] at hl
      have hh' : a * |e (i h) x| ≤ 2 * ‖h‖ :=
        hl.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      simpa [mul_comm] using hh'
  refine ⟨4 / a, by positivity, ?_⟩
  intro J _ h
  let q : ℝ := M.toReal / (4 * (Fintype.card J + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  have step (j : J) : ∃ u : H, u ∈ LinearMap.range (dualPull i) ∧
      ‖u‖ ≤ (3 / 2 : ℝ) * ‖h j‖ ∧
      ν {x | ‖h j‖ / a ≤ |e (i (h j - u)) x| ∧ h j ≠ 0} ≤ ENNReal.ofReal q := by
    by_cases hz : h j = 0
    · exact ⟨0, Submodule.zero_mem _, by simp [hz], by simp [hz]⟩
    have hp : 0 < ‖h j‖ := norm_pos_iff.mpr hz
    obtain ⟨η', hη', hs⟩ := small (‖h j‖ / a) (by positivity) q hq
    let r := min (‖h j‖ / 2) (η' / (‖i‖ + 1))
    have hr : 0 < r := by dsimp [r]; positivity
    obtain ⟨φ, hφ⟩ := Metric.mem_closure_iff.mp (dualPull_dense i hi (h j)) r hr
    obtain ⟨ψ, rfl⟩ := hφ.1
    have hd : ‖h j - dualPull i ψ‖ < r := by simpa [dist_eq_norm] using hφ.2
    refine ⟨dualPull i ψ, ⟨ψ, rfl⟩, ?_, ?_⟩
    · have hn := norm_sub_norm_le (h j) (dualPull i ψ)
      have hn' := norm_sub_norm_le (dualPull i ψ) (h j)
      rw [norm_sub_rev] at hn'
      have hh := hd.trans_le (min_le_left _ _)
      linarith
    · have hsmall : ‖i (h j - dualPull i ψ)‖ < η' := by
        have hh := hd.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ (by positivity : 0 < ‖i‖ + 1)] at hh
        exact (i.le_opNorm _).trans_lt (by nlinarith [norm_nonneg (h j - dualPull i ψ)])
      exact (measure_mono (fun x hx => hx.1)).trans (hs _ hsmall).le
  choose u hu hun hue using step
  let U := Submodule.span ℝ (Set.range u)
  haveI : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  have hU : U ≤ LinearMap.range (dualPull i) := Submodule.span_le.mpr (Set.range_subset_iff.mpr hu)
  obtain ⟨D, hD, hb⟩ := projBound U hU
  let E (j : J) := {x | ‖h j‖ / a ≤ |e (i (h j - u j)) x| ∧ h j ≠ 0}
  have hsub : {x | ∃ j, (4 / a) * ‖h j‖ < |e (i (h j)) x|} ⊆ D ∪ ⋃ j, E j := by
    rintro x ⟨j, hj⟩
    by_contra hx
    have hxd : x ∉ D := fun hh => hx (Or.inl hh)
    have hxe : x ∉ E j := fun hh => hx (Or.inr (Set.mem_iUnion.mpr ⟨j, hh⟩))
    have hz : h j ≠ 0 := by
      intro he
      simp [he] at hj
    have herr : |e (i (h j - u j)) x| < ‖h j‖ / a := lt_of_not_ge fun hh => hxe ⟨hh, hz⟩
    have hg := hb x hxd (u j) (Submodule.subset_span (Set.mem_range_self j))
    have htri := abs_add_le (e (i (h j - u j)) x) (e (i (u j)) x)
    have he : e (i (h j - u j)) x + e (i (u j)) x = e (i (h j)) x := by
      simp
    rw [he] at htri
    have huj := mul_le_mul_of_nonneg_left (hun j) (by positivity : 0 ≤ 2 / a)
    have hf : ‖h j‖ / a + (2 / a) * ((3 / 2 : ℝ) * ‖h j‖) = (4 / a) * ‖h j‖ := by ring
    linarith
  have hqsum : (∑ _j : J, ENNReal.ofReal q) ≤ M / 4 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hq.le)]
    rw [← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply ENNReal.ofReal_le_ofReal
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [q]
    rw [show (4 * ((Fintype.card J : ℝ) + 1)) = 4 * (Fintype.card J + 1) by rfl]
    have hh : (Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc
      _ = (M.toReal / 4) * ((Fintype.card J : ℝ) / ((Fintype.card J : ℝ) + 1)) := by
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hh
  calc
    _ ≤ ν (D ∪ ⋃ j, E j) := measure_mono hsub
    _ ≤ ν D + ν (⋃ j, E j) := measure_union_le _ _
    _ ≤ M / 4 + ∑ j, ENNReal.ofReal q :=
      add_le_add hD ((measure_iUnion_fintype_le ν E).trans (Finset.sum_le_sum fun j _ => hue j))
    _ ≤ M / 4 + M / 4 := add_le_add_right hqsum _
    _ = _ := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_div]
      norm_num
      ring

private abbrev HatIndex := Σ n : ℕ, Fin (4 ^ n + 1)
private abbrev Coeff := lp (fun _ : HatIndex => ℝ) ∞
private def radius (n : ℕ) : ℝ := (1 / 2) ^ n
private def grid (n : ℕ) : ℝ := 4 ^ n
private def hat (j : HatIndex) (t : ℝ) : ℝ :=
  radius j.1 * max 0 (1 - |grid j.1 * t - (j.2.val : ℝ)|)

private lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
private lemma grid_pos (n : ℕ) : 0 < grid n := by unfold grid; positivity
private lemma grid_mul_radius_sq (n : ℕ) : grid n * radius n ^ 2 = 1 := by
  unfold grid radius
  rw [← pow_mul, Nat.mul_comm n, pow_mul, ← mul_pow]
  norm_num
private lemma radius_mul_grid (n : ℕ) : radius n * grid n = (2 : ℝ) ^ n := by
  unfold radius grid
  rw [← mul_pow]
  norm_num
private lemma hat_bounds (j : HatIndex) (t : ℝ) : 0 ≤ hat j t ∧ hat j t ≤ radius j.1 := by
  unfold hat
  constructor
  · exact mul_nonneg (radius_pos _).le (le_max_left _ _)
  · exact mul_le_of_le_one_right (radius_pos _).le
      (max_le (by norm_num) (by linarith [abs_nonneg (grid j.1 * t - (j.2.val : ℝ))]))
private lemma hat_continuous (j : HatIndex) : Continuous (hat j) := by unfold hat; fun_prop
private lemma hat_diff (j : HatIndex) (x y : ℝ) :
    |hat j x - hat j y| ≤ min (radius j.1) ((2 : ℝ) ^ j.1 * |x - y|) := by
  apply le_min
  · have hx := hat_bounds j x
    have hy := hat_bounds j y
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hy.1, hx.2]⟩
  · let f : ℝ → ℝ := fun z => max 0 (1 - |z|)
    have hf : LipschitzWith 1 f := by
      refine (LipschitzWith.mk_one (f := fun t : ℝ => 1 - |t|) ?_).const_max 0
      intro u v
      rw [Real.dist_eq, show 1 - |u| - (1 - |v|) = |v| - |u| by ring, abs_sub_comm]
      simpa [Real.dist_eq, Real.norm_eq_abs] using
        (lipschitzWith_one_norm (E := ℝ)).dist_le_mul u v
    have hl := hf.dist_le_mul (grid j.1 * x - (j.2.val : ℝ)) (grid j.1 * y - (j.2.val : ℝ))
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hl
    rw [show grid j.1 * x - (j.2.val : ℝ) - (grid j.1 * y - (j.2.val : ℝ)) =
      grid j.1 * (x - y) by ring, abs_mul, abs_of_pos (grid_pos _)] at hl
    change |radius j.1 * f _ - radius j.1 * f _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (radius_pos _), ← radius_mul_grid, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (radius_pos _).le

private lemma some_large_hat (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin (4 ^ n + 1), radius n / 2 ≤ hat ⟨n, k⟩ t := by
  let u := grid n * t + 1 / 2
  have h0 : 0 ≤ u := by dsimp [u]; exact add_nonneg (mul_nonneg (grid_pos _).le ht.1) (by norm_num)
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one u
  have h3 : grid n * t ≤ grid n := mul_le_of_le_one_right (grid_pos _).le ht.2
  have h4 : (⌊u⌋₊ : ℝ) < ((4 ^ n + 1 : ℕ) : ℝ) := by
    push_cast
    change (⌊u⌋₊ : ℝ) ≤ grid n * t + 1 / 2 at h1
    unfold grid at *
    linarith
  refine ⟨⟨⌊u⌋₊, by exact_mod_cast h4⟩, ?_⟩
  have h5 : |grid n * t - (⌊u⌋₊ : ℝ)| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [u] at h1 h2
    exact ⟨by linarith, by linarith⟩
  unfold hat
  change radius n / 2 ≤ radius n * max 0 (1 - |grid n * t - (⌊u⌋₊ : ℝ)|)
  calc
    _ = radius n * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((by linarith : (1 / 2 : ℝ) ≤ 1 - |grid n * t - (⌊u⌋₊ : ℝ)|).trans
      (le_max_right _ _)) (radius_pos _).le

private def active (n : ℕ) (x : ℝ) : Finset (Fin (4 ^ n + 1)) :=
  Finset.univ.filter fun k => hat ⟨n, k⟩ x ≠ 0
private lemma active_card (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : (active n x).card ≤ 2 := by
  let q := grid n * x
  have hq : 0 ≤ q := mul_nonneg (grid_pos _).le hx
  let m := ⌊q⌋₊
  have hm := Nat.floor_le hq
  have hm' := Nat.lt_floor_add_one q
  have hcard : (active n x).card ≤ (Finset.Icc m (m + 1)).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro k hk
      have hk' : hat ⟨n, k⟩ x ≠ 0 := (Finset.mem_filter.mp hk).2
      have hd : |q - (k.val : ℝ)| < 1 := by
        by_contra h
        apply hk'
        unfold hat
        change radius n * max 0 (1 - |q - (k.val : ℝ)|) = 0
        rw [max_eq_left (by linarith [le_of_not_gt h]), mul_zero]
      have hd' := abs_lt.mp hd
      simp only [Finset.mem_coe, Finset.mem_Icc]
      constructor
      · by_contra h
        have hle : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast (show k.val + 1 ≤ m by omega)
        linarith [hd'.2, hm]
      · by_contra h
        have hle : (m : ℝ) + 2 ≤ k.val := by exact_mod_cast (show m + 2 ≤ k.val by omega)
        linarith [hd'.1, hm']
    · exact Fin.val_injective.injOn
  exact hcard.trans (by simp; omega)

private def wave (a : Coeff) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k : Fin (4 ^ n + 1), a ⟨n, k⟩ * hat ⟨n, k⟩ x

private lemma wave_norm (a : Coeff) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ‖wave a n x‖ ≤ 2 * ‖a‖ * radius n := by
  classical
  rw [wave, ← Finset.sum_filter_add_sum_filter_not (p := fun k => hat ⟨n, k⟩ x ≠ 0)]
  have hz : ∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ n + 1) => ¬hat ⟨n, k⟩ x ≠ 0),
      a ⟨n, k⟩ * hat ⟨n, k⟩ x = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [(not_not.mp (Finset.mem_filter.mp hk).2)]
  rw [hz, add_zero, Real.norm_eq_abs]
  change |∑ k ∈ active n x, a ⟨n, k⟩ * hat ⟨n, k⟩ x| ≤ _
  calc
    _ ≤ ∑ k ∈ active n x, |a ⟨n, k⟩ * hat ⟨n, k⟩ x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ active n x, ‖a‖ * radius n := by
      gcongr with k
      rw [abs_mul, abs_of_nonneg (hat_bounds _ _).1]
      exact mul_le_mul (lp.norm_apply_le_norm (by simp) a _)
        (hat_bounds _ _).2 (hat_bounds _ _).1 (norm_nonneg _)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast active_card n x hx) (by
        exact mul_nonneg (norm_nonneg _) (radius_pos _).le)

private lemma wave_diff (a : Coeff) (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |wave a n x - wave a n y| ≤ 4 * ‖a‖ * min (radius n) ((2 : ℝ) ^ n * |x - y|) := by
  classical
  let A := active n x ∪ active n y
  have hc : A.card ≤ 4 := (Finset.card_union_le _ _).trans (Nat.add_le_add (active_card n x hx) (active_card n y hy))
  unfold wave
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  rw [← Finset.sum_subset (show A ⊆ Finset.univ from Finset.subset_univ _) (f := fun k =>
    a ⟨n, k⟩ * (hat ⟨n, k⟩ x - hat ⟨n, k⟩ y))]
  · calc
      _ ≤ ∑ k ∈ A, |a ⟨n, k⟩ * (hat ⟨n, k⟩ x - hat ⟨n, k⟩ y)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ A, ‖a‖ * min (radius n) ((2 : ℝ) ^ n * |x - y|) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (lp.norm_apply_le_norm (by simp) a _) (hat_diff _ _ _) (abs_nonneg _) (norm_nonneg _)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
          (mul_nonneg (norm_nonneg _) (le_min (radius_pos _).le (by positivity)))
  · intro k _ hk
    have hnx : hat ⟨n, k⟩ x = 0 := by
      by_contra h
      exact hk (Finset.mem_union_left _ (by simpa [active] using h))
    have hny : hat ⟨n, k⟩ y = 0 := by
      by_contra h
      exact hk (Finset.mem_union_right _ (by simpa [active] using h))
    simp [hnx, hny]

private lemma radius_sum (N : ℕ) : ∑ n ∈ Finset.range N, radius n ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [radius, pow_succ', pow_zero, ← Finset.mul_sum]
    change (1 / 2 : ℝ) * (∑ n ∈ Finset.range N, radius n) + 1 ≤ 2
    linarith

private def modulusSum (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, min (radius n) ((2 : ℝ) ^ n * t)
private lemma modulusSum_le (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    modulusSum N t ≤ 6 * Real.sqrt t - t := by
  induction N generalizing t with
  | zero =>
    simp only [modulusSum, Finset.range_zero, Finset.sum_empty]
    have hs : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht'
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]
  | succ N ih =>
    by_cases hs : t ≤ 1 / 4
    · have hrec : modulusSum (N + 1) t = t + (1 / 2) * modulusSum N (4 * t) := by
        unfold modulusSum
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [radius, pow_zero, one_mul, min_eq_right ht', pow_succ']
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        congr 1 <;> ring
      rw [hrec]
      have hi := ih (4 * t) (by positivity) (by linarith)
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at hi
      linarith
    · have hle : modulusSum (N + 1) t ≤ 2 :=
        (Finset.sum_le_sum fun n _ => min_le_left _ _).trans (radius_sum _)
      have hr : (1 / 2 : ℝ) ≤ Real.sqrt t := by
        rw [Real.le_sqrt (by norm_num) ht]
        linarith
      linarith

private def hatSeries (a : Coeff) (x : ℝ) : ℝ := ∑' n, wave a n x
private lemma wave_summable (a : Coeff) (x : ℝ) (hx : 0 ≤ x) : Summable (fun n => wave a n x) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_abs_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).mul_left (2 * ‖a‖))
    (fun n => wave_norm a n hx)

private lemma hatSeries_holder (a : Coeff) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |hatSeries a x - hatSeries a y| ≤ 24 * ‖a‖ * Real.sqrt |x - y| := by
  have ht : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hm := ((wave_summable a x hx.1).sub (wave_summable a y hy.1)).hasSum.tendsto_sum_nat
  rw [(wave_summable a x hx.1).tsum_sub (wave_summable a y hy.1)] at hm
  apply le_of_tendsto ((continuous_abs.tendsto _).comp hm)
  apply Eventually.of_forall
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.range N, |wave a n x - wave a n y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, 4 * ‖a‖ * min (radius n) ((2 : ℝ) ^ n * |x - y|) :=
      Finset.sum_le_sum fun n _ => wave_diff a n hx.1 hy.1
    _ = (4 * ‖a‖) * modulusSum N |x - y| := by rw [modulusSum, Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (modulusSum_le N _ (abs_nonneg _) ht) (by positivity : 0 ≤ 4 * ‖a‖)
      nlinarith [mul_nonneg (norm_nonneg a) (abs_nonneg (x - y))]

private lemma hatSeries_norm (a : Coeff) {x : ℝ} (hx : 0 ≤ x) : |hatSeries a x| ≤ 4 * ‖a‖ := by
  apply le_of_tendsto ((continuous_abs.tendsto _).comp (wave_summable a x hx).hasSum.tendsto_sum_nat)
  apply Eventually.of_forall
  intro N
  calc
    _ ≤ ∑ n ∈ Finset.range N, |wave a n x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, 2 * ‖a‖ * radius n :=
      Finset.sum_le_sum fun n _ => wave_norm a n hx
    _ = (2 * ‖a‖) * (∑ n ∈ Finset.range N, radius n) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (radius_sum N) (by positivity : 0 ≤ 2 * ‖a‖)
      linarith

private def seriesOn {X : Type} (t : X → ℝ) (ht : ∀ x, 0 ≤ t x) : Coeff →ₗ[ℝ] (X → ℝ) where
  toFun a x := hatSeries a (t x)
  map_add' a b := by
    funext x
    change (∑' n, wave (a + b) n (t x)) =
      (∑' n, wave a n (t x)) + ∑' n, wave b n (t x)
    rw [← (wave_summable a _ (ht x)).tsum_add (wave_summable b _ (ht x))]
    congr 1
    funext n
    simp [wave, lp.coeFn_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext x
    change (∑' n, wave (c • a) n (t x)) = c * ∑' n, wave a n (t x)
    rw [← (wave_summable a _ (ht x)).tsum_mul_left c]
    congr 1
    funext n
    simp [wave, lp.coeFn_smul, Finset.mul_sum, mul_assoc]

private lemma seriesOn_continuous {X : Type} (t : X → ℝ) (ht : ∀ x, 0 ≤ t x) (x : X) :
    Continuous (fun a => seriesOn t ht a x) := by
  let f : Coeff →ₗ[ℝ] ℝ := (LinearMap.proj x).comp (seriesOn t ht)
  exact (f.mkContinuous 4 (fun a => hatSeries_norm a (ht x))).continuous

private lemma seriesOn_holder {X : Type} [MetricSpace X] (t : X → ℝ)
    (ht : ∀ x, t x ∈ Icc (0 : ℝ) 1) (hlt : ∀ x y, |t x - t y| ≤ dist x y) (a : Coeff) :
    ∃ C : NNReal, HolderWith C (1 / 2 : NNReal) (seriesOn t (fun x => (ht x).1) a) := by
  let C : NNReal := ⟨24 * ‖a‖, by positivity⟩
  refine ⟨C, fun x y => ?_⟩
  have h := (hatSeries_holder a (ht x) (ht y)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlt x y)) (by positivity : 0 ≤ 24 * ‖a‖))
  have hp := ENNReal.ofReal_rpow_of_nonneg (dist_nonneg (x := x) (y := y))
    (show (0 : ℝ) ≤ ((1 / 2 : NNReal) : ℝ) by positivity)
  rw [edist_dist, edist_dist, hp,
    ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (show 0 ≤ (C : ℝ) from C.property)]
  apply ENNReal.ofReal_le_ofReal
  change |hatSeries a (t x) - hatSeries a (t y)| ≤ 24 * ‖a‖ * dist x y ^ ((1 / 2 : NNReal) : ℝ)
  simpa [Real.sqrt_eq_rpow] using h

private lemma series_single (j : HatIndex) (x : ℝ) :
    hatSeries (lp.single ∞ j 1) x = hat j x := by
  classical
  rcases j with ⟨n, k⟩
  unfold hatSeries
  rw [tsum_eq_single n]
  · unfold wave
    rw [Finset.sum_eq_single k]
    · simp [lp.single_apply_self]
    · intro i _ hi
      rw [lp.single_apply_ne _ _ _ (by simpa using hi), zero_mul]
    · simp
  · intro m hm
    unfold wave
    apply Finset.sum_eq_zero
    intro i _
    rw [lp.single_apply_ne _ _ _ (fun h => hm (congrArg Sigma.fst h)), zero_mul]

private lemma coeff_add_single_norm {a : Coeff} {j : HatIndex}
    (ha : ‖a‖ ≤ 1) (hz : a j = 0) {c : ℝ} (hc : ‖c‖ ≤ 1) :
    ‖a + lp.single ∞ j c‖ ≤ 1 := by
  apply lp.norm_le_of_forall_le zero_le_one
  intro k
  by_cases hk : k = j
  · subst k
    simpa [lp.coeFn_add, lp.single_apply_self, hz] using hc
  · rw [lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hk, add_zero]
    exact (lp.norm_apply_le_norm (by simp) a k).trans ha

private lemma lift_energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : Coeff →L[ℝ] H) (s : Finset HatIndex) :
    (∑ j ∈ s, ‖T (lp.single ∞ j 1)‖ ^ 2) ≤ ‖T‖ ^ 2 := by
  classical
  have h : ∃ a : Coeff, ‖a‖ ≤ 1 ∧ (∀ j ∉ s, a j = 0) ∧
      (∑ j ∈ s, ‖T (lp.single ∞ j 1)‖ ^ 2) ≤ ‖T a‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨a, ha, hz, he⟩ := ih
      let b : Coeff := lp.single ∞ j 1
      have hpar := parallelogram_law_with_norm ℝ (T a) (T b)
      rw [Finset.sum_insert hj]
      by_cases hle : ‖T a‖ ^ 2 + ‖T b‖ ^ 2 ≤ ‖T (a + b)‖ ^ 2
      · refine ⟨a + b, coeff_add_single_norm ha (hz j hj) (by simp), ?_, ?_⟩
        · intro k hk
          simp_all [b, lp.coeFn_add, lp.single_apply_ne]
        · change ‖T b‖ ^ 2 + _ ≤ _
          linarith
      · have hh : ‖T a‖ ^ 2 + ‖T b‖ ^ 2 ≤ ‖T (a - b)‖ ^ 2 := by
          simp only [map_add, map_sub] at hle ⊢
          linarith
        have hm : a - b = a + lp.single ∞ j (-1) := by
          ext k
          by_cases hk : k = j
          · subst k
            simp [lp.coeFn_add, lp.coeFn_sub, b, lp.single_apply_self, sub_eq_add_neg]
          · simp [sub_eq_add_neg, b]
        refine ⟨a - b, by rw [hm]; exact coeff_add_single_norm ha (hz j hj) (by norm_num), ?_, ?_⟩
        · intro k hk
          simp_all [b, lp.coeFn_sub, lp.single_apply_ne]
        · change ‖T b‖ ^ 2 + _ ≤ _
          linarith
  obtain ⟨a, ha, _, he⟩ := h
  have ht : ‖T a‖ ≤ ‖T‖ := (T.le_opNorm a).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
  exact he.trans (by nlinarith [norm_nonneg (T a), norm_nonneg T])


set_option maxHeartbeats 1000000 in
private lemma hat_lift {X W H : Type} [MetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω)
    [IsFiniteMeasure (m.restrict Ω)] (i : H →L[ℝ] W) (hi : Function.Injective i)
    (e : W →ₗ[ℝ] (X → ℝ))
    (zero : ∀ w, (∀ᵐ x ∂(m.restrict Ω), e w x = 0) → w = 0)
    (small : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ w : W, ‖w‖ < η →
      m.restrict Ω {x | ε ≤ |e w x|} < ENNReal.ofReal δ)
    (cov : ∀ f : Ω → ℝ, (∃ C : NNReal, HolderWith C (1 / 2 : NNReal) f) →
      ∃ h : H, ∀ x : Ω, e (i h) x.1 = f x)
    (t : X → ℝ) (ht : ∀ x ∈ Ω, t x ∈ Icc (0 : ℝ) 1)
    (hlt : ∀ (x y : Ω), |t x.1 - t y.1| ≤ dist x y) :
    ∃ T : Coeff →L[ℝ] H, ∀ (j : HatIndex) (x : Ω),
      e (i (T (lp.single ∞ j 1))) x.1 = hat j (t x.1) := by
  let t' : Ω → ℝ := fun x => t x.1
  have ht' (x : Ω) : t' x ∈ Icc (0 : ℝ) 1 := ht x.1 x.2
  let s : Coeff →ₗ[ℝ] (Ω → ℝ) := seriesOn t' (fun x => (ht' x).1)
  let p : H →ₗ[ℝ] (Ω → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (fun x : Ω => x.1)).comp (e.comp i.toLinearMap)
  have hp (h : H) (x : Ω) : p h x = e (i h) x.1 := rfl
  have hinj : Function.Injective p := by
    apply (LinearMap.ker_eq_bot).mp
    apply (Submodule.eq_bot_iff _).mpr
    intro h hh
    apply hi
    rw [map_zero]
    apply zero
    filter_upwards [ae_restrict_mem hΩ (μ := m)] with x hx
    exact congrFun (LinearMap.mem_ker.mp hh) ⟨x, hx⟩
  have hcov (a : Coeff) : ∃ h, p h = s a := by
    have hhold : ∃ C : NNReal, HolderWith C (1 / 2 : NNReal) (s a) :=
      seriesOn_holder t' ht' hlt a
    obtain ⟨h, hh⟩ := cov (s a) hhold
    exact ⟨h, funext hh⟩
  choose L hL using hcov
  let g : Coeff →ₗ[ℝ] H :=
    { toFun := L
      map_add' := fun a b => hinj (by rw [map_add, hL, hL, hL, map_add])
      map_smul' := fun c a => hinj (by simp only [RingHom.id_apply, map_smul, hL]) }
  have hg (a : Coeff) : p (g a) = s a := hL a
  let T : Coeff →L[ℝ] H := ContinuousLinearMap.ofSeqClosedGraph (g := g) (by
    intro u a h hu hh
    apply hinj
    have ha := (eval_tendsto e small ((i.continuous.tendsto h).comp hh)).exists_seq_tendsto_ae
    obtain ⟨ns, hm, hae⟩ := ha
    have hae' : ∀ᵐ x ∂(m.restrict Ω), ∀ hx : x ∈ Ω, p h ⟨x, hx⟩ = p (g a) ⟨x, hx⟩ := by
      filter_upwards [hae] with x hxe
      intro hx
      let y : Ω := ⟨x, hx⟩
      have htend := ((seriesOn_continuous t' (fun z => (ht' z).1) y).tendsto a).comp
        (hu.comp hm.tendsto_atTop)
      change Tendsto (fun n => s (u (ns n)) y) atTop (𝓝 (s a y)) at htend
      rw [hg]
      have heq : (fun n => e (i (g (u (ns n)))) x) = (fun n => s (u (ns n)) y) :=
        funext fun n => congrFun (hg (u (ns n))) y
      change Tendsto (fun n => e (i (g (u (ns n)))) x) atTop (𝓝 (e (i h) x)) at hxe
      rw [heq] at hxe
      exact tendsto_nhds_unique hxe htend
    have hz : i (h - g a) = 0 := zero _ (by
      filter_upwards [hae', ae_restrict_mem hΩ (μ := m)] with x hh' hx
      simpa only [map_sub, Pi.sub_apply, sub_eq_zero, hp] using hh' hx)
    exact congrArg p (sub_eq_zero.mp (hi (hz.trans (map_zero i).symm))))
  refine ⟨T, fun j x => ?_⟩
  change p (g (lp.single ∞ j 1)) x = _
  rw [hg]
  exact series_single j (t x.1)

private lemma hat_obstruction {X W H : Type} [MeasurableSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : Measure X} {Ω : Set X} (hΩ : MeasurableSet Ω)
    [IsFiniteMeasure (m.restrict Ω)] (hvol : 0 < m Ω)
    (i : H →L[ℝ] W) (e : W →ₗ[ℝ] (X → ℝ)) (me : ∀ w, Measurable (e w))
    (K : ℝ) (hK : 0 < K)
    (ge : ∀ (J : Type) [Fintype J] (h : J → H),
      m.restrict Ω {x | ∃ j, K * ‖h j‖ < |e (i (h j)) x|} ≤ m.restrict Ω univ / 2)
    (t : X → ℝ) (ht : ∀ x ∈ Ω, t x ∈ Icc (0 : ℝ) 1)
    (C : ℝ) (hC : 0 < C)
    (slab : ∀ j : HatIndex, m.restrict Ω {x | radius j.1 / 2 ≤ hat j (t x)} ≤
      ENNReal.ofReal (C * radius j.1 ^ 2))
    (T : Coeff →L[ℝ] H) (hT : ∀ (j : HatIndex) (x : Ω),
      e (i (T (lp.single ∞ j 1))) x.1 = hat j (t x.1)) : False := by
  classical
  let ν := m.restrict Ω
  let M := ν univ
  have hM : 0 < M.toReal := ENNReal.toReal_pos (by simpa [M, ν] using hvol.ne') (measure_ne_top _ _)
  let h (j : HatIndex) := T (lp.single ∞ j 1)
  let A := 4 * C * K ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (A * ‖T‖ ^ 2 / (M.toReal / 2))
  let s : Finset HatIndex := (Finset.range N).sigma fun n => Finset.univ
  let B : Set X := {x | ∃ j : s, K * ‖h j.val‖ < |e (i (h j.val)) x|}
  have hB : MeasurableSet B := by
    rw [show B = ⋃ j : s, {x | K * ‖h j.val‖ < |e (i (h j.val)) x|} by ext x; simp [B]]
    exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (me _).abs
  have hb : ν B ≤ M / 2 := ge s (fun j => h j.val)
  have hb' : (ν B).toReal ≤ M.toReal / 2 := by
    have h := (ENNReal.toReal_le_toReal (measure_ne_top ν B)
      (show M / 2 ≠ ∞ by finiteness)).mpr hb
    simpa [ENNReal.toReal_div] using h
  let E := Bᶜ ∩ Ω
  have hE : MeasurableSet E := hB.compl.inter hΩ
  have heq : ν E = ν Bᶜ := by
    change m.restrict Ω E = m.restrict Ω Bᶜ
    rw [Measure.restrict_apply hE, Measure.restrict_apply hB.compl]
    simp [E, inter_assoc]
  have hElo : M.toReal / 2 ≤ (ν E).toReal := by
    have hun : ν B + ν Bᶜ = M := measure_add_measure_compl hB
    have hun' := congrArg ENNReal.toReal hun
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← heq] at hun'
    linarith
  have hlevel (n : ℕ) (hn : n ∈ Finset.range N) :
      M.toReal / 2 ≤ A * ∑ k : Fin (4 ^ n + 1), ‖h ⟨n, k⟩‖ ^ 2 := by
    let S (k : Fin (4 ^ n + 1)) := {x | radius n / 2 ≤ hat ⟨n, k⟩ (t x)}
    have hcover : E ⊆ ⋃ k, E ∩ S k := by
      intro x hx
      obtain ⟨k, hk⟩ := some_large_hat n (ht x hx.2)
      exact Set.mem_iUnion.mpr ⟨k, hx, hk⟩
    have hs (k : Fin (4 ^ n + 1)) : ν (E ∩ S k) ≤ ENNReal.ofReal (A * ‖h ⟨n, k⟩‖ ^ 2) := by
      by_cases hem : (E ∩ S k).Nonempty
      · obtain ⟨x, hx, hxk⟩ := hem
        let j : s := ⟨⟨n, k⟩, Finset.mem_sigma.mpr ⟨hn, Finset.mem_univ _⟩⟩
        have hgood : |e (i (h ⟨n, k⟩)) x| ≤ K * ‖h ⟨n, k⟩‖ :=
          le_of_not_gt fun hh => hx.1 ⟨j, hh⟩
        have hh := hT ⟨n, k⟩ ⟨x, hx.2⟩
        change e (i (h ⟨n, k⟩)) x = hat ⟨n, k⟩ (t x) at hh
        rw [hh, abs_of_nonneg (hat_bounds _ _).1] at hgood
        have hr : radius n / 2 ≤ K * ‖h ⟨n, k⟩‖ := hxk.trans hgood
        have hr' : radius n ^ 2 ≤ (2 * K * ‖h ⟨n, k⟩‖) ^ 2 := by
          exact pow_le_pow_left₀ (radius_pos _).le (by linarith) 2
        calc
          _ ≤ ν (S k) := measure_mono Set.inter_subset_right
          _ ≤ ENNReal.ofReal (C * radius n ^ 2) := slab ⟨n, k⟩
          _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            dsimp [A]
            calc
              _ ≤ C * (2 * K * ‖h ⟨n, k⟩‖) ^ 2 := mul_le_mul_of_nonneg_left hr' hC.le
              _ = _ := by ring)
      · rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty]
        positivity
    have hs' : ν E ≤ ENNReal.ofReal (A * ∑ k : Fin (4 ^ n + 1), ‖h ⟨n, k⟩‖ ^ 2) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
      exact (measure_mono hcover).trans ((measure_iUnion_fintype_le ν _).trans
        (Finset.sum_le_sum fun k _ => hs k))
    exact hElo.trans (by
      have h := (ENNReal.toReal_le_toReal (measure_ne_top ν E) ENNReal.ofReal_ne_top).mpr hs'
      rwa [ENNReal.toReal_ofReal (by positivity)] at h)
  have hsum := Finset.sum_le_sum (s := Finset.range N) fun n hn => hlevel n hn
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum] at hsum
  have he := lift_energy T s
  change (∑ j ∈ s, ‖h j‖ ^ 2) ≤ ‖T‖ ^ 2 at he
  dsimp [s] at he
  rw [Finset.sum_sigma] at he
  have hf := hsum.trans (mul_le_mul_of_nonneg_left he hA.le)
  exact (not_lt_of_ge hf) ((div_lt_iff₀ (by positivity)).mp hN)

private def coord {d : ℕ} (j : Fin d) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (x.ofLp j + R) / (2 * R)

private lemma coord_range {d : ℕ} (j : Fin d) {R : ℝ} (hR : 1 ≤ R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    coord j R x ∈ Icc (0 : ℝ) 1 := by
  have h := abs_le.mp ((PiLp.norm_apply_le x j).trans hx)
  exact ⟨div_nonneg (by linarith [h.1]) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith [h.2])⟩

private lemma coord_dist {d : ℕ} (j : Fin d) {R : ℝ} (hR : 1 ≤ R)
    (x y : EuclideanSpace ℝ (Fin d)) : |coord j R x - coord j R y| ≤ dist x y := by
  unfold coord
  rw [← sub_div, show x.ofLp j + R - (y.ofLp j + R) = (x - y).ofLp j by simp, abs_div,
    abs_of_pos (by positivity : 0 < 2 * R), dist_eq_norm]
  exact (div_le_self (abs_nonneg _) (by linarith)).trans (PiLp.norm_apply_le (x - y) j)

private lemma coord_slab {d : ℕ} (j : Fin d) {R : ℝ} (hR : 1 ≤ R)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (hb : ∀ x ∈ Ω, ‖x‖ ≤ R) (k : HatIndex) :
    volume.restrict Ω {x | radius k.1 / 2 ≤ hat k (coord j R x)} ≤
      ENNReal.ofReal ((2 * R) ^ d * radius k.1 ^ 2) := by
  classical
  let c : ℝ := k.2.val
  let L := (2 * R) * ((c - 1 / 2) / grid k.1) - R
  let U := (2 * R) * ((c + 1 / 2) / grid k.1) - R
  let a : Fin d → ℝ := Function.update (fun _ => -R) j L
  let b : Fin d → ℝ := Function.update (fun _ => R) j U
  have h2R : 0 < 2 * R := by positivity
  have hg := grid_pos k.1
  have hlen : U - L = (2 * R) * radius k.1 ^ 2 := by
    have hr := grid_mul_radius_sq k.1
    have he : (1 : ℝ) / grid k.1 = radius k.1 ^ 2 := by
      apply (div_eq_iff hg.ne').mpr
      rw [mul_comm, hr]
    dsimp [U, L]
    rw [← he]
    ring
  have hsub : {x | radius k.1 / 2 ≤ hat k (coord j R x)} ∩ Ω ⊆
      WithLp.ofLp ⁻¹' (Icc a b) := by
    rintro x ⟨hx, hxΩ⟩
    have hr := radius_pos k.1
    change radius k.1 / 2 ≤ radius k.1 * max 0 (1 - |grid k.1 * coord j R x - c|) at hx
    have ht : (1 / 2 : ℝ) ≤ max 0 (1 - |grid k.1 * coord j R x - c|) := by
      apply (mul_le_mul_iff_right₀ hr).mp
      simpa [div_eq_mul_inv] using hx
    have ha : |grid k.1 * coord j R x - c| ≤ 1 / 2 := by
      by_contra hn
      have hm : max 0 (1 - |grid k.1 * coord j R x - c|) < 1 / 2 :=
        max_lt (by norm_num) (by linarith [lt_of_not_ge hn])
      exact (not_lt_of_ge ht) hm
    have hld : (c - 1 / 2) / grid k.1 ≤ coord j R x :=
      (div_le_iff₀ hg).mpr (by linarith [(abs_le.mp ha).1])
    have hud : coord j R x ≤ (c + 1 / 2) / grid k.1 :=
      (le_div_iff₀ hg).mpr (by linarith [(abs_le.mp ha).2])
    have hl := (le_div_iff₀ h2R).mp hld
    have hu := (div_le_iff₀ h2R).mp hud
    change _ ≤ (x.ofLp j + R) at hl
    change (x.ofLp j + R) ≤ _ at hu
    have hc (l : Fin d) : -R ≤ x.ofLp l ∧ x.ofLp l ≤ R :=
      abs_le.mp ((PiLp.norm_apply_le x l).trans (hb x hxΩ))
    change a ≤ x.ofLp ∧ x.ofLp ≤ b
    constructor
    · intro l
      by_cases hlj : l = j
      · subst l
        simpa [a, L, mul_comm (2 * R), sub_le_iff_le_add] using hl
      · simpa [a, Function.update_of_ne hlj] using (hc l).1
    · intro l
      by_cases hlj : l = j
      · subst l
        simpa [b, U, le_sub_iff_add_le, mul_comm (2 * R)] using hu
      · simpa [b, Function.update_of_ne hlj] using (hc l).2
  rw [Measure.restrict_apply' hΩ]
  calc
    _ ≤ volume (WithLp.ofLp ⁻¹' Icc a b) := measure_mono hsub
    _ = volume (Icc a b) := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (show MeasurableSet (Icc a b) from measurableSet_Icc).nullMeasurableSet
    _ = _ := by
      rw [Real.volume_Icc_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hprod : ∏ l ∈ Finset.univ.erase j, ENNReal.ofReal (b l - a l) =
          (ENNReal.ofReal (2 * R)) ^ (d - 1) := by
        calc
          _ = ∏ _l ∈ Finset.univ.erase j, ENNReal.ofReal (2 * R) := by
            apply Finset.prod_congr rfl
            intro l hl
            simp [a, b, Function.update_of_ne (Finset.ne_of_mem_erase hl), two_mul]
          _ = _ := by simp
      have hd : d - 1 + 1 = d := Nat.sub_add_cancel (by exact j.isLt.trans_le' (Nat.zero_le _))
      rw [hprod, show b j - a j = U - L by simp [a, b], hlen,
        ENNReal.ofReal_mul h2R.le, mul_right_comm, ← pow_succ', hd,
        ← ENNReal.ofReal_pow h2R.le, ← ENNReal.ofReal_mul (by positivity)]

end
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214402.main) := by
  classical
  rintro ⟨d, Ω, W, w₁, w₂, w₃, w₄, w₅, w₆, H, h₁, h₂, h₃, h₄,
    i, μ, e, hd, hbd, hΩ, hvol, aws, me, zero, small, hcov⟩
  letI := w₁
  letI := w₂
  letI := w₃
  letI := w₄
  letI := w₅
  letI := w₆
  letI := h₁
  letI := h₂
  letI := h₃
  letI := h₄
  let ν := volume.restrict Ω
  letI : IsFiniteMeasure ν :=
    ⟨by simpa [ν] using hbd.measure_lt_top (μ := volume)⟩
  have hs : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ w : W, ‖w‖ < η →
      ν {x | ε ≤ |e w x|} < ENNReal.ofReal δ := by
    intro ε hε δ hδ
    obtain ⟨η, hη, h⟩ := small ε hε δ hδ
    refine ⟨η, hη, fun w hw => ?_⟩
    change volume.restrict Ω {x | ε ≤ |e w x|} < _
    rw [Measure.restrict_apply' hΩ]
    convert h w hw using 2
    ext x
    exact and_comm
  obtain ⟨K, hK, ge⟩ := OMA.gaussian_eval_bound i μ aws e me hs
  obtain ⟨r, hr⟩ := hbd.exists_norm_le
  let R := max r 1
  have hR : 1 ≤ R := le_max_right _ _
  have hb : ∀ x ∈ Ω, ‖x‖ ≤ R := fun x hx => (hr x hx).trans (le_max_left _ _)
  let j : Fin d := ⟨0, hd⟩
  let t := OMA.coord j R
  have ht : ∀ x ∈ Ω, t x ∈ Icc (0 : ℝ) 1 := fun x hx => OMA.coord_range j hR (hb x hx)
  have hlt (x y : Ω) : |t x.1 - t y.1| ≤ dist x y := OMA.coord_dist j hR x.1 y.1
  obtain ⟨T, hT⟩ := OMA.hat_lift hΩ i aws.2.1 e zero hs hcov t ht hlt
  exact OMA.hat_obstruction hΩ hvol i e me K hK ge t ht ((2 * R) ^ d) (by positivity)
    (OMA.coord_slab j hR hΩ hb) T hT
