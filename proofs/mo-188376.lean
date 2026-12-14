import OMAStatements.S_mo_188376

/-
Crux. For every n : ℕ, p : ℝ, F : HardyDual n p, and R : ℝ with
0 < R, if every a : Hardy n p satisfying IsAtom p a.val has
‖F.val a‖ ≤ R, then every f : Hardy n p satisfies
‖F.val f‖ ≤ R * hardyNorm f.

For each atomic expansion, at every N the evaluation on f is the
sum of the first N atom evaluations plus evaluation on the Hardy tail.
The given bound on F controls this tail by the sum of the remaining
absolute coefficients, which tends to zero.
-/

open OMA.S_mo_188376
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

private noncomputable def hardyAtom {n : ℕ} {p : ℝ}
    (a : IntegrableClass n) (ha : IsAtom p a) : Hardy n p :=
  ⟨a, by
    refine ⟨fun j => if j = 0 then 1 else 0, fun _ => a, ?_, fun _ => ha, ?_⟩
    · have hs := hasSum_single (f := fun j : ℕ => ‖(if j = 0 then (1 : ℂ) else 0)‖)
        0 (fun j hj => by simp [hj])
      exact hs.summable
    · have hs := hasSum_single (f := fun j : ℕ => (if j = 0 then (1 : ℂ) else 0) • a)
        0 (fun j hj => by simp [hj])
      simpa using hs⟩

private theorem hardyNorm_le_cost {n : ℕ} {p : ℝ} {f : Hardy n p} {coeff atoms}
    (h : AtomicExpansion p f.val coeff atoms) :
    hardyNorm f ≤ ∑' j, ‖coeff j‖ := by
  apply csInf_le
  · exact ⟨0, by
      rintro r ⟨d, a, _, rfl⟩
      exact tsum_nonneg fun j => norm_nonneg _⟩
  · exact ⟨coeff, atoms, h, rfl⟩

private theorem atom_bound_extends {n : ℕ} {p : ℝ} (F : HardyDual n p) (R : ℝ)
    (hR : 0 < R) (hAtom : ∀ a : Hardy n p, IsAtom p a.val → ‖F.val a‖ ≤ R)
    (f : Hardy n p) : ‖F.val f‖ ≤ R * hardyNorm f := by
  have hCost (coeff atoms) (h : AtomicExpansion p f.val coeff atoms) :
      ‖F.val f‖ ≤ R * ∑' j, ‖coeff j‖ := by
    obtain ⟨hcoeff, hatoms, hsum⟩ := h
    obtain ⟨C, hC, hbound⟩ := F.property.2
    let atom (j : ℕ) : Hardy n p := hardyAtom (atoms j) (hatoms j)
    let partialSum (N : ℕ) := ∑ j ∈ Finset.range N, coeff j • atoms j
    let tail (N : ℕ) : Hardy n p :=
      ⟨f.val - partialSum N, ⟨fun j => coeff (j + N), fun j => atoms (j + N),
        (summable_nat_add_iff N).2 hcoeff, fun j => hatoms (j + N),
        (hasSum_nat_add_iff' N).2 hsum⟩⟩
    have hstep (N : ℕ) : F.val (tail N) = coeff N * F.val (atom N) + F.val (tail (N + 1)) := by
      apply F.property.1
      change f.val - partialSum N = coeff N • atoms N + (f.val - partialSum (N + 1))
      simp only [partialSum, Finset.sum_range_succ]
      abel
    have hinv (N : ℕ) :
        F.val f = (∑ j ∈ Finset.range N, coeff j * F.val (atom j)) + F.val (tail N) := by
      induction N with
      | zero =>
        have heq : tail 0 = f := Subtype.ext (by simp [tail, partialSum])
        simp [heq]
      | succ N ih =>
        calc
          F.val f = (∑ j ∈ Finset.range N, coeff j * F.val (atom j)) + F.val (tail N) := ih
          _ = _ := by rw [hstep N, Finset.sum_range_succ, add_assoc]
    let cost := ∑' j, ‖coeff j‖
    let part (N : ℕ) := ∑ j ∈ Finset.range N, ‖coeff j‖
    have htail (N : ℕ) : hardyNorm (tail N) ≤ cost - part N := by
      have heq : part N + (∑' j, ‖coeff (j + N)‖) = cost :=
        Summable.sum_add_tsum_nat_add N hcoeff
      have hc := hardyNorm_le_cost (f := tail N)
        (coeff := fun j => coeff (j + N)) (atoms := fun j => atoms (j + N))
        ⟨(summable_nat_add_iff N).2 hcoeff, fun j => hatoms (j + N),
          (hasSum_nat_add_iff' N).2 hsum⟩
      linarith only [heq, hc]
    have hN (N : ℕ) : ‖F.val f‖ ≤ R * part N + C * (cost - part N) := by
      rw [hinv N]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · calc
          ‖∑ j ∈ Finset.range N, coeff j * F.val (atom j)‖ ≤
              ∑ j ∈ Finset.range N, ‖coeff j * F.val (atom j)‖ := norm_sum_le _ _
          _ ≤ R * part N := by
            change _ ≤ R * (∑ j ∈ Finset.range N, ‖coeff j‖)
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j _
            rw [norm_mul, mul_comm R]
            exact mul_le_mul_of_nonneg_left (hAtom (atom j) (hatoms j)) (norm_nonneg _)
      · exact (hbound _).trans (mul_le_mul_of_nonneg_left (htail N) hC)
    have hpart : Tendsto part atTop (𝓝 cost) := hcoeff.hasSum.tendsto_sum_nat
    have hlim : Tendsto (fun N => R * part N + C * (cost - part N)) atTop (𝓝 (R * cost)) := by
      simpa using (tendsto_const_nhds.mul hpart).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpart) :
          Tendsto (fun N => C * (cost - part N)) atTop (𝓝 (C * (cost - cost))))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hN)
  rw [mul_comm]
  apply (div_le_iff₀ hR).mp
  apply le_csInf
  · obtain ⟨coeff, atoms, h⟩ := f.property
    exact ⟨_, coeff, atoms, h, rfl⟩
  · rintro r ⟨coeff, atoms, h, rfl⟩
    apply (div_le_iff₀ hR).mpr
    rw [mul_comm]
    exact hCost coeff atoms h

private theorem cube_measurable {n : ℕ} (Q : Cube n) : MeasurableSet Q.carrier :=
  measurableSet_Icc

private theorem cube_volume {n : ℕ} (Q : Cube n) :
    (volume : Measure (Point n)) Q.carrier = ENNReal.ofReal Q.side ^ n := by
  rw [Cube.carrier, Real.volume_Icc_pi]
  simp

private theorem cube_volume_pos {n : ℕ} (Q : Cube n) :
    0 < (volume : Measure (Point n)) Q.carrier := by
  rw [cube_volume]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr Q.side_pos).ne')

private theorem cube_volume_ne_top {n : ℕ} (Q : Cube n) :
    (volume : Measure (Point n)) Q.carrier ≠ ∞ := by
  rw [cube_volume]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private theorem atom_integral_norm_le_one {n : ℕ} {p : ℝ} (hp : 1 < p)
    {a : IntegrableClass n} (ha : IsAtom p a) :
    (∫ x, ‖a x‖ ∂volume) ≤ 1 := by
  obtain ⟨Q, hsupp, hLp, _⟩ := ha
  let μ : Measure (Point n) := volume
  let m := μ Q.carrier
  have hr : eLpNorm a 1 μ = eLpNorm a 1 (μ.restrict Q.carrier) := by
    rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm,
      ← lintegral_indicator (cube_measurable Q)]
    apply lintegral_congr_ae
    filter_upwards [hsupp] with x hx
    by_cases hmem : x ∈ Q.carrier
    · simp [hmem]
    · simp [hmem, hx hmem]
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp.le
  have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp'
    ((Lp.aestronglyMeasurable a).mono_measure (Measure.restrict_le_self : μ.restrict Q.carrier ≤ μ))
  have hle : eLpNorm a 1 μ ≤ 1 := calc
    _ = eLpNorm a 1 (μ.restrict Q.carrier) := hr
    _ ≤ eLpNorm a (ENNReal.ofReal p) (μ.restrict Q.carrier) * m ^ (1 - 1 / p) := by
      simpa [m, ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] using hcompare
    _ ≤ m ^ (1 / p - 1) * m ^ (1 - 1 / p) :=
      mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hLp) _
    _ = 1 := by
      rw [← ENNReal.rpow_add _ _ (cube_volume_pos Q).ne' (cube_volume_ne_top Q),
        sub_add_sub_cancel, sub_self, ENNReal.rpow_zero]
  have hreal := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hle
  rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable a)]
  simpa only [eLpNorm_one_eq_lintegral_enorm, ENNReal.toReal_one] using hreal

private def unitCube : Cube 1 :=
  ⟨fun _ => 0, 1, by norm_num⟩

private noncomputable def sampleCube : Cube 1 :=
  ⟨fun _ => 3 / 4, 1 / 4, by norm_num⟩

private noncomputable def sample : Point 1 → ℂ :=
  sampleCube.carrier.indicator (fun _ => 1)

private theorem sample_norm_le_one (x : Point 1) : ‖sample x‖ ≤ 1 := by
  by_cases hx : x ∈ sampleCube.carrier <;> simp [sample, hx]

private theorem sample_center_bound (x : Point 1) : ‖sample x - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
  by_cases hx : x ∈ sampleCube.carrier
  · rw [sample, Set.indicator_of_mem hx]
    change ‖(1 : ℂ) - 1 / 2‖ ≤ 1 / 2
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
    norm_num [norm_div]
  · norm_num [sample, hx, norm_div]

private theorem sample_measurable : Measurable sample :=
  measurable_const.indicator (cube_measurable sampleCube)

private theorem sample_integrable : Integrable sample volume :=
  (integrable_indicator_iff (cube_measurable sampleCube)).2
    (integrableOn_const (cube_volume_ne_top sampleCube))

private theorem cube_mean_sample_norm_le_one (Q : Cube 1) : ‖cubeMean Q sample‖ ≤ 1 := by
  have hpos : 0 < (volume Q.carrier).toReal :=
    ENNReal.toReal_pos (cube_volume_pos Q).ne' (cube_volume_ne_top Q)
  have hi : ‖∫ x in Q.carrier, sample x ∂volume‖ ≤ (volume Q.carrier).toReal := by
    simpa only [one_mul, Measure.real] using
      norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (cube_volume_ne_top Q))
        (fun x _ => sample_norm_le_one x)
  rw [cubeMean, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel₀ hpos.ne')

private noncomputable def sampleBMO : BMO 1 :=
  ⟨sample, sample_integrable.locallyIntegrable, by
    apply lt_of_le_of_lt (b := ENNReal.ofReal 2) _ ENNReal.ofReal_lt_top
    simp only [oscillationNorm, ENNReal.rpow_one, div_one]
    apply iSup_le
    intro Q
    have hnorm (x : Point 1) : ‖sample x - cubeMean Q sample‖ₑ ≤ ENNReal.ofReal 2 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal <| (norm_sub_le _ _).trans <|
        (add_le_add (sample_norm_le_one x) (cube_mean_sample_norm_le_one Q)).trans_eq (by norm_num)
    have hint : (∫⁻ x in Q.carrier, ‖sample x - cubeMean Q sample‖ₑ ∂volume) ≤
        ENNReal.ofReal 2 * volume Q.carrier := calc
      _ ≤ ∫⁻ _ in Q.carrier, ENNReal.ofReal 2 ∂volume := lintegral_mono hnorm
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
    calc
      _ ≤ (volume Q.carrier)⁻¹ * (ENNReal.ofReal 2 * volume Q.carrier) :=
        mul_le_mul_right hint _
      _ = _ := by
        rw [mul_comm (ENNReal.ofReal 2), ← mul_assoc,
          ENNReal.inv_mul_cancel (cube_volume_pos Q).ne' (cube_volume_ne_top Q), one_mul]⟩

private theorem sample_pairing_bound {p : ℝ} (hp : 1 < p) {a : IntegrableClass 1}
    (ha : IsAtom p a) : ‖∫ x, sample x * a x ∂volume‖ ≤ 1 / 2 := by
  have ha' := ha
  obtain ⟨_, _, _, hzero⟩ := ha'
  have hai := L1.integrable_coeFn a
  have hdom : ∀ x, ‖(sample x - (1 / 2 : ℂ)) * a x‖ ≤ (1 / 2 : ℝ) * ‖a x‖ := by
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (sample_center_bound x) (norm_nonneg _)
  have hgi := hai.norm.const_mul (1 / 2 : ℝ)
  have hprod : Integrable (fun x => (sample x - (1 / 2 : ℂ)) * a x) volume :=
    hgi.mono' ((sample_measurable.sub measurable_const).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable a)) (Eventually.of_forall hdom)
  have hcenter : (∫ x, sample x * a x ∂volume) =
      ∫ x, (sample x - (1 / 2 : ℂ)) * a x ∂volume := calc
    _ = ∫ x, (sample x - (1 / 2 : ℂ)) * a x + (1 / 2 : ℂ) * a x ∂volume := by
      congr 1
      funext x
      ring
    _ = _ := by
      rw [integral_add hprod (hai.const_mul _), integral_const_mul, hzero, mul_zero, add_zero]
  rw [hcenter]
  calc
    _ ≤ ∫ x, (1 / 2 : ℝ) * ‖a x‖ ∂volume :=
      norm_integral_le_of_norm_le hgi (Eventually.of_forall hdom)
    _ ≤ _ := by
      rw [integral_const_mul]
      simpa using mul_le_mul_of_nonneg_left (atom_integral_norm_le_one hp ha)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)

private theorem sampleCube_subset : sampleCube.carrier ⊆ unitCube.carrier := by
  apply Set.Icc_subset_Icc
  · intro i
    norm_num [unitCube, sampleCube]
  · intro i
    norm_num [unitCube, sampleCube]

private theorem volume_unitCube : volume unitCube.carrier = 1 := by
  simp [cube_volume, unitCube]

private theorem volume_sampleCube : volume sampleCube.carrier = ENNReal.ofReal (1 / 4) := by
  simp [cube_volume, sampleCube]

private theorem unitCube_mean : cubeMean unitCube sample = 1 / 4 := by
  rw [cubeMean, volume_unitCube, ENNReal.toReal_one, inv_one, one_smul, sample,
    setIntegral_indicator (cube_measurable sampleCube),
    Set.inter_eq_right.mpr sampleCube_subset, integral_const, Measure.real,
    Measure.restrict_apply_univ, volume_sampleCube, ENNReal.toReal_ofReal (by norm_num)]
  norm_num [Complex.real_smul]

private theorem sample_oscillation_gt :
    ENNReal.ofReal (1 / 2) < oscillationNorm 4 sample := by
  have hfour (x : ℝ≥0∞) : x ^ (4 : ℝ) = x ^ (4 : ℕ) :=
    ENNReal.rpow_natCast x 4
  have hval (x : Point 1) (hx : x ∈ sampleCube.carrier) :
      ‖sample x - cubeMean unitCube sample‖ₑ = ENNReal.ofReal (3 / 4) := by
    rw [unitCube_mean, sample, Set.indicator_of_mem hx]
    change ‖(1 : ℂ) - 1 / 4‖ₑ = ENNReal.ofReal (3 / 4)
    rw [show (1 : ℂ) - 1 / 4 = (↑(3 / 4 : ℝ) : ℂ) by norm_num,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hbase : ENNReal.ofReal (81 / 1024) ≤
      ∫⁻ x in unitCube.carrier, ‖sample x - cubeMean unitCube sample‖ₑ ^ (4 : ℝ) ∂volume := calc
    _ = ∫⁻ _ in sampleCube.carrier, (ENNReal.ofReal (3 / 4)) ^ (4 : ℝ) ∂volume := by
      rw [lintegral_const, Measure.restrict_apply_univ, volume_sampleCube, hfour,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4),
        ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    _ = ∫⁻ x in sampleCube.carrier, ‖sample x - cubeMean unitCube sample‖ₑ ^ (4 : ℝ) ∂volume := by
      apply setLIntegral_congr_fun (cube_measurable sampleCube)
      intro x hx
      change ENNReal.ofReal (3 / 4) ^ (4 : ℝ) = ‖sample x - cubeMean unitCube sample‖ₑ ^ (4 : ℝ)
      rw [hval x hx]
    _ ≤ _ := lintegral_mono_set sampleCube_subset
  unfold oscillationNorm
  refine lt_of_lt_of_le ?_ (le_iSup _ unitCube)
  rw [volume_unitCube, inv_one, one_mul]
  by_contra! hle
  have hpow := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 4)
  rw [← ENNReal.rpow_mul, show (1 : ℝ) / 4 * 4 = 1 by norm_num, ENNReal.rpow_one,
    hfour, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hpow
  have hlt : ENNReal.ofReal ((1 / 2 : ℝ) ^ (4 : ℕ)) < ENNReal.ofReal (81 / 1024) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact (not_lt_of_ge (hbase.trans hpow)) hlt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188376.main) := by
  intro h
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  obtain ⟨T, _, _, _, hpair, hiso⟩ := h 1 (by norm_num) (4 / 3) hp
  let F := T sampleBMO
  have hAtom (a : Hardy 1 (4 / 3)) (ha : IsAtom (4 / 3) a.val) :
      ‖F.val a‖ ≤ 1 / 2 := by
    change ‖(T sampleBMO).val a‖ ≤ 1 / 2
    rw [hpair sampleBMO a ha]
    exact sample_pairing_bound hp ha
  have hdual : dualNorm F ≤ 1 / 2 := by
    apply Real.sSup_le _ (by norm_num)
    rintro r ⟨f, hf, rfl⟩
    have hb := atom_bound_extends F (1 / 2) (by norm_num) hAtom f
    calc
      _ ≤ (1 / 2 : ℝ) * hardyNorm f := hb
      _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hf (by norm_num)
      _ = _ := mul_one _
  have hiso' := hiso sampleBMO
  rw [show (4 / 3 : ℝ) / (4 / 3 - 1) = 4 by norm_num] at hiso'
  have hle : oscillationNorm 4 sample ≤ ENNReal.ofReal (1 / 2) :=
    hiso'.symm.trans_le (ENNReal.ofReal_le_ofReal hdual)
  exact (not_lt_of_ge hle) sample_oscillation_gt
