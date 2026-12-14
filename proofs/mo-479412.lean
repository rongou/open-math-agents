import OMAStatements.S_mo_479412
-- Credit: @evstki

/-!
For the walk in [MathOverflow 479412](https://mathoverflow.net/questions/479412),
conditioning on the jump count gives the finite-time survival probability.
The strong law for waiting times and bounds on the discrete walk give the power-boundary threshold.
-/

open OMA.S_mo_479412 MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace OMA.P_mo_479412

noncomputable section

private abbrev waits := Measure.infinitePi fun _ : ℕ => expMeasure 1
private abbrev bits := Measure.infinitePi fun _ : ℕ => stepLaw

private instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private instance : IsProbabilityMeasure stepLaw := ⟨by
  simp [stepLaw, ← two_mul, ENNReal.mul_inv_cancel]⟩

private instance : IsProbabilityMeasure walkLaw := by
  unfold walkLaw
  infer_instance

private theorem waitTail {u : ℝ} (hu : 0 ≤ u) :
    expMeasure 1 (Ioi u) = ENNReal.ofReal (Real.exp (-u)) := by
  have h := cdf_expMeasure_eq (r := 1) zero_lt_one u
  rw [cdf_eq_real, if_pos hu, one_mul] at h
  rw [← ofReal_measureReal, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, h]
  ring_nf

private theorem positiveWaits : ∀ᵐ x ∂waits, ∀ i, 0 < x i := by
  have h := waitTail (u := 0) le_rfl
  simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one] at h
  have h' : ∀ᵐ x ∂expMeasure 1, 0 < x := (mem_ae_iff_prob_eq_one measurableSet_Ioi).2 h
  exact ae_all_iff.2 fun i => (measurePreserving_eval_infinitePi _ i).quasiMeasurePreserving.ae h'

private theorem meanWait : ∫ x, x ∂expMeasure 1 = 1 := by
  change ∫ x, x ∂volume.withDensity (gammaPDF 1 1) = 1
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 1) (by unfold gammaPDF; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ => (gammaPDF 1 1 x).toReal • x) =
      (Ici (0 : ℝ)).indicator (fun x => x * Real.exp (-x)) := by
    funext x
    by_cases h : 0 ≤ x
    · simp [gammaPDF_of_nonneg h, ENNReal.toReal_ofReal, (Real.exp_pos _).le, h, mul_comm]
    · simp [gammaPDF_of_neg (lt_of_not_ge h), h]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) zero_lt_one
  norm_num [Real.Gamma_nat_eq_factorial] at h
  simpa using h

private theorem averageWaits : ∀ᵐ x ∂waits,
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, x i) / (n : ℝ)) atTop (𝓝 1) := by
  have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure 1)
  have hi : Integrable id (expMeasure 1) := Integrable.of_integral_ne_zero (by
    change (∫ x, x ∂expMeasure 1) ≠ 0
    rw [meanWait]
    norm_num)
  have he : ∫ x, x 0 ∂waits = 1 := by
    rw [← meanWait, ← (mp 0).map_eq]
    exact (integral_map (mp 0).measurable.aemeasurable (by fun_prop : AEStronglyMeasurable id _)).symm
  rw [← he]
  exact strong_law_ae_real (fun i (x : ℕ → ℝ) => x i)
    ((mp 0).integrable_comp (by fun_prop : AEStronglyMeasurable id (expMeasure 1)) |>.2 hi)
    (fun _ _ hij => (iIndepFun_infinitePi (X := fun (_ : ℕ) (u : ℝ) => u)
      (by fun_prop)).indepFun hij)
    (fun i => ⟨(mp i).measurable.aemeasurable, (mp 0).measurable.aemeasurable,
      (mp i).map_eq.trans (mp 0).map_eq.symm⟩)

private def firstCoords {A : Type*} (k : ℕ) (x : ℕ → A) (i : Fin k) := x i

private theorem prefixLaw {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (firstCoords (A := A) k) (Measure.infinitePi fun _ : ℕ => μ)
      (Measure.pi fun _ : Fin k => μ) := by
  refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply i.val, ?_⟩
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective

private def partialSums {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), x j

-- The matrix taking waiting times to arrival times is unit lower triangular.
private theorem partialSums_preserving (k : ℕ) :
    MeasurePreserving (@partialSums k) volume volume := by
  let M : Matrix (Fin k) (Fin k) ℝ := fun i j => if j ≤ i then 1 else 0
  have hM : M.IsLowerTriangular := fun _ _ h => if_neg (not_le_of_gt h)
  have hd : M.det = 1 := by simp [M.det_of_isLowerTriangular hM, M]
  have he : (M.toLin' : (Fin k → ℝ) → (Fin k → ℝ)) = partialSums := by
    funext x i
    change ∑ j, M i j * x j = _
    simp [M, partialSums, Finset.sum_filter,
      ite_mul]
  rw [← he]
  refine ⟨M.toLin'.continuous_on_pi.measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by simp [LinearMap.det_toLin', hd])]
  simp [LinearMap.det_toLin', hd]

private theorem prefixSum {A : Type*} [AddCommMonoid A] {k : ℕ} (x : ℕ → A) (i : Fin k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin k => j ≤ i), x j =
      ∑ j ∈ Finset.range (i.val + 1), x j := by
  let e : Fin k ↪ ℕ := Fin.valEmbedding
  have he : (Finset.univ.filter (fun j : Fin k => j ≤ i)).map e = Finset.range (i.val + 1) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      change a.val < i.val + 1
      exact Nat.lt_succ_of_le ha
    · intro hj
      exact ⟨⟨j, by omega⟩, Nat.le_of_lt_succ hj, rfl⟩
  rw [← he, Finset.sum_map]
  rfl

private theorem arrival_partial {k : ℕ} (ω : Trajectory) (i : Fin k) :
    partialSums (firstCoords k ω.1) i = arrival ω (i.val + 1) := prefixSum _ _

private theorem site_word {k : ℕ} (z : ℤ) (ω : Trajectory) (i : Fin k) :
    wordSite z (firstCoords k ω.2) i = site z ω (i.val + 1) :=
  congrArg (z + ·) (prefixSum (fun j => if ω.2 j then (1 : ℤ) else -1) i)

private theorem productIntegral {k : ℕ} (μ : Fin k → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ∏ i, f (x i) ∂Measure.pi μ = ∏ i, ∫⁻ u, f u ∂μ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.zero_succAbove, cast_eq]
    rw [lintegral_prod_mul (f := f) (g := fun x : Fin k → ℝ => ∏ i, f (x i))
      hf.aemeasurable (Measurable.aemeasurable (by fun_prop)), ih]

private theorem finiteWaitDensity (k : ℕ) :
    (Measure.pi fun _ : Fin k => expMeasure 1) =
      volume.withDensity (fun x : Fin k → ℝ => ∏ i, exponentialPDF 1 (x i)) := by
  have hm : Measurable (exponentialPDF 1) := by unfold exponentialPDF; fun_prop
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change ∫⁻ x, _ ∂(Measure.pi fun _ : Fin k => (volume : Measure ℝ)).restrict _ = _
  rw [Measure.restrict_pi_pi, productIntegral _ _ hm]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

private theorem finiteCoordinates (k : ℕ) :
    MeasurePreserving (fun ω : Trajectory => ((firstCoords k ω.1, firstCoords k ω.2), ω.1 k))
      walkLaw (((Measure.pi fun _ : Fin k => expMeasure 1).prod
        (Measure.pi fun _ : Fin k => stepLaw)).prod (expMeasure 1)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => expMeasure 1)
    (Fin.last k)).comp (prefixLaw (expMeasure 1) (k + 1))
  have h' : MeasurePreserving (fun x : ℕ → ℝ => (x k, firstCoords k x)) waits
      ((expMeasure 1).prod (Measure.pi fun _ : Fin k => expMeasure 1)) := by
    convert h using 1
    ext x
    · rfl
    · simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rfl
  exact (Measure.measurePreserving_swap.comp
    ((measurePreserving_prodAssoc _ _ _).comp (h'.prod (prefixLaw stepLaw k))))

private def legal {k : ℕ} (l u : ℝ → ℝ) (z : ℤ) (a : Fin k → ℝ) (b : Fin k → Bool) :=
  l 0 < (z : ℝ) ∧ (z : ℝ) < u 0 ∧
  ∀ i, l (a i) < (wordSite z b i : ℝ) ∧ (wordSite z b i : ℝ) < u (a i)

private theorem legal_meas {k : ℕ} {l u : ℝ → ℝ} (hl : Antitone l) (hu : Monotone u)
    (z : ℤ) : MeasurableSet {p : (Fin k → ℝ) × (Fin k → Bool) | legal l u z p.1 p.2} := by
  have ml := hl.measurable
  have mu := hu.measurable
  have mw (i : Fin k) : Measurable (fun b : Fin k → Bool => (wordSite z b i : ℝ)) :=
    measurable_of_finite _
  unfold legal
  rw [measurableSet_setOfPred]
  apply Measurable.and measurable_const
  apply Measurable.and measurable_const
  apply Measurable.forall
  intro i
  exact ((ml.comp ((measurable_pi_apply i).comp measurable_fst)).lt ((mw i).comp measurable_snd)).and
    (((mw i).comp measurable_snd).lt (mu.comp ((measurable_pi_apply i).comp measurable_fst)))

private theorem legalCount_meas {k : ℕ} {l u : ℝ → ℝ} (hl : Antitone l) (hu : Monotone u)
    (z : ℤ) : Measurable (fun a : Fin k → ℝ => legalCount l u z a) := by
  classical
  have he (a : Fin k → ℝ) : legalCount l u z a =
      ∑ b : Fin k → Bool, if legal l u z a b then 1 else 0 := by
    simp only [legalCount, legal, Finset.card_filter]
    congr 1
    funext b
    split_ifs with h <;> simp [h]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun b _ => Measurable.ite
    ((legal_meas hl hu z).preimage (measurable_id.prodMk measurable_const))
    measurable_const measurable_const

private theorem legalMass {k : ℕ} (l u : ℝ → ℝ) (z : ℤ) (a : Fin k → ℝ) :
    (Measure.pi fun _ : Fin k => stepLaw) {b | legal l u z a b} =
      ((2 : ℝ≥0∞)⁻¹) ^ k * legalCount l u z a := by
  classical
  have hs (b : Bool) : stepLaw {b} = (2 : ℝ≥0∞)⁻¹ := by cases b <;> simp [stepLaw]
  let s := Finset.univ.filter (legal l u z a)
  have hset : {b | legal l u z a b} = (s : Set (Fin k → Bool)) := by ext; simp [s]
  have hcard : legalCount l u z a = s.card := by
    unfold legalCount
    apply congrArg Finset.card
    ext b
    simp [s, legal]
  rw [hset, hcard]
  change (Measure.pi fun _ : Fin k => stepLaw) (s : Set (Fin k → Bool)) =
    ((2 : ℝ≥0∞)⁻¹) ^ k * s.card
  rw [← sum_measure_singleton]
  simp [Measure.pi_singleton, hs, mul_comm]

private theorem ordered_meas (k : ℕ) (t : ℝ) : MeasurableSet (orderedArrivals k t) := by
  unfold orderedArrivals StrictMono
  rw [measurableSet_setOfPred]
  apply Measurable.and
  · exact Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun _ =>
      (measurable_pi_apply i).lt (measurable_pi_apply j)
  · exact Measurable.forall fun i => (measurable_const.lt (measurable_pi_apply i)).and
      ((measurable_pi_apply i).le' measurable_const)

private theorem ordered_iff {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (x : Fin k → ℝ) :
    partialSums x ∈ orderedArrivals k t ↔ (∀ i, 0 < x i) ∧ ∑ i, x i ≤ t := by
  let y (j : ℕ) := if h : j < k then x ⟨j, h⟩ else 1
  let A (n : ℕ) := ∑ j ∈ Finset.range n, y j
  have hy (i : Fin k) : y i = x i := dif_pos i.isLt
  have ha (i : Fin k) : partialSums x i = A (i.val + 1) := by
    simpa only [partialSums, A, hy] using prefixSum y i
  have hk : ∑ i, x i = A k := by simpa only [hy] using Fin.sum_univ_eq_sum_range y k
  have hs (j : ℕ) : A (j + 1) = A j + y j := Finset.sum_range_succ _ _
  rw [hk]
  constructor
  · rintro ⟨hm, hb⟩
    constructor
    · intro i
      rcases i with ⟨j, hj⟩
      cases j with
      | zero => simpa [ha, A, y, hj] using (hb ⟨0, hj⟩).1
      | succ j =>
        have hj' : j < k := by omega
        have h := hm (show (⟨j, hj'⟩ : Fin k) < ⟨j + 1, hj⟩ from Nat.lt_succ_self _)
        simp only [ha, hs (j + 1), lt_add_iff_pos_right] at h
        simpa [y, hj] using h
    · cases k with
      | zero => simpa [A] using ht
      | succ n => simpa [ha] using (hb (Fin.last n)).2
  · rintro ⟨hp, hb⟩
    have hm : StrictMono A := strictMono_nat_of_lt_succ fun j => by
      rw [hs, lt_add_iff_pos_right]
      dsimp [y]
      split
      · exact hp _
      · norm_num
    constructor
    · intro i j hij
      simpa only [ha] using hm (Nat.succ_lt_succ hij)
    · intro i
      rw [ha]
      exact ⟨by simpa [A] using hm (Nat.zero_lt_succ i.val),
        (hm.monotone i.isLt).trans hb⟩

private def cell {k : ℕ} (l u : ℝ → ℝ) (z : ℤ) (t : ℝ) :
    Set (((Fin k → ℝ) × (Fin k → Bool)) × ℝ) :=
  {p | partialSums p.1.1 ∈ orderedArrivals k t ∧
    legal l u z (partialSums p.1.1) p.1.2 ∧ t - ∑ i, p.1.1 i < p.2}

private theorem cell_meas {k : ℕ} {l u : ℝ → ℝ} (hl : Antitone l) (hu : Monotone u)
    (z : ℤ) (t : ℝ) : MeasurableSet (cell (k := k) l u z t) := by
  have hp := (partialSums_preserving k).measurable
  exact ((ordered_meas k t).preimage (hp.comp (measurable_fst.comp measurable_fst))).inter
    (((legal_meas hl hu z).preimage ((hp.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))).inter (measurableSet_lt (by fun_prop) measurable_snd))

private def jumpCell (l u : ℝ → ℝ) (z : ℤ) (t : ℝ) (k : ℕ) : Set Trajectory :=
  (fun ω : Trajectory => ((firstCoords k ω.1, firstCoords k ω.2), ω.1 k)) ⁻¹' cell l u z t

private theorem cell_iff {l u : ℝ → ℝ} {z : ℤ} {t : ℝ} (ht : 0 ≤ t)
    {ω : Trajectory} (hp : ∀ i, 0 < ω.1 i) (k : ℕ) :
    ω ∈ jumpCell l u z t k ↔ Survives l u z t ω ∧ arrival ω k ≤ t ∧ t < arrival ω (k + 1) := by
  have hm : StrictMono (arrival ω) := strictMono_nat_of_lt_succ fun n => by
    simpa [arrival, Finset.sum_range_succ] using hp n
  have hz : arrival ω 0 = 0 := by simp [arrival]
  have hs : site z ω 0 = z := by simp [site]
  change (partialSums _ ∈ _ ∧ legal _ _ _ _ _ ∧ t - ∑ i : Fin k, ω.1 i < ω.1 k) ↔ _
  rw [ordered_iff ht]
  have hsum : ∑ i, firstCoords k ω.1 i = arrival ω k := Fin.sum_univ_eq_sum_range _ _
  change ((∀ i, 0 < firstCoords k ω.1 i) ∧ ∑ i, firstCoords k ω.1 i ≤ t) ∧
    legal l u z (partialSums (firstCoords k ω.1)) (firstCoords k ω.2) ∧
    t - ∑ i, firstCoords k ω.1 i < ω.1 k ↔ _
  rw [hsum]
  have hn : arrival ω (k + 1) = arrival ω k + ω.1 k := Finset.sum_range_succ _ _
  simp only [legal, arrival_partial, site_word, hn]
  constructor
  · rintro ⟨⟨_, hk⟩, ⟨hz₁, hz₂, hb⟩, hnext⟩
    refine ⟨?_, hk, by linarith⟩
    intro n hnt
    cases n with
    | zero => simpa only [hz, hs] using And.intro hz₁ hz₂
    | succ n =>
      have hnk : n < k := by
        by_contra! h
        have := (hm.monotone (Nat.succ_le_succ h)).trans hnt
        rw [hn] at this
        linarith
      exact hb ⟨n, hnk⟩
  · rintro ⟨hsurv, hk, hnext⟩
    have hzero := hsurv 0 (hz ▸ ht)
    rw [hz, hs] at hzero
    exact ⟨⟨fun i => hp i, hk⟩, ⟨hzero.1, hzero.2, fun i =>
      hsurv _ ((hm.monotone i.isLt).trans hk)⟩, by linarith⟩

-- The density of the first k waits times the tail probability for wait k + 1 is constant.
private theorem cell_mass {l u : ℝ → ℝ} (hl : Antitone l) (hu : Monotone u)
    (z : ℤ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    walkLaw (jumpCell l u z t k) =
      (ENNReal.ofReal (Real.exp (-t)) * ((2 : ℝ≥0∞)⁻¹) ^ k) *
        ∫⁻ a in orderedArrivals k t, (legalCount l u z a : ℝ≥0∞) := by
  classical
  let D := (@partialSums k) ⁻¹' orderedArrivals k t
  let C (x : Fin k → ℝ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ k * legalCount l u z (partialSums x)
  let W (x : Fin k → ℝ) := ENNReal.ofReal (Real.exp (-(t - ∑ i, x i)))
  have hp := partialSums_preserving k
  have hmD := (ordered_meas k t).preimage hp.measurable
  have hmC : Measurable C := measurable_const.mul
    (measurable_from_nat.comp ((legalCount_meas hl hu z).comp hp.measurable))
  have hmW : Measurable W := by dsimp [W]; fun_prop
  have hc := cell_meas (k := k) hl hu z t
  rw [jumpCell, (finiteCoordinates k).measure_preimage hc.nullMeasurableSet,
    Measure.prod_apply hc, lintegral_prod _ (measurable_measure_prodMk_left hc).aemeasurable]
  have hs (x : Fin k → ℝ) :
      ∫⁻ b, expMeasure 1 (Prod.mk (x, b) ⁻¹' cell l u z t) ∂(Measure.pi fun _ => stepLaw) =
        D.indicator (fun y => W y * C y) x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      let B := {b | legal l u z (partialSums x) b}
      have he (b : Fin k → Bool) : expMeasure 1 (Prod.mk (x, b) ⁻¹' cell l u z t) =
          B.indicator (fun _ => W x) b := by
        by_cases hb : b ∈ B
        · rw [indicator_of_mem hb]
          have heq : Prod.mk (x, b) ⁻¹' cell l u z t = Ioi (t - ∑ i, x i) := by
            ext; exact ⟨fun h => h.2.2, fun h => ⟨hx, hb, h⟩⟩
          rw [heq]
          exact waitTail (sub_nonneg.2 ((ordered_iff ht x).1 hx).2)
        · rw [indicator_of_notMem hb]
          have heq : Prod.mk (x, b) ⁻¹' cell l u z t = ∅ := by
            exact eq_empty_iff_forall_notMem.2 fun _ h => hb h.2.1
          simp [heq]
      simp_rw [he]
      rw [lintegral_indicator (Set.toFinite B).measurableSet, setLIntegral_const, legalMass]
    · rw [indicator_of_notMem hx]
      have he (b : Fin k → Bool) : Prod.mk (x, b) ⁻¹' cell l u z t = ∅ :=
        eq_empty_iff_forall_notMem.2 fun _ h => hx h.1
      simp [he]
  simp_rw [hs]
  rw [finiteWaitDensity, lintegral_withDensity_eq_lintegral_mul volume
    (f := fun x : Fin k → ℝ => ∏ i, exponentialPDF 1 (x i)) (by unfold exponentialPDF; fun_prop)
    (g := D.indicator (fun y => W y * C y)) ((hmW.fun_mul hmC).indicator hmD)]
  simp only [Pi.mul_apply]
  have he (x : Fin k → ℝ) : (∏ i, exponentialPDF 1 (x i)) *
      D.indicator (fun y => W y * C y) x = D.indicator
        (fun y => (ENNReal.ofReal (Real.exp (-t)) * ((2 : ℝ≥0∞)⁻¹) ^ k) *
          legalCount l u z (partialSums y)) x := by
    by_cases hx : x ∈ D
    · have hpos := ((ordered_iff ht x).1 hx).1
      simp only [indicator_of_mem hx, exponentialPDF_of_nonneg (hpos _).le, one_mul, C, W]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_neg_distrib]
      ring_nf
    · simp [hx]
  simp_rw [he]
  rw [lintegral_indicator hmD, lintegral_const_mul _
    (f := fun x : Fin k → ℝ => (legalCount l u z (partialSums x) : ℝ≥0∞))
    (measurable_from_nat.comp ((legalCount_meas hl hu z).comp hp.measurable))]
  congr 1
  exact hp.setLIntegral_comp_preimage (ordered_meas k t) (measurable_from_nat.comp
    (legalCount_meas hl hu z))

private theorem sum_cells {l u : ℝ → ℝ} (hl : Antitone l) (hu : Monotone u)
    (z : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    walkLaw {ω | Survives l u z t ω} = ∑' k, walkLaw (jumpCell l u z t k) := by
  have hpos : ∀ᵐ ω ∂walkLaw, ∀ i, 0 < ω.1 i :=
    (Measure.quasiMeasurePreserving_fst (μ := waits) (ν := bits)).ae positiveWaits
  have hav : ∀ᵐ ω ∂walkLaw, Tendsto (fun n : ℕ => arrival ω n / n) atTop (𝓝 1) :=
    (Measure.quasiMeasurePreserving_fst (μ := waits) (ν := bits)).ae averageWaits
  calc
    _ = walkLaw (⋃ k, jumpCell l u z t k) := by
      apply measure_congr
      filter_upwards [hpos, hav] with ω hp hlim
      apply propext
      change Survives l u z t ω ↔ ω ∈ ⋃ k, jumpCell l u z t k
      simp only [mem_iUnion, cell_iff ht hp, exists_and_left]
      have heg := hlim.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)
      obtain ⟨N, hN⟩ := eventually_atTop.1 heg
      obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * t) N)
      have hn' : N ≤ n := by exact_mod_cast ((le_max_right _ _).trans hn.le)
      have hnpos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity : 0 ≤ (N : ℝ)) ((le_max_right _ _).trans_lt hn)
      have hb := (lt_div_iff₀ hnpos).1 (hN n hn')
      have hex : ∃ n, t < arrival ω n := ⟨n, by linarith [(le_max_left _ _).trans_lt hn]⟩
      have hh := Nat.find_spec hex
      cases hidx : Nat.find hex with
      | zero => rw [hidx] at hh; simp [arrival] at hh; linarith
      | succ j =>
        have hj := Nat.find_min hex (show j < Nat.find hex by omega)
        rw [hidx] at hh
        exact ⟨fun h => ⟨h, j, le_of_not_gt hj, hh⟩, And.left⟩
    _ = _ := by
      apply measure_iUnion₀
      · intro i j hij
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hpos] with ω hp
        intro h
        obtain ⟨_, hi, hi'⟩ := (cell_iff ht hp i).1 h.1
        obtain ⟨_, hj, hj'⟩ := (cell_iff ht hp j).1 h.2
        have hm : Monotone (arrival ω) := (strictMono_nat_of_lt_succ fun n => by
          simpa [arrival, Finset.sum_range_succ] using hp n).monotone
        rcases lt_or_gt_of_ne hij with h | h
        · exact hi'.not_ge ((hm h).trans hj)
        · exact hj'.not_ge ((hm h).trans hi)
      · exact fun k => ((cell_meas hl hu z t).preimage (finiteCoordinates k).measurable).nullMeasurableSet

private theorem finiteFormula {l u : ℝ → ℝ} (hl : Antitone l) (hu : Monotone u)
    (z : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    (walkLaw {ω | Survives l u z t ω}).toReal =
      Real.exp (-t) * ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k *
        ∫ a in orderedArrivals k t, (legalCount l u z a : ℝ) := by
  rw [sum_cells hl hu z ht, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ← tsum_mul_left]
  congr 1
  funext k
  rw [cell_mass hl hu z ht, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Real.exp_pos _).le, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, mul_assoc]
  have he := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (orderedArrivals k t))
    (f := fun a => (legalCount l u z a : ℝ)) (ae_of_all _ fun _ => Nat.cast_nonneg _)
    ((measurable_from_nat.comp (legalCount_meas hl hu z)).aestronglyMeasurable)
  simp only [ENNReal.ofReal_natCast] at he
  rw [he]

private def sign (b : Bool) : ℝ := if b then 1 else -1

private def position (b : ℕ → Bool) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, sign (b i)

private theorem position_site (ω : Trajectory) (n : ℕ) : (site 0 ω n : ℝ) = position ω.2 n := by
  simp [site, position, sign, Int.cast_ite]

private theorem meanSign : ∫ b, sign b ∂stepLaw = 0 := by
  rw [stepLaw, integral_add_measure]
  · simp [integral_smul_measure, sign]
  all_goals exact (integrable_dirac (by finiteness)).smul_measure (by simp)

private theorem signCoordMean (i : ℕ) : ∫ b, sign (b i) ∂bits = 0 := by
  have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) i
  rw [← meanSign, ← mp.map_eq]
  exact (integral_map mp.measurable.aemeasurable
    (measurable_of_finite sign).aestronglyMeasurable).symm

private theorem indepSign : iIndepFun (fun (i : ℕ) (b : ℕ → Bool) => sign (b i)) bits :=
  iIndepFun_infinitePi fun _ => measurable_of_finite _

private theorem subgSign (i : ℕ) :
    HasSubgaussianMGF (fun b : ℕ → Bool => sign (b i)) 1 bits := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (((measurable_of_finite sign).comp (measurable_pi_apply i)).aemeasurable)
    (a := -1) (b := 1) (ae_of_all _ fun b => by cases h : b i <;> simp [sign, h])
    (signCoordMean i)
  convert h using 1 <;> first | rfl | norm_num

private theorem eventual_small_oneSide {α d : ℝ} (ha : 1 / 2 < α) (hd : 0 < d)
    (X : ℕ → (ℕ → Bool) → ℝ) (hi : iIndepFun X bits)
    (hg : ∀ i, HasSubgaussianMGF (X i) 1 bits) :
    ∀ᵐ b ∂bits, ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range n, X i b < d * (n : ℝ) ^ α := by
  let β := 2 * α - 1
  have hb : 0 < β := by dsimp [β]; linarith
  let a := d ^ 2 / 2
  have hapos : 0 < a := by dsimp [a]; positivity
  let E (n : ℕ) := {b | d * (n : ℝ) ^ α ≤ ∑ i ∈ Finset.range n, X i b}
  have bound (n : ℕ) (hn : 0 < n) :
      bits.real (E n) ≤ Real.exp (-a * (n : ℝ) ^ β) := by
    have H := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hi (n := n)
      (fun i _ => hg i) (ε := d * (n : ℝ) ^ α) (by positivity)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply H.trans_eq
    congr 1
    rw [show β = α * 2 - 1 by dsimp [β]; ring, Real.rpow_sub hn', Real.rpow_one,
      Real.rpow_mul hn'.le, Real.rpow_two, mul_pow]
    simp [a]
    ring
  have ht := (tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := (isLittleO_exp_neg_mul_rpow_atTop hapos (-2 / β)).isBigO.comp_tendsto ht
  have he (n : ℕ) : ((n : ℝ) ^ β) ^ (-2 / β) = (n : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp
  have hs : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ β)) := by
    apply summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1))
    simpa only [Function.comp_def, he] using ho
  have hs' : Summable (fun n => bits.real (E n)) := by
    apply hs.of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using bound n hn
  have hne : (∑' n, bits (E n)) ≠ ∞ := by
    simpa only [fun n => ofReal_measureReal (measure_ne_top bits (E n))] using hs'.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hne] with b hb'
  exact hb'.mono fun _ h => lt_of_not_ge h

private theorem eventual_small {α d : ℝ} (ha : 1 / 2 < α) (hd : 0 < d) :
    ∀ᵐ b ∂bits, ∀ᶠ n : ℕ in atTop, |position b n| < d * (n : ℝ) ^ α := by
  have hi := indepSign.comp (fun _ (x : ℝ) => -x) (by fun_prop)
  filter_upwards [eventual_small_oneSide ha hd _ indepSign subgSign,
    eventual_small_oneSide ha hd _ hi (fun i => (subgSign i).neg)] with b h h'
  filter_upwards [h, h'] with n hn hn'
  refine abs_lt.2 ⟨?_, hn⟩
  simpa [position, Function.comp_def] using neg_lt_neg hn'

private theorem frequent_coords {A : ℕ → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : (i : ℕ) → Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : (i : ℕ) → Set (A i)) (hm : ∀ i, MeasurableSet (S i))
    {p : ℝ≥0∞} (hp : 0 < p) (hbound : ∀ᶠ i in atTop, p ≤ μ i (S i)) :
    ∀ᵐ x ∂Measure.infinitePi μ, ∃ᶠ i in atTop, x i ∈ S i := by
  let E (i : ℕ) := (Function.eval i) ⁻¹' S i
  have hmE (i : ℕ) : MeasurableSet (E i) := (hm i).preimage (measurable_pi_apply i)
  have hmass (i : ℕ) : Measure.infinitePi μ (E i) = μ i (S i) :=
    (measurePreserving_eval_infinitePi μ i).measure_preimage (hm i).nullMeasurableSet
  have hi : iIndepSet E (Measure.infinitePi μ) := by
    rw [iIndepSet_iff_meas_biInter hmE]
    intro s
    have he : (⋂ i ∈ s, E i) = Set.pi (s : Set ℕ) S := by ext; simp [E, Set.mem_pi]
    simp_rw [he, hmass]
    exact Measure.infinitePi_pi _ fun i _ => hm i
  have hd : (∑' i, Measure.infinitePi μ (E i)) = ∞ := by
    simp_rw [hmass]
    by_contra hn
    have hf := (ENNReal.finite_const_le_of_tsum_ne_top hn hp.ne').bddAbove
    obtain ⟨N, hN⟩ := hf
    obtain ⟨j, hj, hj'⟩ := (hbound.and (eventually_gt_atTop N)).exists
    exact hj'.not_ge (hN hj)
  have H : ∀ᵐ x ∂Measure.infinitePi μ, x ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hmE)).2
      (measure_limsup_eq_one hmE hi hd)
  exact H.mono fun _ h => mem_limsup_iff_frequently_mem.1 h

private theorem largeWaits : ∀ᵐ x ∂waits, ∀ m : ℕ, ∃ᶠ i in atTop, (m : ℝ) < x i := by
  apply ae_all_iff.2
  intro m
  exact frequent_coords _ (fun _ => Ioi (m : ℝ)) (fun _ => measurableSet_Ioi)
    (p := ENNReal.ofReal (Real.exp (-m))) (by positivity)
    (.of_forall fun _ => (waitTail (Nat.cast_nonneg m)).ge)

private def swapWait (j : ℕ) (ω : Trajectory) : Trajectory :=
  (fun i => ω.1 (Equiv.swap 0 j i), ω.2)

private theorem swapLaw (j : ℕ) : MeasurePreserving (swapWait j) walkLaw walkLaw := by
  have h : MeasurePreserving (fun (x : ℕ → ℝ) i => x (Equiv.swap 0 j i)) waits waits :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (Equiv.swap 0 j).injective⟩
  exact h.prod (MeasurePreserving.id bits)

private theorem arrival_swap_ge (ω : Trajectory) {j : ℕ} (hj : ω.1 0 ≤ ω.1 j) (n : ℕ) :
    arrival ω n ≤ arrival (swapWait j ω) n := by
  by_cases hn : j < n
  · have hperm (i : ℕ) : i < n ↔ Equiv.swap 0 j i < n := by
      by_cases hi : i = 0
      · subst i; simp [hn, Nat.zero_lt_of_lt hn]
      by_cases hi' : i = j
      · subst i; simp [hn, Nat.zero_lt_of_lt hn]
      simp [Equiv.swap_apply_of_ne_of_ne hi hi']
    apply le_of_eq
    symm
    apply Finset.sum_equiv (Equiv.swap 0 j) (fun i => by simpa using hperm i)
    intro i _
    rfl
  · apply Finset.sum_le_sum
    intro i hi
    have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
    by_cases h : i = 0
    · simpa [swapWait, h] using hj
    · simp [swapWait, Equiv.swap_apply_of_ne_of_ne h hij]

private def forever (c α : ℝ) : Set Trajectory :=
  {ω | ∀ n, |position ω.2 n| < radius c α (arrival ω n)}

private theorem radius_mono {c α : ℝ} (hc : 0 < c) (ha : 0 < α) : Monotone (radius c α) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (add_le_add_right (max_le_max_right 0 h) 1) ha.le) hc.le

private theorem position_bound (b : ℕ → Bool) (n : ℕ) : |position b n| ≤ n := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, |sign (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [sign, apply_ite abs]

-- Swap a long wait to the front to protect the finitely many early steps.
private theorem positive_survival {c α : ℝ} (hc : 0 < c) (ha : 1 / 2 < α) :
    0 < walkLaw (forever c α) := by
  have ha' : 0 < α := by linarith
  let d := c / (2 : ℝ) ^ α
  have hs : ∀ᵐ ω ∂walkLaw, ∀ᶠ n : ℕ in atTop, |position ω.2 n| < d * (n : ℝ) ^ α :=
    (Measure.quasiMeasurePreserving_snd (μ := waits) (ν := bits)).ae
      (eventual_small ha (show 0 < d by dsimp [d]; positivity))
  have hav : ∀ᵐ ω ∂walkLaw, Tendsto (fun n : ℕ => arrival ω n / n) atTop (𝓝 1) :=
    (Measure.quasiMeasurePreserving_fst (μ := waits) (ν := bits)).ae averageWaits
  have hp := (Measure.quasiMeasurePreserving_fst (μ := waits) (ν := bits)).ae positiveWaits
  have hlarge := (Measure.quasiMeasurePreserving_fst (μ := waits) (ν := bits)).ae largeWaits
  by_contra! h
  have hnot := measure_eq_zero_iff_ae_notMem.1 (le_antisymm h bot_le)
  have hall := ae_all_iff.2 fun j => (swapLaw j).quasiMeasurePreserving.ae hnot
  obtain ⟨ω, hsmall, havg, hpos, hlong, hnever⟩ := (hs.and (hav.and (hp.and (hlarge.and hall)))).exists
  have hlate : ∀ᶠ n : ℕ in atTop, |position ω.2 n| < radius c α (arrival ω n) := by
    filter_upwards [hsmall, havg.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
      eventually_gt_atTop 0] with n hn hmean hnp
    have hb := (lt_div_iff₀ (Nat.cast_pos.2 hnp)).1 hmean
    apply hn.trans_le
    unfold radius
    rw [show d * (n : ℝ) ^ α = c * ((n : ℝ) / 2) ^ α by
      rw [Real.div_rpow (by positivity) (by positivity)]; dsimp [d]; ring]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow (by positivity) _ ha'.le
    linarith [le_max_left (arrival ω n) 0]
  obtain ⟨K, hK⟩ := eventually_atTop.1 hlate
  have hdiv := ((tendsto_rpow_atTop ha').comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  obtain ⟨m, hm, hm'⟩ := ((hdiv.eventually_gt_atTop K).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (ω.1 0))).exists
  obtain ⟨j, hj⟩ := (hlong m).exists
  apply hnever j
  intro n
  by_cases hnk : K ≤ n
  · exact (hK n hnk).trans_le (radius_mono hc ha' (arrival_swap_ge ω (hm'.trans hj).le n))
  cases n with
  | zero => simpa [position, radius, arrival] using hc
  | succ n =>
    have hfirst : ω.1 j ≤ arrival (swapWait j ω) (n + 1) := by
      simpa only [arrival, swapWait, Equiv.swap_apply_left] using
        (Finset.single_le_sum (s := Finset.range (n + 1))
          (f := fun i => ω.1 (Equiv.swap 0 j i)) (fun i _ => (hpos _).le)
          (Finset.mem_range.2 (Nat.zero_lt_succ n)))
    apply (position_bound _ _).trans_lt
    apply (show ((n + 1 : ℕ) : ℝ) ≤ K by exact_mod_cast (by omega : n + 1 ≤ K)).trans_lt
    apply hm.trans_le
    unfold radius
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ ha'.le
    linarith [le_max_left (arrival (swapWait j ω) (n + 1)) 0]

private def normalized (n : ℕ) (b : ℕ → Bool) := (Real.sqrt n)⁻¹ * position b n

private theorem normal_tail (M : ℝ) : ∃ p : ℝ≥0∞, 0 < p ∧
    ∀ᶠ n in atTop, p ≤ bits {b | M < normalized n b} := by
  let G := gaussianReal 0 1
  let X (i : ℕ) (b : ℕ → Bool) := sign (b i)
  have iid (i : ℕ) : IdentDistrib (X i) (X 0) bits bits := by
    have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw)
    exact ((mp i).hasLaw.identDistrib (mp 0).hasLaw).comp (measurable_of_finite sign)
  have h2 : (X 0) ^ 2 = (1 : (ℕ → Bool) → ℝ) := by
    funext b
    cases h : b 0 <;> simp [X, sign, h]
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (P := bits) (X := X)
    (HasLaw.id : HasLaw id (gaussianReal 0 1) G) (signCoordMean 0)
    (by change (∫ b, ((X 0) ^ 2) b ∂bits) = 1; rw [h2]; simp) indepSign iid
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Ioi M) hclt.tendsto (by
      change G.map id (frontier (Ioi M)) = 0
      rw [Measure.map_id, frontier_Ioi]
      exact gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _))
  have hm (n : ℕ) : Measurable (normalized n) := by
    have hsign := measurable_of_finite sign
    unfold normalized position
    fun_prop
  change Tendsto (fun n => bits.map (normalized n) (Ioi M)) atTop (𝓝 (G.map id (Ioi M))) at ht
  simp only [Measure.map_id, Measure.map_apply (hm _) measurableSet_Ioi] at ht
  have hpos : 0 < G (Ioi M) := by
    apply pos_iff_ne_zero.mpr
    intro h
    have hh := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    simp [Real.volume_Ioi] at hh
  obtain ⟨p, hp, hp'⟩ := exists_between hpos
  exact ⟨p, hp, (ht.eventually_const_lt hp').mono fun _ h => h.le⟩

private abbrev lengthAt (r : ℕ) : ℕ := 2 ^ r

private def blockIndex (p : (r : ℕ) × Fin (lengthAt r)) := lengthAt p.1 + p.2.val

private theorem block_injective : Function.Injective blockIndex := by
  have hlt {r s : ℕ} (hrs : r < s) (i : Fin (lengthAt r)) :
      lengthAt r + i.val < lengthAt s := by
    calc
      _ < lengthAt r + lengthAt r := Nat.add_lt_add_left i.isLt _
      _ = lengthAt (r + 1) := by simp [lengthAt, pow_succ, Nat.mul_two]
      _ ≤ lengthAt s := Nat.pow_le_pow_right (by decide) hrs
  rintro ⟨r, i⟩ ⟨s, j⟩ h
  change lengthAt r + i.val = lengthAt s + j.val at h
  obtain hs | rfl | hs := lt_trichotomy r s
  · have := hlt hs i
    omega
  · congr 1
    exact Fin.ext (Nat.add_left_cancel h)
  · have := hlt hs j
    omega

-- The disjoint blocks [2 ^ r, 2 ^ (r + 1)) give independent trials for the normal tail.
private theorem block_excursions (M : ℝ) :
    ∀ᵐ b ∂bits, ∃ᶠ r in atTop, M * Real.sqrt (lengthAt r) <
      position b (lengthAt r + lengthAt r) - position b (lengthAt r) := by
  let μ (r : ℕ) := Measure.infinitePi fun _ : Fin (lengthAt r) => stepLaw
  let rows (b : ℕ → Bool) (r : ℕ) (i : Fin (lengthAt r)) := b (lengthAt r + i.val)
  have hflat : MeasurePreserving (fun (b : ℕ → Bool) p => b (blockIndex p)) bits
      (Measure.infinitePi fun _ : (r : ℕ) × Fin (lengthAt r) => stepLaw) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj block_injective⟩
  have hrow : MeasurePreserving rows bits (Measure.infinitePi μ) :=
    (show MeasurePreserving (MeasurableEquiv.piCurry (fun r (_ : Fin (lengthAt r)) => Bool)) _ _
      from ⟨(MeasurableEquiv.piCurry _).measurable,
        Measure.infinitePi_map_piCurry (fun r (_ : Fin (lengthAt r)) => stepLaw)⟩).comp hflat
  let S (r : ℕ) := {w : Fin (lengthAt r) → Bool |
    M < (Real.sqrt (lengthAt r))⁻¹ * ∑ i, sign (w i)}
  have hm (r : ℕ) : MeasurableSet (S r) := (Set.toFinite _).measurableSet
  have he (r : ℕ) : μ r (S r) = bits {b | M < normalized (lengthAt r) b} := by
    dsimp only [μ]
    rw [Measure.infinitePi_eq_pi,
      ← (prefixLaw stepLaw _).measure_preimage (hm r).nullMeasurableSet]
    congr 1
    ext b
    change (M < _ * ∑ i : Fin (lengthAt r), sign (b i)) ↔ _
    rw [Fin.sum_univ_eq_sum_range (fun j => sign (b j))]
    rfl
  obtain ⟨p, hp, hprob⟩ := normal_tail M
  have hfreq := frequent_coords μ S hm hp (by
    simp_rw [he]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually hprob)
  filter_upwards [hrow.quasiMeasurePreserving.ae hfreq] with b hb
  apply hb.mono
  intro r hr
  change M < (Real.sqrt (lengthAt r))⁻¹ * ∑ i : Fin (lengthAt r), sign (b (lengthAt r + i.val)) at hr
  rw [Fin.sum_univ_eq_sum_range (fun i => sign (b (lengthAt r + i))), ← div_eq_inv_mul] at hr
  simpa only [position, Finset.sum_range_add, add_sub_cancel_left] using
    (lt_div_iff₀ (by dsimp [lengthAt]; positivity : 0 < Real.sqrt (lengthAt r))).1 hr

private theorem zero_survival {c α : ℝ} (hc : 0 < c) (ha : α ≤ 1 / 2) :
    walkLaw (forever c α) = 0 := by
  have hav : ∀ᵐ ω ∂walkLaw, Tendsto (fun n : ℕ => arrival ω n / n) atTop (𝓝 1) :=
    (Measure.quasiMeasurePreserving_fst (μ := waits) (ν := bits)).ae averageWaits
  have hex := (Measure.quasiMeasurePreserving_snd (μ := waits) (ν := bits)).ae
    (block_excursions (6 * c))
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hav, hex] with ω hmean hlarge
  intro hsurv
  have hbound : ∀ᶠ n : ℕ in atTop, |position ω.2 n| ≤ 2 * c * Real.sqrt n := by
    filter_upwards [hmean.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
      eventually_ge_atTop 1] with n hn hn1
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hat := (div_lt_iff₀ (by linarith : 0 < (n : ℝ))).1 hn
    have hrad : 1 + max (arrival ω n) 0 ≤ 4 * (n : ℝ) := by
      have hmax : max (arrival ω n) 0 ≤ 2 * n := max_le hat.le (by positivity)
      linarith
    calc
      _ ≤ radius c α (arrival ω n) := (hsurv n).le
      _ ≤ c * (1 + max (arrival ω n) 0) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_right (arrival ω n) 0]) ha) hc.le
      _ ≤ c * Real.sqrt (4 * n) := by
        rw [← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) hc.le
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num; ring
  have ht : Tendsto lengthAt atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ht' : Tendsto (fun r => lengthAt r + lengthAt r) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) ht
  obtain ⟨r, hr, h₁, h₂⟩ := (hlarge.and_eventually ((ht.eventually hbound).and (ht'.eventually hbound))).exists
  have hsqrt : Real.sqrt ((lengthAt r + lengthAt r : ℕ) : ℝ) ≤ 2 * Real.sqrt (lengthAt r) := by
    rw [Nat.cast_add]
    calc
      _ ≤ Real.sqrt (4 * lengthAt r) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) (lengthAt r)])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2 * c)
  linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]

end

end OMA.P_mo_479412

open OMA.P_mo_479412

theorem OMA.solution : type_of% @OMA.S_mo_479412.main := by
  refine ⟨fun _ _ z _ hl hu ht => finiteFormula hl hu z ht, ?_⟩
  intro c α hc _
  simp_rw [position_site]
  change 0 < walkLaw (forever c α) ↔ _
  exact ⟨fun h => lt_of_not_ge (fun ha => (zero_survival hc ha).not_gt h),
    positive_survival hc⟩

