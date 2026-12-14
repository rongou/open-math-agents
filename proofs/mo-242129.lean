import OMAStatements.S_mo_242129

/-!
The complete bipartite and clique limits use different extremal arguments.
The rank-one density identity also gives the monomial example by a single
one-dimensional integral at each vertex.
-/

namespace OMA.R_mo_242129_R1

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

def H1 : Prop := ∀ W : Kernel, IsGraphon W → ∀ omitMatching : Bool,
  Tendsto (fun n : ℕ => (bipartiteDensity omitMatching W n) ^
    (1 / (n : ℝ) ^ 2)) atTop (𝓝 (essSup W (unitLaw.prod unitLaw)))

def H2 : Prop := ∀ W : Kernel, IsGraphon W →
  (∃ δ : ℝ, 0 < δ ∧ ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) →
  Tendsto (fun n : ℕ => Real.log (density (⊤ : SimpleGraph (Fin n)) W) /
    (n.choose 2 : ℝ)) atTop (𝓝 (cliqueEnergy W))

def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (f : ℝ → ℝ),
  Measurable f → (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc 0 1) →
  density G (fun z => f z.1 * f z.2) =
    ∏ v : Fin n, ∫ x, (f x) ^ Nat.card (G.neighborSet v) ∂unitLaw

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_242129.main := by
  intro bipartite clique rankOne
  refine ⟨fun W hW => ⟨bipartite W hW, clique W hW⟩, rankOne, ?_⟩
  intro n G
  have monomial := rankOne n G id measurable_id (fun _ hx => hx)
  change density G (fun z => z.1 * z.2) =
    ∏ v : Fin n, ∫ x, x ^ Nat.card (G.neighborSet v) ∂unitLaw at monomial
  rw [monomial]
  apply Finset.prod_congr rfl
  intro v _
  dsimp [unitLaw, id]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp [zero_pow (Nat.succ_ne_zero _), Nat.cast_succ]

end OMA.R_mo_242129_R1

/-!
The two applications of Jensen follow the complete-bipartite Sidorenko proof
by @mariabitsch in Left to Solve. The two probability laws below can differ,
allowing restriction and renormalization on the two sides of a rectangle.
-/

namespace GraphonBipartiteBounds

open MeasureTheory Finset
open scoped BigOperators

theorem pow_integral_le_integral_pow {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (measurable : Measurable f)
    (lower : ∀ x, 0 ≤ f x) (upper : ∀ x, f x ≤ 1) (k : ℕ) :
    (∫ x, f x ∂μ) ^ k ≤ ∫ x, f x ^ k ∂μ := by
  have functionIntegrable : Integrable f μ :=
    Integrable.of_mem_Icc 0 1 measurable.aemeasurable
      (Filter.Eventually.of_forall fun x => ⟨lower x, upper x⟩)
  have powerIntegrable : Integrable (fun x => f x ^ k) μ :=
    Integrable.of_mem_Icc 0 1 (measurable.pow_const k).aemeasurable
      (Filter.Eventually.of_forall fun x =>
        ⟨pow_nonneg (lower x) k, pow_le_one₀ (lower x) (upper x)⟩)
  exact (convexOn_pow k).map_integral_le (continuous_pow k).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall lower) functionIntegrable powerIntegrable

theorem complete_bipartite_lower {A B X Y : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : X × Y → ℝ}
    (wm : Measurable W) (w0 : ∀ z, 0 ≤ W z) (w1 : ∀ z, W z ≤ 1) :
    (∫ y, ∫ x, W (x,y) ∂μ ∂ν) ^ (Fintype.card A * Fintype.card B) ≤
      ∫ x : A → X, ∫ y : B → Y, ∏ b, ∏ a, W (x a, y b)
        ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => μ) := by
  classical
  let columns (x : A → X) (y : Y) := ∏ a, W (x a, y)
  let columnMean (x : A → X) := ∫ y, columns x y ∂ν
  let rowMean (y : Y) := ∫ x, W (x,y) ∂μ
  have colMeas : Measurable (fun z : (A → X) × Y => columns z.1 z.2) := by
    unfold columns
    fun_prop
  have rowMeas : Measurable rowMean :=
    (wm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have colPos (x : A → X) (y : Y) : 0 ≤ columns x y :=
    prod_nonneg fun _ _ => w0 _
  have colLe (x : A → X) (y : Y) : columns x y ≤ 1 :=
    prod_le_one (fun _ _ => w0 _) fun _ _ => w1 _
  have meanPos (x : A → X) : 0 ≤ columnMean x :=
    integral_nonneg (colPos x)
  have meanLe (x : A → X) : columnMean x ≤ 1 := by
    have integrable : Integrable (columns x) ν :=
      Integrable.of_mem_Icc 0 1 (colMeas.comp measurable_prodMk_left).aemeasurable
        (Filter.Eventually.of_forall fun y => ⟨colPos x y, colLe x y⟩)
    simpa [columnMean] using integral_mono integrable (integrable_const (1 : ℝ)) (colLe x)
  have rowPos (y : Y) : 0 ≤ rowMean y :=
    integral_nonneg fun x => w0 (x,y)
  have rowLe (y : Y) : rowMean y ≤ 1 := by
    have integrable : Integrable (fun x => W (x,y)) μ :=
      Integrable.of_mem_Icc 0 1 (wm.comp measurable_prodMk_right).aemeasurable
        (Filter.Eventually.of_forall fun x => ⟨w0 (x,y), w1 (x,y)⟩)
    simpa [rowMean] using integral_mono integrable (integrable_const (1 : ℝ))
      (fun x => w1 (x,y))
  have swap :
      (∫ x : A → X, columnMean x ∂(Measure.pi fun _ => μ)) =
        ∫ y, rowMean y ^ Fintype.card A ∂ν := by
    change (∫ x : A → X, ∫ y, columns x y ∂ν ∂(Measure.pi fun _ => μ)) = _
    rw [integral_integral_swap (f := fun (x : A → X) y => columns x y)]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
        integral_fintype_prod_eq_pow (ι := A) (μ := μ) (fun x => W (x,y)))
    · exact Integrable.of_mem_Icc 0 1 colMeas.aemeasurable
        (Filter.Eventually.of_forall fun z => ⟨colPos z.1 z.2, colLe z.1 z.2⟩)
  rw [pow_mul]
  calc
    _ ≤ (∫ x : A → X, columnMean x ∂(Measure.pi fun _ => μ)) ^ Fintype.card B := by
      rw [swap]
      exact pow_le_pow_left₀ (pow_nonneg (integral_nonneg rowPos) _)
        (pow_integral_le_integral_pow ν rowMeas rowPos rowLe _) _
    _ ≤ ∫ x : A → X, columnMean x ^ Fintype.card B ∂(Measure.pi fun _ => μ) :=
      pow_integral_le_integral_pow _ colMeas.stronglyMeasurable.integral_prod_right'.measurable
        meanPos meanLe _
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (integral_fintype_prod_eq_pow (ι := B) (μ := ν) (columns x)).symm)

end GraphonBipartiteBounds

namespace GraphonBipartiteUpper

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal

noncomputable instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw, Real.volume_Icc]

noncomputable instance (n : ℕ) : IsProbabilityMeasure (sampleLaw n) := by
  unfold sampleLaw
  infer_instance

theorem pair_mem_unit_ae :
    ∀ᵐ z ∂(unitLaw.prod unitLaw), z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have onInterval : ∀ᵐ z ∂unitLaw, z ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  exact (Measure.quasiMeasurePreserving_fst.ae onInterval).and (Measure.quasiMeasurePreserving_snd.ae onInterval)

theorem graphon_unit_ae {W : Kernel} (hW : IsGraphon W) :
    ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ∈ Set.Icc (0 : ℝ) 1 :=
  pair_mem_unit_ae.mono fun z hz => (hW.2 z.1 z.2 hz.1 hz.2).2

theorem eval_pair_preserving {n : ℕ} (i j : Fin n) :
    MeasurePreserving (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (xy.1 i, xy.2 j))
      ((sampleLaw n).prod (sampleLaw n)) (unitLaw.prod unitLaw) :=
  (measurePreserving_eval (fun _ : Fin n => unitLaw) i).prod
    (measurePreserving_eval (fun _ : Fin n => unitLaw) j)

theorem simultaneous_entries {P : ℝ × ℝ → Prop} (hP : ∀ᵐ z ∂(unitLaw.prod unitLaw), P z)
    (n : ℕ) :
    ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)), ∀ i j : Fin n, P (xy.1 i, xy.2 j) :=
  ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    (eval_pair_preserving i j).quasiMeasurePreserving.ae hP

def factor {n : ℕ} (omitMatching : Bool) (W : Kernel) (xy : (Fin n → ℝ) × (Fin n → ℝ)) (i j : Fin n) : ℝ :=
  if omitMatching && decide (i = j) then 1 else W (xy.1 i, xy.2 j)

theorem integrable_densityFactors {W : Kernel} (hW : IsGraphon W) (omitMatching : Bool) (n : ℕ) :
    Integrable (fun xy => ∏ i : Fin n, ∏ j : Fin n, factor omitMatching W xy i j)
      ((sampleLaw n).prod (sampleLaw n)) := by
  classical
  have h : Measurable (fun xy => ∏ i : Fin n, ∏ j : Fin n, factor omitMatching W xy i j) := by
    apply Finset.measurable_prod
    intro i _
    apply Finset.measurable_prod
    intro j _
    unfold factor
    split
    · exact measurable_const
    · exact hW.1.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  refine Integrable.of_mem_Icc 0 1 h.aemeasurable ?_
  filter_upwards [simultaneous_entries (graphon_unit_ae hW) n] with xy hxy
  have entry (i j : Fin n) : factor omitMatching W xy i j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold factor
    split
    · simp
    · exact hxy i j
  exact ⟨Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (entry i j).1,
    Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (entry i j).1)
      (fun i _ => Finset.prod_le_one (fun j _ => (entry i j).1) fun j _ => (entry i j).2)⟩

theorem const_factors {n : ℕ} (omitMatching : Bool) (m : ℝ) :
    (∏ i : Fin n, ∏ j : Fin n, if omitMatching && decide (i = j) then (1 : ℝ) else m) =
      m ^ (n * (if omitMatching then n - 1 else n)) := by
  classical
  have crown (i : Fin n) :
      (∏ j : Fin n, if i = j then (1 : ℝ) else m) = m ^ (n - 1) := by
    have mask : (Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    have product :
        (∏ j : Fin n, if i = j then (1 : ℝ) else m) =
          ∏ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i ≠ j), m := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      by_cases e : i = j <;> simp [e]
    rw [product, mask, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  cases omitMatching
  · simp [pow_mul]
  · simp only [Bool.true_and, decide_eq_true_eq, if_true, crown, Finset.prod_const]
    rw [← pow_mul, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

theorem density_le_essSup_pow {W : Kernel} (hW : IsGraphon W) (omitMatching : Bool) (n : ℕ) :
    bipartiteDensity omitMatching W n ≤
      (essSup W (unitLaw.prod unitLaw)) ^ (n * (if omitMatching then n - 1 else n)) := by
  classical
  let m := essSup W (unitLaw.prod unitLaw)
  have aeUpper : ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ≤ m :=
    ae_le_essSup ⟨1, (graphon_unit_ae hW).mono fun _ hz => hz.2⟩
  change (∫ xy, ∏ i : Fin n, ∏ j : Fin n, factor omitMatching W xy i j
    ∂((sampleLaw n).prod (sampleLaw n))) ≤ _
  rw [← const_factors]
  let M := ∏ i : Fin n, ∏ j : Fin n, if omitMatching && decide (i = j) then (1 : ℝ) else m
  have compare :
      ∀ᵐ xy ∂((sampleLaw n).prod (sampleLaw n)), (∏ i : Fin n, ∏ j : Fin n, factor omitMatching W xy i j) ≤ M := by
    filter_upwards [simultaneous_entries (graphon_unit_ae hW) n, simultaneous_entries aeUpper n]
      with xy hpos hbound
    have entry (i j : Fin n) : 0 ≤ factor omitMatching W xy i j := by
      unfold factor
      split
      · norm_num
      · exact (hpos i j).1
    refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => entry i j) ?_
    intro i _
    refine Finset.prod_le_prod (fun j _ => entry i j) ?_
    intro j _
    unfold factor
    split
    · exact le_rfl
    · exact hbound i j
  simpa [M] using integral_mono_ae (integrable_densityFactors hW omitMatching n) (integrable_const M) compare

end GraphonBipartiteUpper

namespace GraphonRectangles

open Filter MeasureTheory Metric OMA.S_mo_242129
open scoped Topology ENNReal

def clipped (W : Kernel) (z : ℝ × ℝ) : ℝ := max 0 (min 1 (W z))

theorem clipped_eq {W : Kernel} (hW : IsGraphon W) {z : ℝ × ℝ}
    (hz₁ : z.1 ∈ Set.Icc (0 : ℝ) 1) (hz₂ : z.2 ∈ Set.Icc (0 : ℝ) 1) :
    clipped W z = W z := by
  have bound := (hW.2 z.1 z.2 hz₁ hz₂).2
  unfold clipped
  rw [min_eq_right bound.2, max_eq_right bound.1]

theorem high_average_rectangle {W : Kernel} (hW : IsGraphon W) {a : ℝ}
    (ha : a < essSup W (unitLaw.prod unitLaw)) :
    ∃ x y r : ℝ, 0 < r ∧
      closedBall x r ⊆ Set.Icc (0 : ℝ) 1 ∧ closedBall y r ⊆ Set.Icc (0 : ℝ) 1 ∧
      a < ⨍ z in (closedBall x r) ×ˢ (closedBall y r), W z ∂(volume : Measure (ℝ × ℝ)) := by
  let ν := unitLaw.prod unitLaw
  let μ : Measure (ℝ × ℝ) := volume
  let C := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have νeq : ν = μ.restrict C := by
    change ((volume : Measure ℝ).restrict (Set.Icc 0 1)).prod
      ((volume : Measure ℝ).restrict (Set.Icc 0 1)) = _
    rw [Measure.prod_restrict]
    rfl
  let : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩
  let : IsProbabilityMeasure ν := Measure.prod.instIsProbabilityMeasure unitLaw unitLaw
  have interior : ∀ᵐ z ∂ν, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    have each : ∀ᵐ z ∂unitLaw, z ∈ Set.Ioo (0 : ℝ) 1 := by
      unfold unitLaw
      rw [← restrict_Ioo_eq_restrict_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    exact (Measure.quasiMeasurePreserving_fst.ae each).and (Measure.quasiMeasurePreserving_snd.ae each)
  have integrable : LocallyIntegrable (clipped W) μ := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    let : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    have measurable : Measurable (clipped W) := measurable_const.max (measurable_const.min hW.1)
    exact Integrable.of_mem_Icc 0 1 measurable.aemeasurable
      (Eventually.of_forall fun z => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have averages :
      ∀ᵐ z ∂ν, Tendsto (fun r : ℝ => ⨍ w in closedBall z r, clipped W w ∂μ)
        (𝓝[>] 0) (𝓝 (clipped W z)) := by
    rw [νeq]
    filter_upwards [ae_mono Measure.restrict_le_self
      (IsUnifLocDoublingMeasure.ae_tendsto_average μ integrable 1)] with z hz
    refine hz (fun _ => z) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Metric.mem_closedBall_self (by simpa using (le_of_lt hr))
  have high : ∃ z : ℝ × ℝ, z.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ z.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
      a < W z ∧ Tendsto (fun r : ℝ => ⨍ w in closedBall z r, clipped W w ∂μ)
        (𝓝[>] 0) (𝓝 (clipped W z)) := by
    by_contra! noHigh
    have nonnegative : ∀ᵐ z ∂ν, 0 ≤ W z := interior.mono fun z hz =>
      (hW.2 z.1 z.2 ⟨hz.1.1.le, hz.1.2.le⟩ ⟨hz.2.1.le, hz.2.2.le⟩).2.1
    have bound : ∀ᵐ z ∂ν, W z ≤ a := by
      filter_upwards [interior, averages] with z hz avg
      exact le_of_not_gt (fun gt => noHigh z hz.1 hz.2 gt avg)
    exact (not_le_of_gt ha)
      (essSup_le_of_ae_le a bound (isCoboundedUnder_le_of_eventually_le _ nonnegative))
  obtain ⟨⟨x, y⟩, hx, hy, hrank, hlimit⟩ := high
  rw [clipped_eq hW ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩] at hlimit
  let δ := min (min x (1 - x)) (min y (1 - y))
  have δPositive : 0 < δ := lt_min (lt_min hx.1 (sub_pos.mpr hx.2))
    (lt_min hy.1 (sub_pos.mpr hy.2))
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r < δ :=
    (eventually_lt_nhds δPositive).filter_mono nhdsWithin_le_nhds
  have improved := (tendsto_order.mp hlimit).1 a hrank
  have event : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ ∧
      a < ⨍ w in closedBall (x, y) r, clipped W w ∂μ := by
    filter_upwards [self_mem_nhdsWithin, small, improved] with r positive rs hi
    exact ⟨positive, rs, hi⟩
  obtain ⟨r, hr, rs, hi⟩ := event.exists
  have rx : r < x := rs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have rX : r < 1 - x := rs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ry : r < y := rs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rY : r < 1 - y := rs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have left : closedBall x r ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Real.closedBall_eq_Icc]
    intro z hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have right : closedBall y r ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Real.closedBall_eq_Icc]
    intro z hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨x, y, r, hr, left, right, ?_⟩
  rw [← closedBall_prod_same] at hi
  have same : (⨍ z in (closedBall x r) ×ˢ (closedBall y r), clipped W z ∂μ) =
      ⨍ z in (closedBall x r) ×ˢ (closedBall y r), W z ∂μ := by
    apply setAverage_congr_fun (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)
    exact Eventually.of_forall fun z hz => clipped_eq hW (left hz.1) (right hz.2)
  simpa [μ, ← same] using hi

end GraphonRectangles

namespace GraphonRectangles

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal

variable {A B : Set ℝ}

noncomputable def rectangleSideLaw (A : Set ℝ) : Measure ℝ :=
  (volume A)⁻¹ • ((volume : Measure ℝ).restrict A)

theorem rectangleSideLaw_probability (nonzero : volume A ≠ 0) (finite : volume A ≠ ∞) :
    IsProbabilityMeasure (rectangleSideLaw A) where
  measure_univ := by
    rw [rectangleSideLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel nonzero finite]

theorem scale_rectangleSideLaw (nonzero : volume A ≠ 0) (finite : volume A ≠ ∞) :
    (volume : Measure ℝ).restrict A = volume A • rectangleSideLaw A := by
  rw [rectangleSideLaw, smul_smul, ENNReal.mul_inv_cancel nonzero finite, one_smul]

theorem pi_rescale {X : Type*} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m]
    {c : ℝ≥0∞} (hc : c < ∞) (n : ℕ) :
    (Measure.pi fun _ : Fin n => c • m) = c ^ n • (Measure.pi fun _ : Fin n => m) := by
  let : IsFiniteMeasure (c • m) :=
    ⟨by simpa [Measure.smul_apply, smul_eq_mul] using ENNReal.mul_lt_top hc (measure_lt_top m Set.univ)⟩
  apply Measure.pi_eq
  intro p hp
  simp [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

theorem prod_rectangleSideLaw {W : Kernel} (hW : IsGraphon W)
    (sA : A ⊆ Set.Icc (0 : ℝ) 1) (sB : B ⊆ Set.Icc (0 : ℝ) 1)
    (mA : MeasurableSet A) (mB : MeasurableSet B)
    (pA : volume A ≠ 0) (pB : volume B ≠ 0)
    (fA : volume A ≠ ∞) (fB : volume B ≠ ∞) :
    (∫ y, ∫ x, clipped W (x,y) ∂(rectangleSideLaw A) ∂(rectangleSideLaw B)) =
      ⨍ z in A ×ˢ B, W z ∂(volume : Measure (ℝ × ℝ)) := by
  let μ := rectangleSideLaw A
  let ν := rectangleSideLaw B
  let : IsProbabilityMeasure μ := rectangleSideLaw_probability pA fA
  let : IsProbabilityMeasure ν := rectangleSideLaw_probability pB fB
  have measurable : Measurable (clipped W) := measurable_const.max (measurable_const.min hW.1)
  have bounded (z : ℝ × ℝ) : clipped W z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have int : Integrable (clipped W) (μ.prod ν) :=
    Integrable.of_mem_Icc 0 1 measurable.aemeasurable (Eventually.of_forall bounded)
  have scale : (volume : Measure (ℝ × ℝ)).restrict (A ×ˢ B) =
      (volume A * volume B) • (μ.prod ν) := by
    change (((volume : Measure ℝ).prod volume).restrict (A ×ˢ B)) = _
    rw [← Measure.prod_restrict, scale_rectangleSideLaw pA fA, scale_rectangleSideLaw pB fB,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have mass : (volume : Measure (ℝ × ℝ)) (A ×ˢ B) = (volume : Measure ℝ) A * volume B :=
    Measure.prod_prod _ _
  have normalize : ((volume : Measure (ℝ × ℝ)) (A ×ˢ B))⁻¹ •
      (volume : Measure (ℝ × ℝ)).restrict (A ×ˢ B) = μ.prod ν := by
    rw [mass, scale, smul_smul, ENNReal.inv_mul_cancel (mul_ne_zero pA pB)
      (ENNReal.mul_ne_top fA fB), one_smul]
  have equalAverage : (⨍ z in A ×ˢ B, clipped W z ∂(volume : Measure (ℝ × ℝ))) =
      ⨍ z in A ×ˢ B, W z ∂(volume : Measure (ℝ × ℝ)) := by
    apply setAverage_congr_fun (mA.prod mB)
    exact Eventually.of_forall fun z hz => clipped_eq hW (sA hz.1) (sB hz.2)
  rw [← equalAverage, setAverage_eq', normalize, integral_prod_symm _ int]

theorem bipartiteDensity_lower_rectangle {W : Kernel} (hW : IsGraphon W)
    (sA : A ⊆ Set.Icc (0 : ℝ) 1) (sB : B ⊆ Set.Icc (0 : ℝ) 1)
    (mA : MeasurableSet A) (mB : MeasurableSet B)
    (pA : volume A ≠ 0) (pB : volume B ≠ 0)
    (fA : volume A ≠ ∞) (fB : volume B ≠ ∞) (n : ℕ) :
    ((volume A * volume B).toReal) ^ n *
        (⨍ z in A ×ˢ B, W z ∂(volume : Measure (ℝ × ℝ))) ^ (n * n) ≤
      bipartiteDensity false W n := by
  let μ := rectangleSideLaw A
  let ν := rectangleSideLaw B
  let : IsProbabilityMeasure μ := rectangleSideLaw_probability pA fA
  let : IsProbabilityMeasure ν := rectangleSideLaw_probability pB fB
  let integrand (xy : (Fin n → ℝ) × (Fin n → ℝ)) :=
    ∏ i : Fin n, ∏ j : Fin n, clipped W (xy.1 i, xy.2 j)
  have measurable : Measurable (clipped W) := measurable_const.max (measurable_const.min hW.1)
  have bounded (z : ℝ × ℝ) : clipped W z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have int_measurable : Measurable integrand := by
    dsimp [integrand]
    fun_prop
  have int_nonneg (z) : 0 ≤ integrand z :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => (bounded (z.1 i,z.2 j)).1
  have int_le (z) : integrand z ≤ 1 :=
    Finset.prod_le_one (fun i _ => Finset.prod_nonneg fun j _ => (bounded (z.1 i,z.2 j)).1)
      fun i _ => Finset.prod_le_one (fun j _ => (bounded (z.1 i,z.2 j)).1)
        fun j _ => (bounded (z.1 i,z.2 j)).2
  have fullInt : Integrable integrand ((sampleLaw n).prod (sampleLaw n)) :=
    Integrable.of_mem_Icc 0 1 int_measurable.aemeasurable
      (Eventually.of_forall fun z => ⟨int_nonneg z, int_le z⟩)
  have rectInt : Integrable integrand
      ((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν)) :=
    Integrable.of_mem_Icc 0 1 int_measurable.aemeasurable
      (Eventually.of_forall fun z => ⟨int_nonneg z, int_le z⟩)
  have jensen := GraphonBipartiteBounds.complete_bipartite_lower (A := Fin n) (B := Fin n)
    μ ν measurable (fun z => (bounded z).1) (fun z => (bounded z).2)
  simp only [Fintype.card_fin] at jensen
  rw [prod_rectangleSideLaw hW sA sB mA mB pA pB fA fB] at jensen
  have afterRotate :
      (∫ x : Fin n → ℝ, ∫ y : Fin n → ℝ, ∏ j : Fin n, ∏ i : Fin n, clipped W (x i, y j)
        ∂(Measure.pi fun _ : Fin n => ν) ∂(Measure.pi fun _ : Fin n => μ)) =
      ∫ z, integrand z ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν)) := by
    rw [integral_prod _ rectInt]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    exact Finset.prod_comm
  rw [afterRotate] at jensen
  have sideScale {S : Set ℝ} (inside : S ⊆ Set.Icc (0 : ℝ) 1)
      (nonzero : volume S ≠ 0) (finite : volume S ≠ ∞) :
      (sampleLaw n).restrict (Set.univ.pi fun _ : Fin n => S) =
        volume S ^ n • (Measure.pi fun _ : Fin n => rectangleSideLaw S) := by
    let : IsProbabilityMeasure (rectangleSideLaw S) := rectangleSideLaw_probability nonzero finite
    unfold sampleLaw
    rw [Measure.restrict_pi_pi]
    have eq : unitLaw.restrict S = volume S • rectangleSideLaw S := by
      unfold unitLaw
      rw [Measure.restrict_restrict_of_subset inside, scale_rectangleSideLaw nonzero finite]
    simp only [eq]
    exact pi_rescale (rectangleSideLaw S) (lt_top_iff_ne_top.mpr finite) n
  let R : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Set.univ.pi fun _ => A) ×ˢ (Set.univ.pi fun _ => B)
  have productScale : ((sampleLaw n).prod (sampleLaw n)).restrict R =
      (volume A * volume B) ^ n • ((Measure.pi fun _ : Fin n => μ).prod
        (Measure.pi fun _ : Fin n => ν)) := by
    rw [show R = (Set.univ.pi fun _ : Fin n => A) ×ˢ (Set.univ.pi fun _ : Fin n => B) by rfl,
      ← Measure.prod_restrict, sideScale sA pA fA, sideScale sB pB fB, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, mul_pow]
  have full : (∫ z, integrand z ∂((sampleLaw n).prod (sampleLaw n))) = bipartiteDensity false W n := by
    unfold bipartiteDensity
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    apply integral_congr_ae
    filter_upwards [GraphonBipartiteUpper.simultaneous_entries
      GraphonBipartiteUpper.pair_mem_unit_ae n] with xy hxy
    unfold integrand
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    exact clipped_eq hW (hxy i j).1 (hxy i j).2
  calc
    _ ≤ ((volume A * volume B).toReal) ^ n *
        ∫ z, integrand z ∂((Measure.pi fun _ : Fin n => μ).prod (Measure.pi fun _ : Fin n => ν)) :=
      mul_le_mul_of_nonneg_left jensen (pow_nonneg ENNReal.toReal_nonneg _)
    _ = ∫ z in R, integrand z ∂((sampleLaw n).prod (sampleLaw n)) := by
      rw [productScale, integral_smul_measure, ENNReal.toReal_pow, smul_eq_mul]
    _ ≤ bipartiteDensity false W n := full ▸
      setIntegral_le_integral fullInt (Eventually.of_forall int_nonneg)

end GraphonRectangles

namespace GraphonRectangles

open Filter MeasureTheory Metric OMA.S_mo_242129
open scoped Topology ENNReal BigOperators

theorem pow_scale_squeeze {m : ℝ} (hm : 0 ≤ m) (density : ℕ → ℝ)
    (nonnegative : ∀ n, 0 ≤ density n)
    (upper : ∀ n, density n ≤ m ^ (n * (n - 1)))
    (lower : ∀ a : ℝ, 0 < a → a < m → ∃ c : ℝ, 0 < c ∧
      ∀ n, c ^ n * a ^ (n * n) ≤ density n) :
    Tendsto (fun n : ℕ => density n ^ (1 / (n : ℝ) ^ 2)) atTop (𝓝 m) := by
  by_cases zero : m = 0
  · subst m
    have zeros :
        (fun n : ℕ => density n ^ (1 / (n : ℝ) ^ 2)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have power : n * (n - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
      have hd : density n = 0 := le_antisymm (by simpa [zero_pow power] using upper n)
        (nonnegative n)
      have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [hd, Real.zero_rpow (ne_of_gt (by positivity : 0 < 1 / (n : ℝ) ^ 2))]
    exact (tendsto_congr' zeros).mpr tendsto_const_nhds
  have hmPos : 0 < m := lt_of_le_of_ne hm (Ne.symm zero)
  have invT : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have expT : Tendsto (fun n : ℕ => 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub invT
  have upperT : Tendsto (fun n : ℕ => m ^ (1 - (n : ℝ)⁻¹)) atTop (𝓝 m) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow zero).tendsto.comp expT
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let a := (max l 0 + m) / 2
    have maxSmall : max l 0 < m := max_lt hl hmPos
    have ha : 0 < a := by
      dsimp [a]
      linarith [le_max_right l 0]
    have ha' : a < m := by dsimp [a]; linarith
    have hla : l < a := by dsimp [a]; linarith [le_max_left l 0]
    obtain ⟨c, hc, lowerBound⟩ := lower a ha ha'
    have cT : Tendsto (fun n : ℕ => c ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuousAt_const_rpow hc.ne').tendsto.comp invT
    have lowerT : Tendsto (fun n : ℕ => c ^ (n : ℝ)⁻¹ * a) atTop (𝓝 a) := by
      simpa using cT.mul (tendsto_const_nhds (x := a))
    filter_upwards [(tendsto_order.mp lowerT).1 l hla, eventually_ge_atTop 1] with n h hn
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have firstExp : (n : ℝ) * (1 / (n : ℝ) ^ 2) = (n : ℝ)⁻¹ := by
      field_simp
    have secondExp : (↑(n * n) : ℝ) * (1 / (n : ℝ) ^ 2) = 1 := by
      push_cast
      field_simp
    refine h.trans_le ?_
    calc
      _ = (c ^ n * a ^ (n * n)) ^ (1 / (n : ℝ) ^ 2) := by
        rw [Real.mul_rpow (pow_nonneg hc.le _) (pow_nonneg ha.le _),
          ← Real.rpow_natCast c n, ← Real.rpow_natCast a (n * n),
          ← Real.rpow_mul hc.le, ← Real.rpow_mul ha.le, firstExp, secondExp, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hc.le _) (pow_nonneg ha.le _))
        (lowerBound n) (by positivity)
  · intro l hl
    filter_upwards [(tendsto_order.mp upperT).2 l hl, eventually_ge_atTop 1] with n h hn
    have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have exponent : ((n * (n - 1) : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) = 1 - (n : ℝ)⁻¹ := by
      push_cast [Nat.cast_sub hn]
      field_simp
    calc
      _ ≤ (m ^ (n * (n - 1))) ^ (1 / (n : ℝ) ^ 2) :=
        Real.rpow_le_rpow (nonnegative n) (upper n) (by positivity)
      _ = m ^ (1 - (n : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast m (n * (n - 1)), ← Real.rpow_mul hm, exponent]
      _ < l := h

theorem nonnegative_bipartiteDensity {W : Kernel} (hW : IsGraphon W) (n : ℕ) (omitMatching : Bool) :
    0 ≤ bipartiteDensity omitMatching W n := by
  apply integral_nonneg_of_ae
  filter_upwards [GraphonBipartiteUpper.simultaneous_entries
    (GraphonBipartiteUpper.graphon_unit_ae hW) n] with z hz
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
    split
    · norm_num
    · exact (hz i j).1

theorem complete_le_crown {W : Kernel} (hW : IsGraphon W) (n : ℕ) :
    bipartiteDensity false W n ≤ bipartiteDensity true W n := by
  refine integral_mono_ae (GraphonBipartiteUpper.integrable_densityFactors hW false n)
    (GraphonBipartiteUpper.integrable_densityFactors hW true n) ?_
  filter_upwards [GraphonBipartiteUpper.simultaneous_entries
    (GraphonBipartiteUpper.graphon_unit_ae hW) n] with z hz
  refine Finset.prod_le_prod
    (fun i _ => Finset.prod_nonneg fun j _ => (hz i j).1) ?_
  intro i _
  refine Finset.prod_le_prod (fun j _ => (hz i j).1) ?_
  intro j _
  change W (z.1 i, z.2 j) ≤ if (true && decide (i = j)) then 1 else W (z.1 i, z.2 j)
  split
  · exact (hz i j).2
  · exact le_rfl

theorem complete_le_any {W : Kernel} (hW : IsGraphon W) (n : ℕ) (omitMatching : Bool) :
    bipartiteDensity false W n ≤ bipartiteDensity omitMatching W n := by
  cases omitMatching
  · rfl
  · exact complete_le_crown hW n

theorem any_le_crown {W : Kernel} (hW : IsGraphon W) (n : ℕ) (omitMatching : Bool) :
    bipartiteDensity omitMatching W n ≤ bipartiteDensity true W n := by
  cases omitMatching
  · exact complete_le_crown hW n
  · rfl

theorem rectangle_step : OMA.R_mo_242129_R1.H1 := by
  intro W hW omitMatching
  let m := essSup W (unitLaw.prod unitLaw)
  have hGraph := GraphonBipartiteUpper.graphon_unit_ae hW
  have aeUpper : ∀ᵐ z ∂(unitLaw.prod unitLaw), W z ≤ m :=
    ae_le_essSup ⟨1, hGraph.mono fun _ hz => hz.2⟩
  obtain ⟨z, hz, hmax⟩ := (hGraph.and aeUpper).exists
  refine pow_scale_squeeze (hz.1.trans hmax) (bipartiteDensity omitMatching W)
    (fun n => nonnegative_bipartiteDensity hW n omitMatching) ?_ ?_
  · intro n
    exact (any_le_crown hW n omitMatching).trans
      (GraphonBipartiteUpper.density_le_essSup_pow hW true n)
  · intro a ha ham
    obtain ⟨x, y, r, hr, hx, hy, high⟩ := high_average_rectangle hW ham
    let A := closedBall x r
    let B := closedBall y r
    have mA : MeasurableSet A := isClosed_closedBall.measurableSet
    have mB : MeasurableSet B := isClosed_closedBall.measurableSet
    have pA : (0 : ℝ≥0∞) < volume A := by
      rw [show volume A = ENNReal.ofReal (2 * r) from Real.volume_closedBall x r]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have pB : (0 : ℝ≥0∞) < volume B := by
      rw [show volume B = ENNReal.ofReal (2 * r) from Real.volume_closedBall y r]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have fA : volume A ≠ ∞ := by
      rw [show volume A = ENNReal.ofReal (2 * r) from Real.volume_closedBall x r]
      exact ENNReal.ofReal_ne_top
    have fB : volume B ≠ ∞ := by
      rw [show volume B = ENNReal.ofReal (2 * r) from Real.volume_closedBall y r]
      exact ENNReal.ofReal_ne_top
    let c := (volume A * volume B).toReal
    have cPos : 0 < c := ENNReal.toReal_pos (mul_ne_zero (ne_of_gt pA) (ne_of_gt pB))
      (ENNReal.mul_ne_top fA fB)
    refine ⟨c, cPos, fun n => ?_⟩
    have bound := bipartiteDensity_lower_rectangle hW hx hy mA mB
      (ne_of_gt pA) (ne_of_gt pB) fA fB n
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le high.le _) (pow_nonneg cPos.le n)).trans
      (bound.trans (complete_le_any hW n omitMatching))

end GraphonRectangles

theorem OMA.graphonBipartite : OMA.R_mo_242129_R1.H1 := GraphonRectangles.rectangle_step

open MeasureTheory OMA.S_mo_242129
open scoped BigOperators

namespace GraphonRankOne

noncomputable def orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

theorem mem_orientedEdges {n : ℕ} (G : SimpleGraph (Fin n)) (e : Fin n × Fin n) :
    e ∈ orientedEdges G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  classical
  simp [orientedEdges]

theorem first_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ((orientedEdges G).filter fun e => e.1 = v).card = ((G.neighborFinset v).filter fun j => v < j).card := by
  classical
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_filter, mem_orientedEdges, SimpleGraph.mem_neighborFinset] at h ⊢
    obtain ⟨⟨lt, adj⟩, rfl⟩ := h
    exact ⟨adj, lt⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
    simp only [Finset.mem_filter, mem_orientedEdges] at h k
    exact Prod.ext (h.2.trans k.2.symm) eq
  · intro j hj
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
    refine ⟨(v,j), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨(mem_orientedEdges G _).mpr ⟨hj.2, hj.1⟩, rfl⟩

theorem second_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ((orientedEdges G).filter fun e => e.2 = v).card = ((G.neighborFinset v).filter fun j => j < v).card := by
  classical
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨a,b⟩ h
    simp only [Finset.mem_filter, mem_orientedEdges, SimpleGraph.mem_neighborFinset] at h ⊢
    obtain ⟨⟨lt, adj⟩, rfl⟩ := h
    exact ⟨adj.symm, lt⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ k eq
    simp only [Finset.mem_filter, mem_orientedEdges] at h k
    exact Prod.ext eq (h.2.trans k.2.symm)
  · intro j hj
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
    refine ⟨(j,v), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨(mem_orientedEdges G _).mpr ⟨hj.2, hj.1.symm⟩, rfl⟩

theorem incidence_card {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    ((orientedEdges G).filter fun e => e.1 = v).card +
      ((orientedEdges G).filter fun e => e.2 = v).card = Nat.card (G.neighborSet v) := by
  classical
  rw [first_card, second_card, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have same : (G.neighborFinset v).filter (fun j => j < v) =
      (G.neighborFinset v).filter (fun j => ¬v < j) := by
    ext j
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine and_congr_right fun adj => ⟨fun lt => not_lt_of_gt lt, fun notGt => ?_⟩
    exact lt_of_le_of_ne (le_of_not_gt notGt) adj.ne.symm
  rw [same, Finset.card_filter_add_card_filter_not]

theorem rank_one_product {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n → ℝ) :
    (∏ e ∈ orientedEdges G, a e.1 * a e.2) = ∏ v : Fin n, (a v) ^ Nat.card (G.neighborSet v) := by
  classical
  rw [Finset.prod_mul_distrib, ← Finset.prod_fiberwise' (orientedEdges G) Prod.fst a,
    ← Finset.prod_fiberwise' (orientedEdges G) Prod.snd a, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finset.prod_const, ← pow_add, incidence_card]

end GraphonRankOne

theorem OMA.graphonRankOne : OMA.R_mo_242129_R1.H3 := by
  intro n G f _ _
  classical
  let : SigmaFinite unitLaw := inferInstanceAs
    (SigmaFinite ((volume : Measure ℝ).restrict (Set.Icc 0 1)))
  change (∫ x, ∏ e ∈ GraphonRankOne.orientedEdges G, f (x e.1) * f (x e.2)
    ∂(Measure.pi fun _ => unitLaw)) = _
  calc
    _ = ∫ x : Fin n → ℝ, ∏ v : Fin n, (f (x v)) ^ Nat.card (G.neighborSet v)
          ∂(Measure.pi fun _ => unitLaw) := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => GraphonRankOne.rank_one_product G (f ∘ x))
    _ = _ := integral_fintype_prod_eq_prod
      (E := fun _ : Fin n => ℝ) (μ := fun _ => unitLaw)
      (fun v (x : ℝ) => (f x) ^ Nat.card (G.neighborSet v))

namespace GraphonClique

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

theorem pair_measurePreserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin n → X => (x i, x j))
      (Measure.pi fun _ : Fin n => μ) (μ.prod μ) := by
  let p : Fin n → Prop := fun k => k = i
  let : Fintype (Subtype p) := Subtype.fintype p
  let : Fintype {k // ¬p k} := Subtype.fintype _
  let left : Subtype p := ⟨i, rfl⟩
  let right : {k // ¬p k} := ⟨j, hij.symm⟩
  have split := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => μ) p
  have first := measurePreserving_eval (fun _ : Subtype p => μ) left
  have second := measurePreserving_eval (fun _ : {k // ¬p k} => μ) right
  exact (first.prod second).comp split

theorem finite_pi_mono {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ) ≤ (Measure.pi fun _ : Fin n => ν) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  | succ n ih =>
    let i : Fin (n + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i
    have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i
    have hn := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
    have prod_le := Measure.prod_mono h ih
    have mapped := Measure.map_mono prod_le e.symm.measurable
    rw [(MeasurePreserving.symm e hm).map_eq,
      (MeasurePreserving.symm e hn).map_eq] at mapped
    exact mapped

def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2

def swapEmbedding (n : ℕ) : (Fin n × Fin n) ↪ (Fin n × Fin n) :=
  (Equiv.prodComm (Fin n) (Fin n)).toEmbedding

theorem swap_mem_upperPairs {n : ℕ} {ij : Fin n × Fin n} :
    ij ∈ (upperPairs n).map (swapEmbedding n) ↔ ij.2 < ij.1 := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨i, j⟩, h, rfl⟩
    simpa [upperPairs, swapEmbedding] using h
  · intro h
    exact ⟨ij.swap, by simpa [upperPairs] using h, by simp [swapEmbedding]⟩

theorem offDiag_eq_upper_union (n : ℕ) :
    (Finset.univ : Finset (Fin n)).offDiag =
      upperPairs n ∪ (upperPairs n).map (swapEmbedding n) := by
  ext p
  rw [Finset.mem_offDiag, Finset.mem_union, swap_mem_upperPairs]
  simp only [Finset.mem_univ, true_and, upperPairs, Finset.mem_filter]
  exact ne_iff_lt_or_gt

theorem upper_disjoint_swap (n : ℕ) :
    Disjoint (upperPairs n) ((upperPairs n).map (swapEmbedding n)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact (show p.1 < p.2 by simpa [upperPairs] using hp).asymm
    (swap_mem_upperPairs.mp hq)

theorem upperPairs_card (n : ℕ) : (upperPairs n).card = n.choose 2 := by
  have h := congrArg Finset.card (offDiag_eq_upper_union n)
  simp only [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint (upper_disjoint_swap n), Finset.card_map] at h
  rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, Nat.mul_one, h]
  omega

theorem offDiag_sum {A : Type*} [AddCommMonoid A] (n : ℕ) (f : Fin n × Fin n → A)
    (hsym : ∀ i j, f (j, i) = f (i, j)) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p =
      (∑ p ∈ upperPairs n, f p) + (∑ p ∈ upperPairs n, f p) := by
  rw [offDiag_eq_upper_union, Finset.sum_union (upper_disjoint_swap n), Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  exact hsym i j

end GraphonClique

namespace GraphonClique

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

noncomputable def pairSum (f : Kernel) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ p ∈ upperPairs n, f (x p.1, x p.2)

theorem measurable_pairSum {f : Kernel} (hf : Measurable f) (n : ℕ) :
    Measurable (pairSum f : (Fin n → ℝ) → ℝ) := by
  unfold pairSum
  exact Finset.measurable_sum _ fun p _ =>
    hf.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))

theorem pairSum_bounds {f : Kernel} {l : ℝ} (hb : ∀ z, f z ∈ Set.Icc l 0)
    {n : ℕ} (x : Fin n → ℝ) : pairSum f x ∈ Set.Icc ((n.choose 2 : ℝ) * l) 0 := by
  unfold pairSum
  constructor
  · calc
      (n.choose 2 : ℝ) * l = ∑ _p ∈ upperPairs n, l := by simp [upperPairs_card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun p _ => (hb _).1
  · exact Finset.sum_nonpos fun p _ => (hb _).2

theorem integrable_pairExp {f : Kernel} (hf : Measurable f) {l : ℝ}
    (hb : ∀ z, f z ∈ Set.Icc l 0) {n : ℕ}
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    Integrable (fun x => Real.exp (pairSum f x)) μ := by
  apply Integrable.of_mem_Icc 0 1 (Real.continuous_exp.measurable.comp
    (measurable_pairSum hf n)).aemeasurable
  exact Eventually.of_forall fun x => ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (pairSum_bounds hb x).2⟩

theorem pairSum_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : Kernel} (hf : Measurable f) {l : ℝ}
    (hb : ∀ z, f z ∈ Set.Icc l 0) (n : ℕ) :
    (∫ x : Fin n → ℝ, pairSum f x ∂(Measure.pi fun _ : Fin n => μ)) =
      (n.choose 2 : ℝ) * ∫ z, f z ∂(μ.prod μ) := by
  let sample := Measure.pi fun _ : Fin n => μ
  have pairInt (p : Fin n × Fin n) :
      Integrable (fun x : Fin n → ℝ => f (x p.1, x p.2)) sample :=
    Integrable.of_mem_Icc l 0
      (hf.comp ((measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))).aemeasurable
      (Eventually.of_forall fun x => hb (x p.1, x p.2))
  have mapped (p : Fin n × Fin n) (hp : p ∈ upperPairs n) :
      (∫ x : Fin n → ℝ, f (x p.1, x p.2) ∂sample) = ∫ z, f z ∂(μ.prod μ) := by
    have hlt : p.1 < p.2 := by simpa [upperPairs] using hp
    have preserve := pair_measurePreserving μ hlt.ne
    rw [← preserve.map_eq, integral_map preserve.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ x : Fin n → ℝ, ∑ p ∈ upperPairs n, f (x p.1, x p.2) ∂sample) = _
  rw [integral_finsetSum _ (fun p _ => pairInt p)]
  calc
    (∑ p ∈ upperPairs n, ∫ x : Fin n → ℝ, f (x p.1, x p.2) ∂sample) =
        ∑ _p ∈ upperPairs n, ∫ z, f z ∂(μ.prod μ) :=
      Finset.sum_congr rfl mapped
    _ = _ := by simp [upperPairs_card, nsmul_eq_mul]

theorem jensen_pairSum (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : Kernel} (hf : Measurable f) {l : ℝ}
    (hb : ∀ z, f z ∈ Set.Icc l 0) (n : ℕ) :
    Real.exp ((n.choose 2 : ℝ) * ∫ z, f z ∂(μ.prod μ)) ≤
      ∫ x : Fin n → ℝ, Real.exp (pairSum f x) ∂(Measure.pi fun _ : Fin n => μ) := by
  let sample := Measure.pi fun _ : Fin n => μ
  have hs : Integrable (pairSum f) sample :=
    Integrable.of_mem_Icc _ 0 (measurable_pairSum hf n).aemeasurable
      (Eventually.of_forall (pairSum_bounds hb))
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hs (integrable_pairExp hf hb sample)
  rw [pairSum_integral μ hf hb n] at h
  exact h

theorem dominated_pairExp (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ≥0∞} (hC : C < ∞) (hdom : ν ≤ C • μ) {f : Kernel} (hf : Measurable f) {l : ℝ}
    (hb : ∀ z, f z ∈ Set.Icc l 0) (n : ℕ) :
    Real.exp ((n.choose 2 : ℝ) * ∫ z, f z ∂(ν.prod ν)) ≤
      C.toReal ^ n * ∫ x : Fin n → ℝ, Real.exp (pairSum f x)
        ∂(Measure.pi fun _ : Fin n => μ) := by
  let : IsFiniteMeasure (C • μ) := ⟨by
    simpa [Measure.smul_apply, smul_eq_mul] using hC⟩
  let μn := Measure.pi fun _ : Fin n => C • μ
  have comparison := integral_mono_measure (finite_pi_mono hdom n)
    (ae_of_all μn fun x => (Real.exp_pos (pairSum f x)).le) (integrable_pairExp hf hb μn)
  refine (jensen_pairSum ν hf hb n).trans ?_
  simpa [GraphonRectangles.pi_rescale μ hC n, integral_smul_measure, ENNReal.toReal_pow] using comparison

end GraphonClique

namespace GraphonClique

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

local instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

theorem unitLaw_ae_square :
    ∀ᵐ z ∂(unitLaw.prod unitLaw), z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hx : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact (Measure.quasiMeasurePreserving_fst.ae hx).and (Measure.quasiMeasurePreserving_snd.ae hx)

noncomputable def clippedLog (W : Kernel) (δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.log (max δ (min 1 (W z)))

theorem measurable_clippedLog {W : Kernel} (hW : IsGraphon W) (δ : ℝ) :
    Measurable (clippedLog W δ) :=
  Real.measurable_log.comp (measurable_const.max (measurable_const.min hW.1))

theorem clippedLog_bounds {W : Kernel} {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1) (z : ℝ × ℝ) :
    clippedLog W δ z ∈ Set.Icc (Real.log δ) 0 := by
  dsimp [clippedLog]
  exact ⟨Real.log_le_log hδ (le_max_left _ _),
    Real.log_nonpos (hδ.le.trans (le_max_left _ _)) (max_le hs (min_le_left _ _))⟩

theorem delta_le_one {W : Kernel} (hW : IsGraphon W) {δ : ℝ}
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) : δ ≤ 1 := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := (unitLaw_ae_square.and hδ).exists
  exact hxy.trans (hW.2 x y hx hy).2.2

theorem clippedLog_exp_ae {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hpos : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) :
    ∀ᵐ z ∂(unitLaw.prod unitLaw), Real.exp (clippedLog W δ z) = W z := by
  filter_upwards [unitLaw_ae_square, hδ] with z hz hf
  have h₁ := (hW.2 z.1 z.2 hz.1 hz.2).2.2
  rw [clippedLog, min_eq_right h₁, max_eq_right hf, Real.exp_log (hpos.trans_le hf)]

theorem dominated_prod_ae {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ≥0∞}
    (hC : C < ∞) (h : ν ≤ C • unitLaw) {P : (ℝ × ℝ) → Prop}
    (hp : ∀ᵐ z ∂(unitLaw.prod unitLaw), P z) : ∀ᵐ z ∂(ν.prod ν), P z := by
  let : IsFiniteMeasure (C • unitLaw) := ⟨by
    simpa [Measure.smul_apply, smul_eq_mul] using
      ENNReal.mul_lt_top hC (measure_lt_top unitLaw Set.univ)⟩
  have comparison := Measure.prod_mono h h
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at comparison
  exact ae_mono comparison (Measure.ae_smul_measure hp (C * C))

theorem clippedLog_integral_eq {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {C : ℝ≥0∞}
    (hC : C < ∞) (hdom : ν ≤ C • unitLaw) :
    (∫ z, clippedLog W δ z ∂(ν.prod ν)) = ∫ z, Real.log (W z) ∂(ν.prod ν) := by
  apply integral_congr_ae
  filter_upwards [dominated_prod_ae hC hdom (clippedLog_exp_ae hW hp hδ)] with z hz
  rw [← hz, Real.log_exp]

theorem clique_eq_integral_exp {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) (n : ℕ) :
    density (⊤ : SimpleGraph (Fin n)) W =
      ∫ x : Fin n → ℝ, Real.exp (pairSum (clippedLog W δ) x) ∂(sampleLaw n) := by
  classical
  dsimp only [density]
  apply integral_congr_ae
  have all : ∀ᵐ x ∂(sampleLaw n), ∀ p ∈ upperPairs n,
      Real.exp (clippedLog W δ (x p.1, x p.2)) = W (x p.1, x p.2) := by
    rw [Filter.eventually_all_finset]
    intro p hmem
    have hlt : p.1 < p.2 := by simpa [upperPairs] using hmem
    exact (pair_measurePreserving unitLaw hlt.ne).quasiMeasurePreserving.ae
      (clippedLog_exp_ae hW hp hδ)
  filter_upwards [all] with x hx
  rw [pairSum, Real.exp_sum]
  apply Finset.prod_congr
  · ext p
    simp [upperPairs, SimpleGraph.top_adj]
    exact fun h => h.ne
  · intro p hmem
    exact (hx p hmem).symm

theorem energy_candidates_bounds {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {C : ℝ≥0∞}
    (hC : C < ∞) (hdom : ν ≤ C • unitLaw) :
    (∫ z, Real.log (W z) ∂(ν.prod ν)) ∈ Set.Icc (Real.log δ) 0 := by
  rw [← clippedLog_integral_eq hW hp hδ ν hC hdom]
  have hb := clippedLog_bounds (W := W) hp (delta_le_one hW hδ)
  have int : Integrable (clippedLog W δ) (ν.prod ν) :=
    Integrable.of_mem_Icc _ 0 (measurable_clippedLog hW δ).aemeasurable (Eventually.of_forall hb)
  refine ⟨?_, ?_⟩
  · simpa using integral_mono (integrable_const (Real.log δ)) int (fun z => (hb z).1)
  · exact integral_nonpos fun z => (hb z).2

theorem edgeRatio_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) / (n.choose 2 : ℝ)) atTop (𝓝 0) := by
  have atInfinity : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun n : ℕ => 2 / ((n : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop atInfinity
  refine ratio.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_choose_two]
  field_simp

end GraphonClique

namespace GraphonClique

open Filter MeasureTheory OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

local instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

def energies (W : Kernel) : Set ℝ :=
  {e | ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ν ≤ C • unitLaw) ∧ e = ∫ z, Real.log (W z) ∂(ν.prod ν)}

theorem energies_nonempty (W : Kernel) : (energies W).Nonempty :=
  ⟨_, unitLaw, inferInstance, ⟨1, ENNReal.one_lt_top, by rw [one_smul]⟩, rfl⟩

theorem energies_bddAbove {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) : BddAbove (energies W) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ν, hν, ⟨C, hc, hd⟩, rfl⟩
  let : IsProbabilityMeasure ν := hν
  exact (energy_candidates_bounds hW hp hδ ν hc hd).2

theorem density_comparison {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {C : ℝ≥0∞}
    (hC : C < ∞) (hdom : ν ≤ C • unitLaw) (n : ℕ) :
    Real.exp ((n.choose 2 : ℝ) * ∫ z, Real.log (W z) ∂(ν.prod ν)) ≤
      C.toReal ^ n * density (⊤ : SimpleGraph (Fin n)) W := by
  have h := dominated_pairExp unitLaw ν hC hdom (measurable_clippedLog hW δ)
    (clippedLog_bounds hp (delta_le_one hW hδ)) n
  rw [clippedLog_integral_eq hW hp hδ ν hC hdom] at h
  rw [clique_eq_integral_exp hW hp hδ]
  exact h

theorem cliqueDensity_positive {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) (n : ℕ) :
    0 < density (⊤ : SimpleGraph (Fin n)) W := by
  have h := density_comparison hW hp hδ unitLaw ENNReal.one_lt_top
    (show unitLaw ≤ 1 • unitLaw by rw [one_smul]) n
  simp only [ENNReal.toReal_one, one_pow, one_mul] at h
  exact (Real.exp_pos _).trans_le h

theorem eventually_gt_below_energy {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) {a : ℝ} (ha : a < cliqueEnergy W) :
    ∀ᶠ n : ℕ in atTop, a < Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ) := by
  obtain ⟨e, ⟨ν, hν, ⟨C, hc, hd⟩, he⟩, hae⟩ :=
    (lt_csSup_iff (energies_bddAbove hW hp hδ) (energies_nonempty W)).mp ha
  let : IsProbabilityMeasure ν := hν
  have hc₁ : 1 ≤ C := by
    simpa [Measure.smul_apply, smul_eq_mul] using hd Set.univ
  have hcpos : 0 < C.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le hc₁).ne' hc.ne
  have lower_limit : Tendsto (fun n : ℕ => e - (n : ℝ) / (n.choose 2 : ℝ) * Real.log C.toReal)
      atTop (𝓝 e) := by
    simpa using tendsto_const_nhds.sub (edgeRatio_tendsto.mul_const (Real.log C.toReal))
  filter_upwards [eventually_ge_atTop (2 : ℕ), (tendsto_order.mp lower_limit).1 a hae] with n hn hlt
  have hk : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have h := density_comparison hW hp hδ ν hc hd n
  rw [← he] at h
  have hlog := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul (pow_pos hcpos n).ne' (cliqueDensity_positive hW hp hδ n).ne',
    Real.log_pow] at hlog
  apply hlt.trans_le
  calc
    e - (n : ℝ) / (n.choose 2 : ℝ) * Real.log C.toReal =
        ((n.choose 2 : ℝ) * e - n * Real.log C.toReal) / (n.choose 2 : ℝ) := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hk.le

end GraphonClique

namespace GraphonClique

open Filter MeasureTheory Metric OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

noncomputable def neighborLaw (x r : ℝ) : Measure ℝ :=
  (volume (closedBall x r))⁻¹ • (volume : Measure ℝ).restrict (closedBall x r)

theorem neighborLaw_probability {x r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (neighborLaw x r) where
  measure_univ := by
    have nonzero : volume (closedBall x r) ≠ 0 := by
      rw [Real.volume_closedBall]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
    rw [neighborLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel nonzero (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)]

theorem neighborLaw_dom {x r : ℝ} (inside : closedBall x r ⊆ Set.Icc (0 : ℝ) 1) :
    neighborLaw x r ≤ (ENNReal.ofReal (2 * r))⁻¹ • unitLaw := by
  rw [neighborLaw, Real.volume_closedBall, unitLaw]
  apply Measure.le_iff'.mpr
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr

theorem neighborProduct_average (f : Kernel) (x y r : ℝ) :
    (∫ z, f z ∂((neighborLaw x r).prod (neighborLaw y r))) =
      ⨍ z in closedBall (x, y) r, f z ∂(volume : Measure (ℝ × ℝ)) := by
  rw [← closedBall_prod_same, setAverage_eq']
  change _ = ∫ z, f z ∂(((volume : Measure ℝ).prod volume)
    (closedBall x r ×ˢ closedBall y r))⁻¹ •
      (((volume : Measure ℝ).prod volume).restrict (closedBall x r ×ˢ closedBall y r))
  rw [neighborLaw, neighborLaw, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, Measure.prod_prod, ← Measure.prod_restrict, ENNReal.mul_inv]
  · right
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top
  · left
    rw [Real.volume_closedBall]
    exact ENNReal.ofReal_ne_top

theorem ae_neighborProduct_limit {f : Kernel} (hf : Measurable f) {l : ℝ}
    (hb : ∀ z, f z ∈ Set.Icc l 0) :
    ∀ᵐ z ∂(unitLaw.prod unitLaw),
      Tendsto (fun r : ℝ => ∫ w, f w ∂((neighborLaw z.1 r).prod (neighborLaw z.2 r)))
        (𝓝[>] 0) (𝓝 (f z)) := by
  let μ : Measure (ℝ × ℝ) := volume
  have unit_eq : unitLaw.prod unitLaw = μ.restrict (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [unitLaw, Measure.prod_restrict]
    rfl
  have loc : LocallyIntegrable f μ := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    let : IsFiniteMeasure (μ.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
    exact Integrable.of_mem_Icc l 0 hf.aemeasurable (Eventually.of_forall hb)
  rw [unit_eq]
  filter_upwards [ae_mono Measure.restrict_le_self
    (IsUnifLocDoublingMeasure.ae_tendsto_average μ loc 1)] with z hz
  have h := hz (fun _ => z) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Metric.mem_closedBall_self (by simpa using (le_of_lt hr)))
  exact h.congr fun r => (neighborProduct_average f z.1 z.2 r).symm

noncomputable def mixture {n : ℕ} (m : Fin n → Measure ℝ) : Measure ℝ :=
  (n : ℝ≥0∞)⁻¹ • Measure.sum m

theorem mixture_probability {n : ℕ} (hn : 0 < n) (m : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (m i)] : IsProbabilityMeasure (mixture m) where
  measure_univ := by
    rw [mixture, Measure.smul_apply, Measure.sum_fintype, Measure.finsetSum_apply, smul_eq_mul]
    simpa using ENNReal.inv_mul_cancel
      (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ≥0∞) ≠ 0) (ENNReal.natCast_ne_top n)

theorem mixture_dom {n : ℕ} (hn : 0 < n) (m : Fin n → Measure ℝ)
    {C : ℝ≥0∞} (hm : ∀ i, m i ≤ C • unitLaw) :
    mixture m ≤ C • unitLaw := by
  apply Measure.le_iff'.mpr
  intro s
  rw [mixture, Measure.smul_apply, Measure.sum_fintype, Measure.finsetSum_apply, smul_eq_mul]
  calc
    (n : ℝ≥0∞)⁻¹ * ∑ i : Fin n, m i s ≤
        (n : ℝ≥0∞)⁻¹ * ∑ _i : Fin n, (C • unitLaw) s := by
      gcongr with i
      exact hm i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n), one_mul]

theorem mixture_integral {n : ℕ} (m : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (m i)] {f : Kernel} (hf : Measurable f)
    {l : ℝ} (hb : ∀ z, f z ∈ Set.Icc l 0) :
    (∫ z, f z ∂((mixture m).prod (mixture m))) =
      ((n : ℝ)⁻¹)^2 * ∑ p : Fin n × Fin n, ∫ z, f z ∂((m p.1).prod (m p.2)) := by
  have integrable (p : Fin n × Fin n) :
      Integrable f ((m p.1).prod (m p.2)) :=
    Integrable.of_mem_Icc l 0 hf.aemeasurable (Eventually.of_forall hb)
  rw [mixture, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.prod_sum, integral_smul_measure, Measure.sum_fintype,
    integral_finsetSum_measure (fun p _ => integrable p)]
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv, pow_two, smul_eq_mul]

end GraphonClique

namespace GraphonClique

open Filter MeasureTheory Metric OMA.S_mo_242129
open scoped BigOperators ENNReal Topology

local instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

theorem ae_sample_interior (n : ℕ) :
    ∀ᵐ x ∂(sampleLaw n), ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : ∀ᵐ z ∂unitLaw, z ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [unitLaw, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  rw [eventually_all]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae h

theorem ae_all_pair_limits {f : Kernel} (hf : Measurable f) {l : ℝ}
    (hb : ∀ z, f z ∈ Set.Icc l 0) (n : ℕ) :
    ∀ᵐ x ∂(sampleLaw n), ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      Tendsto (fun r : ℝ => ∫ z, f z ∂((neighborLaw (x p.1) r).prod (neighborLaw (x p.2) r)))
        (𝓝[>] 0) (𝓝 (f (x p.1, x p.2))) := by
  rw [Filter.eventually_all_finset]
  intro p hp
  exact (pair_measurePreserving unitLaw (Finset.mem_offDiag.mp hp).2.2).quasiMeasurePreserving.ae
    (ae_neighborProduct_limit hf hb)

theorem eventually_neighbor_inside {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, closedBall (x i) r ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [eventually_all]
  intro i
  have hpos : 0 < min (x i) (1 - x i) := lt_min (hx i).1 (sub_pos.mpr (hx i).2)
  filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds] with r hr
  rw [Real.closedBall_eq_Icc]
  intro z hz
  have hleft := hr.trans_le (min_le_left _ _)
  have hright := hr.trans_le (min_le_right _ _)
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem mixture_offDiag_bound {n : ℕ} (hn : 0 < n) (m : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (m i)] {f : Kernel} (hf : Measurable f)
    {l E : ℝ} (hb : ∀ z, f z ∈ Set.Icc l 0)
    (h : (∫ z, f z ∂((mixture m).prod (mixture m))) ≤ E) :
    (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ∫ z, f z ∂((m p.1).prod (m p.2))) +
      (n : ℝ) * l ≤ (n : ℝ)^2 * E := by
  let a (p : Fin n × Fin n) := ∫ z, f z ∂((m p.1).prod (m p.2))
  have point (p : Fin n × Fin n) : l ≤ a p := by
    have hi : Integrable f ((m p.1).prod (m p.2)) :=
      Integrable.of_mem_Icc l 0 hf.aemeasurable (Eventually.of_forall hb)
    simpa [a] using integral_mono (integrable_const l) hi (fun z => (hb z).1)
  have diag : (n : ℝ) * l ≤ ∑ p ∈ (Finset.univ : Finset (Fin n)).diag, a p := by
    calc
      (n : ℝ) * l = ∑ _p ∈ (Finset.univ : Finset (Fin n)).diag, l := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun p _ => point p
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, a p) + (n : ℝ) * l ≤ _
  calc
    _ ≤ ∑ p : Fin n × Fin n, a p := by
      rw [← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag _)]
      linarith
    _ = (n : ℝ)^2 * (∫ z, f z ∂((mixture m).prod (mixture m))) := by
      rw [mixture_integral m hf hb]
      change (∑ p, a p) = (n : ℝ)^2 * ((n : ℝ)⁻¹ ^ 2 * ∑ p, a p)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem pairSum_upper_ae {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ x ∂(sampleLaw n), pairSum (clippedLog W δ) x ≤
      (n.choose 2 : ℝ) * cliqueEnergy W + ((n : ℝ) * (cliqueEnergy W - Real.log δ)) / 2 := by
  let f := clippedLog W δ
  let l := Real.log δ
  let E := cliqueEnergy W
  have hf : Measurable f := measurable_clippedLog hW δ
  have hb : ∀ z, f z ∈ Set.Icc l 0 := clippedLog_bounds hp (delta_le_one hW hδ)
  filter_upwards [ae_sample_interior n, ae_all_pair_limits hf hb n] with x hx hlim
  let a (r : ℝ) (p : Fin n × Fin n) := ∫ z, f z
    ∂((neighborLaw (x p.1) r).prod (neighborLaw (x p.2) r))
  have hsum : Tendsto (fun r : ℝ =>
        (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, a r p) + (n : ℝ) * l)
      (𝓝[>] 0) (𝓝 ((∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f (x p.1, x p.2)) +
        (n : ℝ) * l)) :=
    (tendsto_finsetSum _ hlim).add_const _
  have samples : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, a r p) + (n : ℝ) * l ≤ (n : ℝ)^2 * E := by
    filter_upwards [self_mem_nhdsWithin, eventually_neighbor_inside hx] with r hr hrinside
    let m (i : Fin n) := neighborLaw (x i) r
    let : ∀ i, IsProbabilityMeasure (m i) := fun _ => neighborLaw_probability hr
    have hnpos : 0 < n := by omega
    let : IsProbabilityMeasure (mixture m) := mixture_probability hnpos m
    let C := (ENNReal.ofReal (2 * r))⁻¹
    have hc : C < ∞ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr
      (mul_pos zero_lt_two (show 0 < r from hr)))
    have hdom : mixture m ≤ C • unitLaw := mixture_dom hnpos m fun i => neighborLaw_dom (hrinside i)
    have avg : (∫ z, f z ∂((mixture m).prod (mixture m))) ≤ E := by
      rw [clippedLog_integral_eq hW hp hδ (mixture m) hc hdom]
      exact le_csSup (energies_bddAbove hW hp hδ) ⟨mixture m, inferInstance, ⟨C, hc, hdom⟩, rfl⟩
    exact mixture_offDiag_bound hnpos m hf hb avg
  have h := le_of_tendsto hsum samples
  have symm (i j : Fin n) : f (x j, x i) = f (x i, x j) := by
    unfold f clippedLog
    rw [(hW.2 _ _ (Set.Ioo_subset_Icc_self (hx j)) (Set.Ioo_subset_Icc_self (hx i))).1]
  rw [offDiag_sum _ (fun p => f (x p.1, x p.2)) symm] at h
  change pairSum f x + pairSum f x + (n : ℝ) * l ≤ (n : ℝ)^2 * E at h
  change pairSum f x ≤ _ * E + ((n : ℝ) * (E - l)) / 2
  rw [Nat.cast_choose_two]
  nlinarith

theorem eventually_lt_above_energy {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) {a : ℝ} (ha : cliqueEnergy W < a) :
    ∀ᶠ n : ℕ in atTop, Real.log (density (⊤ : SimpleGraph (Fin n)) W) / (n.choose 2 : ℝ) < a := by
  let error := (cliqueEnergy W - Real.log δ) / 2
  have upper_limit : Tendsto (fun n : ℕ => cliqueEnergy W + ((n : ℝ) / (n.choose 2 : ℝ)) * error)
      atTop (𝓝 (cliqueEnergy W)) := by
    simpa using tendsto_const_nhds.add (edgeRatio_tendsto.mul_const error)
  filter_upwards [eventually_ge_atTop (2 : ℕ), (tendsto_order.mp upper_limit).2 a ha] with n hn hlt
  let M := (n.choose 2 : ℝ) * cliqueEnergy W + ((n : ℝ) * (cliqueEnergy W - Real.log δ)) / 2
  let : IsProbabilityMeasure (sampleLaw n) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin n => unitLaw))
  have comparison : density (⊤ : SimpleGraph (Fin n)) W ≤ Real.exp M := by
    rw [clique_eq_integral_exp hW hp hδ]
    have hi := integrable_pairExp (measurable_clippedLog hW δ)
      (clippedLog_bounds hp (delta_le_one hW hδ)) (sampleLaw n)
    have h := integral_mono_ae hi (integrable_const (Real.exp M))
      ((pairSum_upper_ae hW hp hδ hn).mono fun x hx => Real.exp_le_exp.mpr hx)
    simpa using h
  have hlog := Real.log_le_log (cliqueDensity_positive hW hp hδ n) comparison
  rw [Real.log_exp] at hlog
  have hk : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right hlog hk.le) ?_
  convert hlt using 1
  dsimp [M, error]
  field_simp

theorem clique_limit {W : Kernel} (hW : IsGraphon W) {δ : ℝ} (hp : 0 < δ)
    (hδ : ∀ᵐ z ∂(unitLaw.prod unitLaw), δ ≤ W z) :
    Tendsto (fun n : ℕ => Real.log (density (⊤ : SimpleGraph (Fin n)) W) /
      (n.choose 2 : ℝ)) atTop (𝓝 (cliqueEnergy W)) :=
  tendsto_order.mpr ⟨fun _ => eventually_gt_below_energy hW hp hδ,
    fun _ => eventually_lt_above_energy hW hp hδ⟩

end GraphonClique

theorem OMA.solution : type_of% @OMA.S_mo_242129.main := by
  apply OMA.R_mo_242129_R1.main OMA.graphonBipartite _ OMA.graphonRankOne
  intro W hW hδ
  obtain ⟨δ, hpos, hlower⟩ := hδ
  exact GraphonClique.clique_limit hW hpos hlower
