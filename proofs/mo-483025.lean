import OMAStatements.S_mo_483025

/-!
Crux. For every d ≥ 1, every convex hull P ⊆ ℝᵈ of finitely many integer
points with nonempty interior, every continuous g : ℝᵈ → ℝ, and every
family of finite sets s(k) ⊆ ℤᵈ containing all z whose closed cube C(k,z)
of side 1/k centered at z/k meets P for every integer k ≥ 1, the limit
as k tends to infinity of
  k^(-(d-1)) ∑_{z ∈ s(k)} g(z/k) (1_P(z/k) - k^d vol(C(k,z) ∩ P))
equals (1/2) boundaryIntegral P g, with the facet lattice measures of
the statement.
-/

namespace OMA.S_mo_483025

open scoped BigOperators Pointwise Topology
open Asymptotics Filter MeasureTheory Set

private theorem latticePolytope_isCompact {n : ℕ} {P : Set (Point n)}
    (hP : IsLatticePolytope P) : IsCompact P := by
  obtain ⟨vs, rfl⟩ := hP
  exact (vs.finite_toSet.image latticePoint).isCompact_convexHull ℝ

private theorem continuous_extension {n : ℕ} {P : Set (Point n)} {f : Point n → ℝ}
    (hP : IsLatticePolytope P) (hf : ContinuousOn f P) :
    ∃ g : Point n → ℝ, Continuous g ∧ Set.EqOn g f P := by
  let F : C(P, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hclosed := (latticePolytope_isCompact hP).isClosed
  obtain ⟨g, hg⟩ := F.exists_extension' hclosed.isClosedEmbedding_subtypeVal
  exact ⟨g, g.continuous, fun x hx => congrFun hg (⟨x, hx⟩ : P)⟩

private theorem centered_cube_volume {n : ℕ} (u : Point n) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (Point n)).real
      (Icc (u - fun _ => r) (u + fun _ => r)) = (2 * r) ^ n := by
  change ((volume : Measure (Point n)) (Icc _ _)).toReal = _
  have h : u - (fun _ => r) ≤ u + (fun _ => r) := by
    intro i
    change u i - r ≤ u i + r
    linarith
  rw [Real.volume_Icc_pi_toReal h]
  simp only [Pi.add_apply, Pi.sub_apply]
  have hi : ∀ i : Fin n, u i + r - (u i - r) = 2 * r := fun i => by ring
  simp [hi]

private theorem symmetric_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : MeasurePreserving (fun x : ℝ => -x) μ μ) (t : ℝ) :
    μ.real (Iic t) + μ.real (Iic (-t)) = 1 := by
  have hpre : (fun x : ℝ => -x) ⁻¹' Iic (-t) = Ici t := by
    ext x
    simp
  have hsym : μ.real (Iic (-t)) = μ.real (Ici t) := by
    rw [← hμ.measureReal_preimage measurableSet_Iic.nullMeasurableSet, hpre]
  have heq : μ (Ici t) = μ (Ioi t) := by
    have hu : Ici t = Ioi t ∪ {t} := by
      ext x
      simp only [mem_Ici, mem_union, mem_Ioi, mem_singleton_iff]
      exact le_iff_lt_or_eq.trans (by simp [eq_comm])
    rw [hu, measure_union (by simp) (measurableSet_singleton t), measure_singleton, add_zero]
  rw [hsym, show μ.real (Ici t) = μ.real (Ioi t) by simp only [measureReal_def, heq],
    ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  ring

private noncomputable def layerWeight (μ : Measure ℝ) (m : ℤ) : ℝ :=
  (if m ≤ 0 then 1 else 0) - μ.real (Iic (-(m : ℝ)))

private theorem layerWeight_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : MeasurePreserving (fun x : ℝ => -x) μ μ) {m : ℤ} (hm : m ≠ 0) :
    layerWeight μ (-m) = -layerWeight μ m := by
  have h := symmetric_cdf hμ (m : ℝ)
  simp only [layerWeight, Int.cast_neg, neg_neg]
  rcases lt_or_gt_of_ne hm with hm | hm
  · rw [if_pos hm.le, if_neg (by omega : ¬ -m ≤ 0)]
    linarith
  · rw [if_neg (by omega : ¬ m ≤ 0), if_pos (by omega : -m ≤ 0)]
    linarith

private theorem layerWeight_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : MeasurePreserving (fun x : ℝ => -x) μ μ) : layerWeight μ 0 = 1 / 2 := by
  have h := symmetric_cdf hμ 0
  simp only [neg_zero] at h
  simp only [layerWeight, le_refl, if_true, Int.cast_zero, neg_zero]
  linarith

private theorem sum_secondDiff_range (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range m, (f (i + 2) - 2 * f (i + 1) + f i) =
      (f (m + 1) - f m) - (f 1 - f 0) := by
  let d : ℕ → ℝ := fun i => f (i + 1) - f i
  calc
    _ = ∑ i ∈ Finset.range m, (d (i + 1) - d i) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [d]
          ring
    _ = _ := Finset.sum_range_sub d m

private noncomputable def gridCenter {n : ℕ} (k : ℕ) (z : Fin n → ℤ) : Point n :=
  (k : ℝ)⁻¹ • latticePoint z

private noncomputable def meshRadius (k : ℕ) : ℝ := (2 * (k : ℝ))⁻¹

private noncomputable def gridCube {n : ℕ} (k : ℕ) (z : Fin n → ℤ) : Set (Point n) :=
  Icc (gridCenter k z - fun _ => meshRadius k) (gridCenter k z + fun _ => meshRadius k)

private noncomputable def gridTile {n : ℕ} (k : ℕ) (z : Fin n → ℤ) : Set (Point n) :=
  univ.pi (fun i =>
    Ico (gridCenter k z i - meshRadius k) (gridCenter k z i + meshRadius k))

private theorem gridTile_measurable {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    MeasurableSet (gridTile k z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem gridTile_ae_eq {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    gridTile k z =ᵐ[(volume : Measure (Point n))] gridCube k z :=
  Measure.univ_pi_Ico_ae_eq_Icc

private theorem meshRadius_eq {k : ℕ} (hk : k ≠ 0) :
    meshRadius k = (1 / 2 : ℝ) / (k : ℝ) := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  unfold meshRadius
  field_simp

private theorem gridCenter_coord {n k : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    gridCenter k z i = (z i : ℝ) / (k : ℝ) := by
  simp [gridCenter, latticePoint, div_eq_mul_inv, mul_comm]

private theorem mem_gridTile_iff_floor {n k : ℕ} (hk : k ≠ 0) {z : Fin n → ℤ}
    {x : Point n} : x ∈ gridTile k z ↔ ∀ i, z i = ⌊(k : ℝ) * x i + 1 / 2⌋ := by
  have hpos : 0 < (k : ℝ) := by positivity
  simp only [gridTile, mem_univ_pi, mem_Ico, gridCenter_coord, meshRadius_eq hk,
    ← sub_div, ← add_div, div_le_iff₀ hpos, lt_div_iff₀ hpos]
  constructor
  · intro hx i
    apply Int.floor_eq_iff.mpr
      (show (z i : ℝ) ≤ (k : ℝ) * x i + 1 / 2 ∧
        (k : ℝ) * x i + 1 / 2 < (z i : ℝ) + 1 by
          constructor <;> linarith [(hx i).1, (hx i).2])
      |>.symm
  · intro hx i
    have hi := Int.floor_eq_iff.mp (hx i).symm
    constructor <;> linarith [hi.1, hi.2]

private theorem gridTile_pairwise {n k : ℕ} (hk : k ≠ 0) :
    Pairwise (fun z w : Fin n → ℤ => Disjoint (gridTile k z) (gridTile k w)) := by
  intro z w hzw
  refine Set.disjoint_left.mpr fun x hx hy => hzw (funext fun i => ?_)
  exact ((mem_gridTile_iff_floor hk).mp hx i).trans (((mem_gridTile_iff_floor hk).mp hy i).symm)

private theorem iUnion_gridTile {n k : ℕ} (hk : k ≠ 0) :
    (⋃ z : Fin n → ℤ, gridTile k z) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => ⌊(k : ℝ) * x i + 1 / 2⌋, ?_⟩
  exact (mem_gridTile_iff_floor hk).2 fun _ => rfl

private theorem gridCube_volume {n k : ℕ} (hk : k ≠ 0) (z : Fin n → ℤ) :
    (volume : Measure (Point n)).real (gridCube k z) = ((k : ℝ) ^ n)⁻¹ := by
  have hr : 0 ≤ meshRadius k := by unfold meshRadius; positivity
  rw [gridCube, centered_cube_volume _ hr, meshRadius_eq hk]
  have h : 2 * ((1 / 2 : ℝ) / (k : ℝ)) = (k : ℝ)⁻¹ := by ring
  rw [h, inv_pow]

private theorem gridCenter_injective {n k : ℕ} (hk : k ≠ 0) :
    Function.Injective (gridCenter (n := n) k) := by
  intro z w hzw
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  funext i
  have hi := congrFun hzw i
  rw [gridCenter_coord, gridCenter_coord, div_left_inj' h] at hi
  exact_mod_cast hi

private def integerNormal {n : ℕ} (a : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun z := ∑ i, a i * z i
  map_zero' := by simp
  map_add' z w := by simp [mul_add, Finset.sum_add_distrib]

private def realNormal {n : ℕ} (a : Fin n → ℤ) : Point n →ₗ[ℝ] ℝ where
  toFun := normalEval a
  map_add' x y := by simp [normalEval, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [normalEval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem realNormal_latticePoint {n : ℕ} (a z : Fin n → ℤ) :
    realNormal a (latticePoint z) = (integerNormal a z : ℝ) := by
  change normalEval a (latticePoint z) = ((∑ i, a i * z i : ℤ) : ℝ)
  simp [normalEval, latticePoint]

private theorem realNormal_gridCenter {n k : ℕ} (a z : Fin n → ℤ) :
    realNormal a (gridCenter k z) = (integerNormal a z : ℝ) / (k : ℝ) := by
  simp [gridCenter, realNormal_latticePoint, div_eq_mul_inv, mul_comm]

private theorem realNormal_surjective {n : ℕ} {a v : Fin n → ℤ}
    (hv : integerNormal a v = 1) : Function.Surjective (realNormal a) := by
  intro t
  refine ⟨t • latticePoint v, ?_⟩
  simp [realNormal_latticePoint, hv]

private theorem normal_level_null {n : ℕ} {a v : Fin n → ℤ}
    (hv : integerNormal a v = 1) (s : ℝ) :
    (volume : Measure (Point n)) ((realNormal a) ⁻¹' {s}) = 0 := by
  have hm := (realNormal a).continuous_of_finiteDimensional.measurable
  obtain ⟨c, -, hc⟩ := (realNormal a).exists_map_addHaar_eq_smul_addHaar
    volume volume (realNormal_surjective hv)
  rw [← Measure.map_apply hm (measurableSet_singleton s), hc]
  simp

private noncomputable def unitCube {n : ℕ} : Set (Point n) :=
  Icc (fun _ => -(1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))

private noncomputable def unitCubeMeasure (n : ℕ) : Measure (Point n) :=
  volume.restrict unitCube

private noncomputable def normalDistribution {n : ℕ} (a : Fin n → ℤ) : Measure ℝ :=
  (unitCubeMeasure n).map (realNormal a)

private theorem unitCubeMeasure_prob (n : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure n) := by
  apply isProbabilityMeasure_iff_real.mpr
  simp only [unitCubeMeasure, measureReal_def, Measure.restrict_apply_univ, unitCube]
  rw [Real.volume_Icc_pi_toReal (by intro i; norm_num)]
  norm_num

private theorem unitCubeMeasure_neg (n : ℕ) :
    MeasurePreserving (fun x : Point n => -x) (unitCubeMeasure n) (unitCubeMeasure n) := by
  have hp : (fun x : Point n => -x) ⁻¹' unitCube = unitCube := by
    ext x
    change ((∀ i, -(1 / 2 : ℝ) ≤ -x i) ∧ (∀ i, -x i ≤ (1 / 2 : ℝ))) ↔
      ((∀ i, -(1 / 2 : ℝ) ≤ x i) ∧ (∀ i, x i ≤ (1 / 2 : ℝ)))
    simp [neg_le, and_comm]
  refine ⟨measurable_neg, ?_⟩
  unfold unitCubeMeasure
  conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure (Point n)),
    Measure.restrict_map measurable_neg (by exact measurableSet_Icc), hp]

private theorem normalDistribution_prob {n : ℕ} (a : Fin n → ℤ) :
    IsProbabilityMeasure (normalDistribution a) := by
  have := unitCubeMeasure_prob n
  exact Measure.isProbabilityMeasure_map
    (realNormal a).continuous_of_finiteDimensional.measurable.aemeasurable

private theorem normalDistribution_nullSingleton {n : ℕ} {a v : Fin n → ℤ}
    (hv : integerNormal a v = 1) : NullSingletonClass (normalDistribution a) := by
  constructor
  intro s
  rw [normalDistribution, Measure.map_apply
    (realNormal a).continuous_of_finiteDimensional.measurable (measurableSet_singleton s)]
  have hle : unitCubeMeasure n ≤ (volume : Measure (Point n)) :=
    Measure.restrict_le_self
  exact le_antisymm ((hle _).trans_eq (normal_level_null hv s)) zero_le

private theorem normalDistribution_neg {n : ℕ} (a : Fin n → ℤ) :
    MeasurePreserving (fun x : ℝ => -x) (normalDistribution a) (normalDistribution a) := by
  have hlin := (realNormal a).continuous_of_finiteDimensional.measurable
  refine ⟨measurable_neg, ?_⟩
  have hcomp : (fun x : ℝ => -x) ∘ realNormal a =
      realNormal a ∘ (fun x : Point n => -x) := by
    funext x
    simp
  rw [normalDistribution, Measure.map_map measurable_neg hlin, hcomp,
    ← Measure.map_map hlin measurable_neg, (unitCubeMeasure_neg n).map_eq]

private theorem integerNormal_layer_shift {n : ℕ} {a v : Fin n → ℤ}
    (hv : integerNormal a v = 1) (z : Fin n → ℤ) (m : ℤ) :
    integerNormal a (z + m • v) = integerNormal a z + m := by
  rw [map_add, map_zsmul, hv]
  simp

private noncomputable def gridZoom {n : ℕ} (k : ℕ) (z : Fin n → ℤ) (x : Point n) :
    Point n := (k : ℝ) • (x - gridCenter k z)

private theorem gridZoom_preimage_unitCube {n k : ℕ} (hk : k ≠ 0) (z : Fin n → ℤ) :
    gridZoom k z ⁻¹' unitCube = gridCube k z := by
  have hpos : 0 < (k : ℝ) := by positivity
  ext x
  change ((∀ i, -(1 / 2 : ℝ) ≤ (k : ℝ) * (x i - gridCenter k z i)) ∧
    (∀ i, (k : ℝ) * (x i - gridCenter k z i) ≤ (1 / 2 : ℝ))) ↔
    ((∀ i, gridCenter k z i - meshRadius k ≤ x i) ∧
      (∀ i, x i ≤ gridCenter k z i + meshRadius k))
  simp only [meshRadius_eq hk, mul_comm (k : ℝ)]
  have hneg : (-(1 / 2 : ℝ)) / (k : ℝ) = -(1 / 2 / (k : ℝ)) := neg_div _ _
  constructor
  · intro h
    exact ⟨fun i => by
      have hi := (div_le_iff₀ hpos).mpr (h.1 i)
      rw [hneg] at hi
      linarith,
      fun i => by linarith [(le_div_iff₀ hpos).mpr (h.2 i)]⟩
  · intro h
    exact ⟨fun i => (div_le_iff₀ hpos).mp (by rw [hneg]; linarith [h.1 i]),
      fun i => (le_div_iff₀ hpos).mp (by linarith [h.2 i])⟩

private theorem gridZoom_measurable {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    Measurable (gridZoom k z) :=
  (continuous_id.sub continuous_const).const_smul (k : ℝ) |>.measurable

private theorem gridZoom_map {n k : ℕ} (hk : k ≠ 0) (z : Fin n → ℤ) :
    (volume : Measure (Point n)).map (gridZoom k z) =
      ENNReal.ofReal (((k : ℝ) ^ n)⁻¹) • volume := by
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  change volume.map ((fun x : Point n => (k : ℝ) • x) ∘
    (fun x => x - gridCenter k z)) = _
  have ht : MeasurePreserving (fun x : Point n => x - gridCenter k z) volume volume := by
    simpa only [sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure (Point n)) (-gridCenter k z)
  rw [← Measure.map_map (measurable_const_smul (k : ℝ)) ht.measurable, ht.map_eq,
    Measure.map_addHaar_smul _ hkn, Module.finrank_pi, Fintype.card_fin,
    abs_of_nonneg (by positivity)]

private theorem gridCube_halfspace_measure {n k : ℕ} (hk : k ≠ 0) (a z : Fin n → ℤ)
    (b : ℤ) :
    ((k : ℝ) ^ n) * (volume : Measure (Point n)).real
      (gridCube k z ∩ {x | realNormal a x ≤ (b : ℝ)}) =
      (normalDistribution a).real (Iic (-((integerNormal a z - (k : ℤ) * b : ℤ) : ℝ))) := by
  have hpos : 0 < (k : ℝ) := by positivity
  let t : ℝ := -((integerNormal a z - (k : ℤ) * b : ℤ) : ℝ)
  change _ = (normalDistribution a).real (Iic t)
  have hlin := (realNormal a).continuous_of_finiteDimensional.measurable
  have hpre : gridZoom k z ⁻¹' (realNormal a ⁻¹' Iic t) =
      {x | realNormal a x ≤ (b : ℝ)} := by
    ext x
    change realNormal a ((k : ℝ) • (x - gridCenter k z)) ≤ t ↔ _
    rw [map_smul, map_sub, realNormal_gridCenter]
    change (k : ℝ) * (realNormal a x - (integerNormal a z : ℝ) / (k : ℝ)) ≤ t ↔
      realNormal a x ≤ (b : ℝ)
    have ht : t = (k : ℝ) * (b : ℝ) - (integerNormal a z : ℝ) := by push_cast [t]; ring
    rw [ht, mul_sub, mul_comm (k : ℝ) (_ / _), div_mul_cancel₀ _ hpos.ne',
      sub_le_sub_iff_right, mul_le_mul_iff_right₀ hpos]
  have hmass := congrArg (fun μ : Measure (Point n) =>
    μ (unitCube ∩ realNormal a ⁻¹' Iic t)) (gridZoom_map hk z)
  have hunit : MeasurableSet (unitCube (n := n)) := measurableSet_Icc
  rw [Measure.map_apply (gridZoom_measurable k z) (hunit.inter (hlin measurableSet_Iic)), preimage_inter,
    gridZoom_preimage_unitCube hk, hpre, Measure.smul_apply] at hmass
  simp only [smul_eq_mul] at hmass
  simp only [normalDistribution, measureReal_def]
  rw [Measure.map_apply hlin measurableSet_Iic,
    unitCubeMeasure, Measure.restrict_apply (hlin measurableSet_Iic),
    inter_comm (realNormal a ⁻¹' Iic t) unitCube,
    hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), one_mul]

private noncomputable def boundaryCellWeight {n : ℕ} (P : Set (Point n))
    (k : ℕ) (z : Fin n → ℤ) : ℝ :=
  P.indicator (fun _ => 1) (gridCenter k z) -
    (k : ℝ) ^ n * (volume : Measure (Point n)).real (gridCube k z ∩ P)

private theorem boundaryCellWeight_halfspace {n k : ℕ} (hk : k ≠ 0)
    (a z : Fin n → ℤ) (b : ℤ) :
    boundaryCellWeight {x | realNormal a x ≤ (b : ℝ)} k z =
      layerWeight (normalDistribution a) (integerNormal a z - (k : ℤ) * b) := by
  have hpos : 0 < (k : ℝ) := by positivity
  have hmem : gridCenter k z ∈ {x | realNormal a x ≤ (b : ℝ)} ↔
      integerNormal a z - (k : ℤ) * b ≤ 0 := by
    change realNormal a (gridCenter k z) ≤ (b : ℝ) ↔ _
    rw [realNormal_gridCenter, div_le_iff₀ hpos, sub_nonpos, mul_comm (b : ℝ)]
    exact_mod_cast Iff.rfl
  unfold boundaryCellWeight layerWeight
  rw [gridCube_halfspace_measure hk a z b]
  simp only [indicator, hmem]

private theorem sum_layerWeight_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : MeasurePreserving (fun x : ℝ => -x) μ μ)
    (M : ℕ) : ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), layerWeight μ m = 1 / 2 := by
  let s := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have h0 : (0 : ℤ) ∈ s := by simp [s]
  have hmem : ∀ m ∈ s.erase 0, -m ∈ s.erase 0 := by
    intro m hm
    have hne := (Finset.mem_erase.mp hm).1
    have hb := Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr (by omega)⟩
  have hsum : ∑ m ∈ s.erase 0, layerWeight μ m = 0 := by
    refine Finset.sum_involution (fun m _ => -m) ?_ ?_ hmem (by simp)
    · intro m hm
      rw [layerWeight_neg hμ (Finset.mem_erase.mp hm).1, add_neg_cancel]
    · intro m hm _
      have h := (Finset.mem_erase.mp hm).1
      omega
  change ∑ m ∈ s, layerWeight μ m = _
  rw [← Finset.sum_erase_add s _ h0, hsum, zero_add, layerWeight_zero hμ]

private theorem gridCube_integral_partition {n k : ℕ} (hk : k ≠ 0) {P : Set (Point n)}
    {f : Point n → ℝ} (hP : MeasurableSet P) (hf : IntegrableOn f P) :
    (∫ x in P, f x) = ∑' z : Fin n → ℤ, ∫ x in gridCube k z ∩ P, f x := by
  have hunion : (⋃ z : Fin n → ℤ, gridTile k z ∩ P) = P := by
    simp only [← iUnion_inter, iUnion_gridTile hk, univ_inter]
  have hmeas : ∀ z : Fin n → ℤ, MeasurableSet (gridTile k z ∩ P) :=
    fun z => (gridTile_measurable k z).inter hP
  have hdisj : Pairwise (fun z w : Fin n → ℤ =>
      Disjoint (gridTile k z ∩ P) (gridTile k w ∩ P)) :=
    fun _ _ h => (gridTile_pairwise hk h).mono inter_subset_left inter_subset_left
  have hfi : IntegrableOn f (⋃ z : Fin n → ℤ, gridTile k z ∩ P) := by
    rw [hunion]
    exact hf
  calc
    _ = ∫ x in ⋃ z : Fin n → ℤ, gridTile k z ∩ P, f x :=
      congrArg (fun s => ∫ x in s, f x) hunion.symm
    _ = ∑' z : Fin n → ℤ, ∫ x in gridTile k z ∩ P, f x :=
      integral_iUnion hmeas hdisj hfi
    _ = _ := by
      congr 1
      funext z
      exact setIntegral_congr_set
        (ae_eq_set_inter (gridTile_ae_eq k z) (Filter.EventuallyEq.rfl))

private theorem gridCenter_mem_gridCube {n : ℕ} (k : ℕ) (z : Fin n → ℤ) :
    gridCenter k z ∈ gridCube k z := by
  have hr : 0 ≤ meshRadius k := by unfold meshRadius; positivity
  exact ⟨fun i => sub_le_self _ hr, fun i => le_add_of_nonneg_right hr⟩

private theorem gridCube_dist_le {n k : ℕ} {z : Fin n → ℤ} {x : Point n}
    (hx : x ∈ gridCube k z) : dist x (gridCenter k z) ≤ meshRadius k := by
  have hr : 0 ≤ meshRadius k := by unfold meshRadius; positivity
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  intro i
  have hlo : gridCenter k z i - meshRadius k ≤ x i := hx.1 i
  have hhi : x i ≤ gridCenter k z i + meshRadius k := hx.2 i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem realNormal_gridCube_le {n k : ℕ} (a : Fin n → ℤ)
    {z : Fin n → ℤ} {x : Point n} (hx : x ∈ gridCube k z) :
    |realNormal a x - realNormal a (gridCenter k z)| ≤
      (∑ i, |(a i : ℝ)|) * meshRadius k := by
  rw [← map_sub]
  change |∑ i, (a i : ℝ) * (x i - gridCenter k z i)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_le]
  have hlo : gridCenter k z i - meshRadius k ≤ x i := hx.1 i
  have hhi : x i ≤ gridCenter k z i + meshRadius k := hx.2 i
  constructor <;> linarith

private theorem gridCube_meets_hyperplane_layer_bound {n k : ℕ} (hk : k ≠ 0)
    (a : Fin n → ℤ) (b : ℤ) {z : Fin n → ℤ}
    (hx : (gridCube k z ∩ supportingHyperplane a b).Nonempty) :
    |((integerNormal a z - (k : ℤ) * b : ℤ) : ℝ)| ≤ (∑ i, |(a i : ℝ)|) / 2 := by
  obtain ⟨x, hx, hxb⟩ := hx
  change realNormal a x = _ at hxb
  have h := realNormal_gridCube_le a hx
  rw [hxb, realNormal_gridCenter, abs_sub_comm, meshRadius_eq hk] at h
  have hkpos : 0 < (k : ℝ) := by positivity
  rw [← mul_div_assoc] at h
  rw [← mul_div_cancel_right₀ (b : ℝ) hkpos.ne', ← sub_div, abs_div,
    abs_of_pos hkpos, div_le_div_iff_of_pos_right hkpos] at h
  push_cast
  simpa [div_eq_mul_inv, mul_comm (b : ℝ) (k : ℝ)] using h

private theorem gridCube_normal_scaled_le {n k : ℕ} (hk : k ≠ 0)
    (a : Fin n → ℤ) {z : Fin n → ℤ} {x : Point n} (hx : x ∈ gridCube k z) :
    |(k : ℝ) * realNormal a x - (integerNormal a z : ℝ)| ≤ (∑ i, |(a i : ℝ)|) / 2 := by
  have hkpos : 0 < (k : ℝ) := by positivity
  have h := realNormal_gridCube_le a hx
  rw [realNormal_gridCenter, meshRadius_eq hk, ← mul_div_assoc] at h
  have h' := mul_le_mul_of_nonneg_right h hkpos.le
  rw [div_mul_cancel₀ _ hkpos.ne', ← abs_of_pos hkpos, ← abs_mul, abs_of_pos hkpos, sub_mul,
    div_mul_cancel₀ _ hkpos.ne', mul_comm (realNormal a x)] at h'
  simpa only [mul_one_div] using h'

private theorem gridCube_subset_halfspace_of_layer_le {n k : ℕ} (hk : k ≠ 0)
    (a : Fin n → ℤ) (b : ℤ) (z : Fin n → ℤ)
    (h : (integerNormal a z : ℝ) - (k : ℝ) * (b : ℝ) ≤ -(∑ i, |(a i : ℝ)|) / 2) :
    gridCube k z ⊆ {x | realNormal a x ≤ (b : ℝ)} := by
  intro x hx
  have hkpos : 0 < (k : ℝ) := by positivity
  change realNormal a x ≤ (b : ℝ)
  apply (mul_le_mul_iff_right₀ hkpos).mp
  have hu := (abs_le.mp (gridCube_normal_scaled_le hk a hx)).2
  linarith

private theorem gridCube_inter_halfspace_eq_empty_of_layer_lt {n k : ℕ} (hk : k ≠ 0)
    (a : Fin n → ℤ) (b : ℤ) (z : Fin n → ℤ)
    (h : (∑ i, |(a i : ℝ)|) / 2 < (integerNormal a z : ℝ) - (k : ℝ) * (b : ℝ)) :
    gridCube k z ∩ {x | realNormal a x ≤ (b : ℝ)} = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x, hx, hxb⟩
  have hkpos : 0 < (k : ℝ) := by positivity
  have hl := (abs_le.mp (gridCube_normal_scaled_le hk a hx)).1
  have hxb' : (k : ℝ) * realNormal a x ≤ (k : ℝ) * (b : ℝ) :=
    mul_le_mul_of_nonneg_left hxb hkpos.le
  linarith

private theorem exists_gridCube_box {n : ℕ} {P : Set (Point n)} (hP : IsCompact P) :
    ∃ M : ℤ, 0 < M ∧ ∀ k : ℕ, k ≠ 0 → ∀ z : Fin n → ℤ,
      (gridCube k z ∩ P).Nonempty →
      z ∈ Finset.Icc (fun _ => -(k : ℤ) * M) (fun _ => (k : ℤ) * M) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point n)).mp hP.isBounded
  let M := ⌈max R 0 + 1⌉
  have hRM : max R 0 + 1 ≤ (M : ℝ) := Int.le_ceil _
  refine ⟨M, by exact_mod_cast (show 0 < (M : ℝ) by linarith [le_max_right R 0]),
    ?_⟩
  intro k hk z hz
  obtain ⟨x, hx, hxP⟩ := hz
  have hpos : 0 < (k : ℝ) := by positivity
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hkr : meshRadius k ≤ 1 := by
    rw [meshRadius_eq hk, div_le_iff₀ hpos]
    linarith
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxP
  apply Finset.mem_Icc.mpr
  constructor <;> intro i
  · have hxi : -R ≤ x i := (abs_le.mp ((norm_le_pi_norm x i).trans hxR)).1
    have hi : x i ≤ gridCenter k z i + meshRadius k := hx.2 i
    have hc : -(M : ℝ) ≤ gridCenter k z i := by linarith [le_max_left R 0]
    rw [gridCenter_coord, le_div_iff₀ hpos, mul_comm] at hc
    have hi' : (k : ℤ) * (-M) ≤ z i := by exact_mod_cast hc
    simpa only [mul_neg, neg_mul] using hi'
  · have hxi : x i ≤ R := (abs_le.mp ((norm_le_pi_norm x i).trans hxR)).2
    have hi : gridCenter k z i - meshRadius k ≤ x i := hx.1 i
    have hc : gridCenter k z i ≤ (M : ℝ) := by linarith [le_max_left R 0]
    rw [gridCenter_coord, div_le_iff₀ hpos, mul_comm] at hc
    exact_mod_cast hc

private noncomputable def cellIntegralError {n : ℕ} (P : Set (Point n))
    (k : ℕ) (f : Point n → ℝ) (z : Fin n → ℤ) : ℝ :=
  (k : ℝ) ^ n * ∫ x in gridCube k z ∩ P, (f (gridCenter k z) - f x)

private theorem gridPoints_finsum_preimage {n k : ℕ} (hk : k ≠ 0)
    (P : Set (Point n)) (f : Point n → ℝ) :
    (∑ᶠ x : gridPoints P k, f x) =
      ∑ᶠ z, (gridCenter k ⁻¹' P).indicator (f ∘ gridCenter k) z := by
  let S := gridCenter k ⁻¹' P
  let g : S → gridPoints P k := fun z => ⟨gridCenter k z, z.2, mem_range_self _⟩
  have hg : Function.Bijective g := by
    constructor
    · intro z w hzw
      exact Subtype.ext (gridCenter_injective hk (congrArg Subtype.val hzw))
    · rintro ⟨x, hx, z, rfl⟩
      exact ⟨⟨z, hx⟩, rfl⟩
  rw [← finsum_comp g hg]
  change (∑ᶠ z : S, (f ∘ gridCenter k) z) = ∑ᶠ z, S.indicator (f ∘ gridCenter k) z
  rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def]

private theorem grid_discrepancy_decomposition {n k : ℕ} (hk : k ≠ 0)
    {P : Set (Point n)} (hP : IsCompact P) {f : Point n → ℝ} (hf : ContinuousOn f P)
    (s : Finset (Fin n → ℤ)) (hs : ∀ z, (gridCube k z ∩ P).Nonempty → z ∈ s) :
    (∑ᶠ x : gridPoints P k, f x) - (∫ x in P, f x) * (k : ℝ) ^ n =
      (∑ z ∈ s, boundaryCellWeight P k z * f (gridCenter k z)) +
        ∑ z ∈ s, cellIntegralError P k f z := by
  classical
  have hgi : IntegrableOn f P := hf.integrableOn_compact hP
  have hsum : ∫ x in P, f x = ∑ z ∈ s, ∫ x in gridCube k z ∩ P, f x := by
    rw [gridCube_integral_partition hk hP.measurableSet hgi]
    exact tsum_eq_sum fun z hz => by
      rw [show gridCube k z ∩ P = ∅ from not_nonempty_iff_eq_empty.mp (mt (hs z) hz),
        setIntegral_empty]
  have hcenter : ∀ z, gridCenter k z ∈ P → z ∈ s := fun z hz =>
    hs z ⟨gridCenter k z, gridCenter_mem_gridCube k z, hz⟩
  rw [gridPoints_finsum_preimage hk, finsum_eq_sum_of_support_subset _ (s := s) (by
    intro z hz
    by_contra hzs
    exact hz (indicator_of_notMem (mt (hcenter z) hzs) _)), hsum,
    Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have hconst : IntegrableOn (fun _ => f (gridCenter k z)) (gridCube k z ∩ P) :=
    integrableOn_const (ne_top_of_le_ne_top hP.measure_ne_top (measure_mono inter_subset_right))
  have hs_i : IntegrableOn f (gridCube k z ∩ P) := hgi.mono_set inter_subset_right
  have hInd : (gridCenter k ⁻¹' P).indicator (f ∘ gridCenter k) z =
      P.indicator (fun _ => (1 : ℝ)) (gridCenter k z) * f (gridCenter k z) := by
    by_cases hp : gridCenter k z ∈ P
    · have hp' : z ∈ gridCenter k ⁻¹' P := hp
      simp [indicator_of_mem hp, indicator_of_mem hp']
    · have hp' : z ∉ gridCenter k ⁻¹' P := hp
      simp [indicator_of_notMem hp, indicator_of_notMem hp']
  rw [hInd, boundaryCellWeight, cellIntegralError, integral_sub hconst hs_i, setIntegral_const,
    smul_eq_mul]
  ring

private theorem normal_slab_card_le {n : ℕ} {a : Fin n → ℤ} {j : Fin n} (hj : a j ≠ 0)
    (s : Finset (Fin n → ℤ)) (l u : ℤ) (layers : Finset ℤ)
    (hs : ∀ z ∈ s, (∀ i, z i ∈ Finset.Icc l u) ∧ integerNormal a z ∈ layers) :
    s.card ≤ (Finset.Icc l u).card ^ (n - 1) * layers.card := by
  classical
  let box := Fintype.piFinset (fun _ : {i : Fin n // i ≠ j} => Finset.Icc l u)
  have hc : Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin n => i = j)]
    simp
  have hbox : box.card = (Finset.Icc l u).card ^ (n - 1) := by
    simp [box, Fintype.card_piFinset, hc]
  rw [← hbox, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun z => (fun i : {i : Fin n // i ≠ j} => z i.1, integerNormal a z)) ?_ ?_
  · intro z hz
    have h := hs z hz
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => h.1 i, h.2⟩
  · intro z _ w _ h
    have hnormal := congrArg Prod.snd h
    have hcoords : ∀ i : Fin n, i ≠ j → z i = w i := fun i hi =>
      congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    have hsum : (∑ i ∈ Finset.univ.erase j, a i * z i) =
        ∑ i ∈ Finset.univ.erase j, a i * w i := by
      exact Finset.sum_congr rfl fun i hi => by rw [hcoords i (Finset.mem_erase.mp hi).1]
    change (∑ i, a i * z i) = ∑ i, a i * w i at hnormal
    rw [← Finset.sum_erase_add _ (fun i => a i * z i) (Finset.mem_univ j),
      ← Finset.sum_erase_add _ (fun i => a i * w i) (Finset.mem_univ j), hsum] at hnormal
    funext i
    by_cases hi : i = j
    · subst i
      exact mul_left_cancel₀ hj (add_left_cancel hnormal)
    · exact hcoords i hi

private theorem boundaryIntegral_zero_dim (P : Set (Point 0)) (f : Point 0 → ℝ) :
    boundaryIntegral P f = 0 := by
  have : IsEmpty {ab : (Fin 0 → ℤ) × ℤ // IsFacetEquation P ab.1 ab.2} :=
    ⟨fun ab => by
      obtain ⟨z, hz⟩ := ab.property.1
      simp at hz⟩
  exact finsum_of_isEmpty _

private theorem discrepancy_zero_dim (P : Set (Point 0)) (hP : P.Nonempty)
    (f : Point 0 → ℝ) (k : ℕ) :
    (∑ᶠ x : gridPoints P k, f x) - (∫ x in P, f x) * (k : ℝ) ^ (0 : ℕ) -
      (1 / 2 : ℝ) * boundaryIntegral P f * (k : ℝ) ^ ((0 : ℤ) - 1) = 0 := by
  have hgrid : (gridPoints P k).Nonempty :=
    ⟨gridCenter k 0, by rw [hP.eq_univ]; trivial, mem_range_self _⟩
  let : Unique (gridPoints P k) :=
    ⟨⟨hgrid.some, hgrid.some_mem⟩, fun _ => Subsingleton.elim _ _⟩
  have hu : (unitCube (n := 0)) = univ := by
    exact eq_univ_of_forall fun x => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hμ : (volume : Measure (Point 0)).real univ = 1 := by
    have h := (isProbabilityMeasure_iff_real.mp (unitCubeMeasure_prob 0))
    simpa [unitCubeMeasure, hu] using h
  have hi : (∫ x in P, f x) = f default := by
    rw [hP.eq_univ, setIntegral_univ, integral_unique, hμ, one_smul]
    exact congrArg f (Subsingleton.elim _ _)
  rw [finsum_unique, hi, boundaryIntegral_zero_dim]
  have hsame : ((default : gridPoints P k) : Point 0) = default := Subsingleton.elim _ _
  rw [hsame]
  simp

private theorem integerNormal_split {n : ℕ} (a z : Fin n → ℤ) (j : Fin n) :
    integerNormal a z = a j * z j + ∑ i : {i : Fin n // i ≠ j}, a i * z i :=
  Fintype.sum_eq_add_sum_subtype_ne (fun i => a i * z i) j

private theorem integerNormal_lift_iff {n : ℕ} {a : Fin n → ℤ} {j : Fin n} (hj : a j ≠ 0)
    (y : {i : Fin n // i ≠ j} → ℤ) (b : ℤ) :
    (∃! z : Fin n → ℤ, (∀ i : {i : Fin n // i ≠ j}, z i = y i) ∧ integerNormal a z = b) ↔
      a j ∣ b - ∑ i : {i : Fin n // i ≠ j}, a i * y i := by
  classical
  constructor
  · rintro ⟨z, ⟨hy, hz⟩, _⟩
    rw [integerNormal_split a z j] at hz
    simp only [hy] at hz
    exact ⟨z j, by linarith⟩
  · rintro ⟨x, hx⟩
    let z : Fin n → ℤ := fun i => if hi : i ≠ j then y ⟨i, hi⟩ else x
    have hcoords (i : {i : Fin n // i ≠ j}) : z i = y i := by simp [z, i.2]
    have hzj : z j = x := by simp [z]
    refine ⟨z, ⟨hcoords, ?_⟩, ?_⟩
    · rw [integerNormal_split a z j, hzj]
      simp only [hcoords]
      linarith
    · rintro w ⟨hw, hn⟩
      rw [integerNormal_split a w j] at hn
      simp only [hw] at hn
      funext i
      by_cases hi : i = j
      · subst i
        rw [hzj]
        exact mul_left_cancel₀ hj (by linarith)
      · exact (hw ⟨i, hi⟩).trans (hcoords ⟨i, hi⟩).symm

private theorem hyperplaneChart_gridCenter {n k : ℕ} (hk : k ≠ 0)
    {a z : Fin n → ℤ} {j : Fin n} (hj : a j ≠ 0) {b : ℤ}
    (hz : integerNormal a z = (k : ℤ) * b) :
    hyperplaneChart a b j (fun i => (z i : ℝ) / (k : ℝ)) = gridCenter k z := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hjr : (a j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hnormal : normalEval a (gridCenter k z) = (b : ℝ) := by
    change realNormal a (gridCenter k z) = _
    rw [realNormal_gridCenter, hz, Int.cast_mul, Int.cast_natCast,
      mul_comm, mul_div_cancel_right₀ _ hkr]
  unfold normalEval at hnormal
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at hnormal
  simp only [gridCenter_coord] at hnormal
  funext i
  rw [hyperplaneChart, gridCenter_coord]
  by_cases hi : i = j
  · subst i
    rw [dif_neg (not_not_intro rfl), div_eq_iff hjr]
    linarith
  · rw [dif_pos hi]

private def residueNormal {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    ({i : Fin n // i ≠ j} → ZMod (a j).natAbs) →+ ZMod (a j).natAbs where
  toFun y := ∑ i : {i : Fin n // i ≠ j}, (a i : ZMod (a j).natAbs) * y i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

private theorem residueNormal_surjective {n : ℕ} {a v : Fin n → ℤ}
    (hv : integerNormal a v = 1) (j : Fin n) : Function.Surjective (residueNormal a j) := by
  let p : ℕ := (a j).natAbs
  have hj0 : (a j : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  have hv' := congrArg (fun x : ℤ => (x : ZMod p)) ((integerNormal_split a v j).symm.trans hv)
  push_cast at hv'
  rw [hj0, zero_mul, zero_add] at hv'
  intro c
  refine ⟨fun i => (v i : ZMod p) * c, ?_⟩
  change (∑ i : {i : Fin n // i ≠ j}, (a i : ZMod p) * ((v i : ZMod p) * c)) = c
  simp only [← mul_assoc, ← Finset.sum_mul, hv', one_mul]

private theorem card_fiber_mul {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (d : H) :
    Fintype.card H * Fintype.card {x // f x = d} = Fintype.card G := by
  classical
  have he (c : H) : {x // f x = d} ≃ {x // f x = c} := by
    let r := (hf (-d + c)).choose
    have hr : f r = -d + c := (hf (-d + c)).choose_spec
    exact
      { toFun := fun x => ⟨x.1 + r, by simp [x.2, hr, ← add_assoc]⟩
        invFun := fun x => ⟨x.1 - r, by simp [x.2, hr, sub_eq_add_neg, ← add_assoc]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun x => Subtype.ext (by simp) }
  calc
    _ = ∑ c : H, Fintype.card {x // f x = c} := by
      have hc : ∀ c : H, Fintype.card {x // f x = d} = Fintype.card {x // f x = c} :=
        fun c => Fintype.card_congr (he c)
      simp [← hc, Finset.sum_const, Finset.card_univ]
    _ = _ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

private theorem residueNormal_card {n : ℕ} {a v : Fin n → ℤ}
    (hv : integerNormal a v = 1) {j : Fin n} (hj : a j ≠ 0)
    (d : ZMod (a j).natAbs) :
    letI : NeZero (a j).natAbs := ⟨Int.natAbs_ne_zero.mpr hj⟩
    (a j).natAbs * Fintype.card {y // residueNormal a j y = d} = (a j).natAbs ^ (n - 1) := by
  classical
  let : NeZero (a j).natAbs := ⟨Int.natAbs_ne_zero.mpr hj⟩
  have hc : Fintype.card {i : Fin n // i ≠ j} = n - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin n => i = j)]
    simp
  simpa only [ZMod.card, Fintype.card_fun, hc] using
    card_fiber_mul (residueNormal a j) (residueNormal_surjective hv j) d

private theorem realNormal_lt_of_mem_interior {n : ℕ} {a v : Fin n → ℤ}
    (hv : integerNormal a v = 1) {P : Set (Point n)} {b : ℝ}
    (hb : ∀ x ∈ P, realNormal a x ≤ b) {x : Point n} (hx : x ∈ interior P) :
    realNormal a x < b := by
  have ho : IsOpen (realNormal a '' interior P) :=
    (realNormal a).isOpenMap_of_finiteDimensional (realNormal_surjective hv)
    _ isOpen_interior
  have hs : realNormal a '' interior P ⊆ Iic b := by
    rintro _ ⟨y, hy, rfl⟩
    exact hb y (interior_subset hy)
  have hmem := (interior_maximal hs ho) (mem_image_of_mem (realNormal a) hx)
  rwa [interior_Iic] at hmem

private theorem integerNormal_single_mul {n : ℕ} (a : Fin n → ℤ) (i : Fin n) (c : ℤ) :
    integerNormal a (Pi.single i c) = a i * c := by
  change (∑ l, a l * (Pi.single i c : Fin n → ℤ) l) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [Pi.single_eq_of_ne hli]
  · simp

private theorem integerNormal_single {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    integerNormal a (Pi.single i 1) = a i := by
  rw [integerNormal_single_mul, mul_one]

private theorem two_normal_slabs_card_le {n : ℕ} (a a' : Fin n → ℤ)
    {j j' : Fin n} (hjj' : j ≠ j')
    (hdet : a j * a' j' - a j' * a' j ≠ 0)
    (s : Finset (Fin n → ℤ)) (l u : ℤ) (layers layers' : Finset ℤ)
    (hs : ∀ z ∈ s, (∀ i, z i ∈ Finset.Icc l u) ∧
      integerNormal a z ∈ layers ∧ integerNormal a' z ∈ layers') :
    s.card ≤ (Finset.Icc l u).card ^ (n - 2) * (layers.card * layers'.card) := by
  classical
  let box := Fintype.piFinset (fun _ : {i : Fin n // ¬(i = j ∨ i = j')} => Finset.Icc l u)
  have hc : Fintype.card {i : Fin n // ¬(i = j ∨ i = j')} = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne hjj', Fintype.card_fin]
  have hbox : box.card = (Finset.Icc l u).card ^ (n - 2) := by
    simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hc]
  rw [← hbox, ← Finset.card_product layers layers', ← Finset.card_product]
  let f (z : Fin n → ℤ) :=
    (fun i : {i : Fin n // ¬(i = j ∨ i = j')} => z i.1,
      (integerNormal a z, integerNormal a' z))
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro z hz
    have h := hs z hz
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => h.1 i,
      Finset.mem_product.mpr h.2⟩
  · intro z _ w _ h
    have hn : integerNormal a (z - w) = 0 := by
      exact (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg (fun p => p.2.1) h))
    have hn' : integerNormal a' (z - w) = 0 := by
      exact (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg (fun p => p.2.2) h))
    have hcoords (i : Fin n) (hi : ¬(i = j ∨ i = j')) : z i = w i :=
      congrFun (congrArg Prod.fst h) ⟨i, hi⟩
    have hsplit : z - w = Pi.single j (z j - w j) + Pi.single j' (z j' - w j') := by
      funext i
      rcases eq_or_ne i j with rfl | hi
      · simp [Pi.single_eq_of_ne hjj']
      rcases eq_or_ne i j' with rfl | hi'
      · simp [Pi.single_eq_of_ne hjj'.symm]
      · simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi', hcoords i (not_or.mpr ⟨hi, hi'⟩)]
    rw [hsplit, map_add, integerNormal_single_mul, integerNormal_single_mul] at hn hn'
    have hj : (a j * a' j' - a j' * a' j) * (z j - w j) = 0 := by
      linear_combination (a' j') * hn - (a j') * hn'
    have hj' : (a j * a' j' - a j' * a' j) * (z j' - w j') = 0 := by
      linear_combination (a j) * hn' - (a' j) * hn
    rw [(mul_eq_zero.mp hj).resolve_left hdet, (mul_eq_zero.mp hj').resolve_left hdet,
      Pi.single_zero, Pi.single_zero, add_zero] at hsplit
    exact sub_eq_zero.mp hsplit

private theorem facet_equation_unique {n : ℕ} {P : Set (Point n)} (hP : (interior P).Nonempty)
    {a a' : Fin n → ℤ} {b b' : ℤ}
    (ha : IsFacetEquation P a b) (ha' : IsFacetEquation P a' b')
    (heq : supportingHyperplane a b ⊆ supportingHyperplane a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨v, hv⟩ := ha.1
  obtain ⟨w, hw⟩ := ha'.1
  change integerNormal a v = 1 at hv
  change integerNormal a' w = 1 at hw
  let u := latticePoint v
  let x₀ := (b : ℝ) • u
  have hu : realNormal a u = 1 := by simp [u, realNormal_latticePoint, hv]
  have hx₀ : realNormal a x₀ = (b : ℝ) := by simp [x₀, hu]
  have hx₀' : realNormal a' x₀ = (b' : ℝ) :=
    show x₀ ∈ supportingHyperplane a' b' from heq hx₀
  have hker (x : Point n) (hx : realNormal a x = 0) : realNormal a' x = 0 := by
    have hy : realNormal a (x₀ + x) = (b : ℝ) := by simp [hx, hx₀]
    have hy' : realNormal a' (x₀ + x) = (b' : ℝ) :=
      show x₀ + x ∈ supportingHyperplane a' b' from heq hy
    rw [map_add, hx₀'] at hy'
    linarith
  let m := integerNormal a' v
  have hm (x : Point n) : realNormal a' x = (m : ℝ) * realNormal a x := by
    have hk : realNormal a (x - realNormal a x • u) = 0 := by
      simp [hu]
    have h := hker _ hk
    rw [map_sub, map_smul, smul_eq_mul, show realNormal a' u = (m : ℝ) from
      realNormal_latticePoint a' v, sub_eq_zero] at h
    simpa only [mul_comm] using h
  have hunit : m * integerNormal a w = 1 := by
    have h := hm (latticePoint w)
    rw [realNormal_latticePoint, realNormal_latticePoint, hw] at h
    exact_mod_cast h.symm
  obtain ⟨x, hx⟩ := hP
  have h₁ := realNormal_lt_of_mem_interior hv ha.2.1 hx
  have h₂ := realNormal_lt_of_mem_interior hw ha'.2.1 hx
  rw [hm, ← hx₀', hm, hx₀] at h₂
  have hp : 0 < (m : ℝ) := by
    by_contra! hn
    have hp := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr h₁.le)
    linarith only [h₂, hp]
  have h1 : m = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hunit with h | h
    · exact h.1
    · rw [h.1] at hp
      norm_num at hp
  have he (z : Fin n → ℤ) : integerNormal a' z = integerNormal a z := by
    have h := hm (latticePoint z)
    simp only [realNormal_latticePoint, h1, Int.cast_one, one_mul] at h
    exact_mod_cast h
  refine ⟨funext fun i => ?_, ?_⟩
  · simpa only [integerNormal_single] using (he (Pi.single i 1)).symm
  · rw [hm, hx₀, h1, Int.cast_one, one_mul] at hx₀'
    exact_mod_cast hx₀'

private theorem convexHull_inter_linear_level {n : ℕ} (S : Set (Point n))
    (L : Point n →ₗ[ℝ] ℝ) (b : ℝ) (hL : ∀ x ∈ S, L x ≤ b) :
    convexHull ℝ S ∩ (L ⁻¹' {b}) = convexHull ℝ (S ∩ L ⁻¹' {b}) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hxb⟩
    have hxb' : L x = b := hxb
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, w, z, hw₀, hw₁, hz, hcenter⟩ := hx
    have hsum : (∑ i ∈ t, w i * L (z i)) = b := by
      rw [← hcenter, Finset.centerMass, hw₁, inv_one, one_smul, map_sum] at hxb'
      simpa only [map_smul, smul_eq_mul] using hxb'
    have hzero : ∑ i ∈ t, w i * (b - L (z i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, hsum,
        sub_self]
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => mul_nonneg (hw₀ i hi) (sub_nonneg.mpr (hL _ (hz i hi))))).mp hzero
    let t' := t.filter fun i => w i ≠ 0
    have hweight : ∑ i ∈ t', w i = 1 := (Finset.sum_filter_ne_zero t).trans hw₁
    have hsum' : (∑ i ∈ t', w i • z i) = ∑ i ∈ t, w i • z i := by
      exact Finset.sum_filter_of_ne fun i _ hi hw => hi (by rw [hw, zero_smul])
    have hcenter' : t'.centerMass w z = x := by
      simpa only [Finset.centerMass, hweight, hsum', hw₁] using hcenter
    rw [← hcenter']
    apply Finset.centerMass_mem_convexHull t'
    · intro i hi
      exact hw₀ i (Finset.mem_filter.mp hi).1
    · rw [hweight]
      exact zero_lt_one
    · intro i hi
      obtain ⟨hit, hwi⟩ := Finset.mem_filter.mp hi
      exact ⟨hz i hit, (sub_eq_zero.mp ((mul_eq_zero.mp (hz0 i hit)).resolve_left hwi)).symm⟩
  · apply convexHull_min
    · exact inter_subset_inter (subset_convexHull ℝ S) Subset.rfl
    · exact (convex_convexHull ℝ S).inter ((convex_singleton b).is_linear_preimage L.isLinear)

private theorem finite_facet_equations {n : ℕ} {P : Set (Point n)} (hP : IsLatticePolytope P)
    (hPint : (interior P).Nonempty) :
    Finite {ab : (Fin n → ℤ) × ℤ // IsFacetEquation P ab.1 ab.2} := by
  obtain ⟨vs, rfl⟩ := hP
  let S := latticePoint '' (vs : Set (Fin n → ℤ))
  have hS : S.Finite := vs.finite_toSet.image latticePoint
  let T := {ab : (Fin n → ℤ) × ℤ // IsFacetEquation (convexHull ℝ S) ab.1 ab.2}
  let f : T → (𝒫 S : Set (Set (Point n))) := fun ab =>
    ⟨S ∩ supportingHyperplane ab.1.1 ab.1.2, inter_subset_left⟩
  have hF (ab : T) : facet (convexHull ℝ S) ab.1.1 ab.1.2 = convexHull ℝ (f ab).1 :=
    convexHull_inter_linear_level S (realNormal ab.1.1) ab.1.2
      (fun x hx => ab.property.2.1 x (subset_convexHull ℝ S hx))
  have : Finite (𝒫 S : Set (Set (Point n))) := hS.powerset.to_subtype
  apply Finite.of_injective f
  intro ab cd heq
  have hfaces := (hF ab).trans ((congrArg (fun s => convexHull ℝ s) (congrArg Subtype.val heq)).trans
    (hF cd).symm)
  have hplanes : supportingHyperplane ab.1.1 ab.1.2 = supportingHyperplane cd.1.1 cd.1.2 := by
    rw [← ab.property.2.2, ← cd.property.2.2, hfaces]
  obtain ⟨ha, hb⟩ := facet_equation_unique hPint ab.property cd.property hplanes.le
  exact Subtype.ext (Prod.ext ha hb)

private noncomputable abbrev dotLinear {n : ℕ} (a : Point n) : Point n →ₗ[ℝ] ℝ :=
  dotProductEquiv ℝ (Fin n) a

private theorem dotLinear_comm {n : ℕ} (a x : Point n) :
    dotLinear a x = dotLinear x a := by
  exact dotProduct_comm a x

private def finitePolar {n : ℕ} (S : Set (Point n)) (p : Point n) : Set (Point n) :=
  {a | ∀ x ∈ S, dotLinear a (x - p) ≤ 1}

private theorem mem_finitePolar_convexHull {n : ℕ} {S : Set (Point n)} {p a : Point n} :
    a ∈ finitePolar (convexHull ℝ S) p ↔ a ∈ finitePolar S p := by
  constructor
  · intro h x hx
    exact h x (subset_convexHull ℝ S hx)
  · intro h
    have hh : convexHull ℝ S ⊆ dotLinear a ⁻¹' Iic (1 + dotLinear a p) := by
      apply convexHull_min _ ((convex_Iic _).is_linear_preimage (dotLinear a).isLinear)
      intro x hx
      have hx' := h x hx
      rw [map_sub] at hx'
      change dotLinear a x ≤ _
      linarith
    intro x hx
    have hx' : dotLinear a x ≤ 1 + dotLinear a p := hh hx
    rw [map_sub]
    linarith

private theorem finitePolar_closed {n : ℕ} (S : Set (Point n)) (p : Point n) :
    IsClosed (finitePolar S p) := by
  have h : finitePolar S p = ⋂ x : S, dotLinear (x.1 - p) ⁻¹' Iic 1 := by
    ext a
    simp only [finitePolar, mem_setOf_eq, mem_iInter, mem_preimage, mem_Iic,
      Subtype.forall]
    simp only [dotLinear_comm a]
  rw [h]
  exact isClosed_iInter fun x =>
    isClosed_Iic.preimage (dotLinear (x.1 - p)).continuous_of_finiteDimensional

private theorem finitePolar_convex {n : ℕ} (S : Set (Point n)) (p : Point n) :
    Convex ℝ (finitePolar S p) := by
  intro a ha b hb r s hr hs hrs x hx
  rw [dotLinear_comm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    dotLinear_comm (x - p) a, dotLinear_comm (x - p) b]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha x hx) hr)
    (mul_le_mul_of_nonneg_left (hb x hx) hs)).trans (by simpa using hrs.le)

private theorem finitePolar_compact {n : ℕ} {S : Set (Point n)} {p : Point n}
    (hp : p ∈ interior (convexHull ℝ S)) : IsCompact (finitePolar S p) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let t := r / 2
  have ht : 0 < t := by dsimp [t]; positivity
  apply Metric.isCompact_iff_isClosed_bounded.mpr ⟨finitePolar_closed S p, ?_⟩
  refine (Metric.isBounded_closedBall (x := (0 : Point n)) (r := t⁻¹)).subset ?_
  intro a ha
  have ha' := mem_finitePolar_convexHull.mpr ha
  have hmem (i : Fin n) (s : ℝ) (hs : |s| = t) :
      p + Pi.single i s ∈ convexHull ℝ S := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, hs]
    dsimp [t]
    linarith
  have hcoord (i : Fin n) : ‖a i‖ ≤ t⁻¹ := by
    have h₁ := ha' _ (hmem i t (abs_of_pos ht))
    have h₂ := ha' _ (hmem i (-t) (by simp [abs_of_pos ht]))
    rw [add_sub_cancel_left] at h₁ h₂
    change a ⬝ᵥ Pi.single i t ≤ 1 at h₁
    change a ⬝ᵥ Pi.single i (-t) ≤ 1 at h₂
    rw [dotProduct_single] at h₁ h₂
    rw [Real.norm_eq_abs, ← one_div, le_div_iff₀ ht]
    rw [← show |a i * t| = |a i| * t by rw [abs_mul, abs_of_pos ht], abs_le]
    constructor <;> linarith
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  exact hcoord

private theorem finitePolar_extreme_span {n : ℕ} {S : Set (Point n)} {p a : Point n}
    (hS : S.Finite) (ha : a ∈ (finitePolar S p).extremePoints ℝ) :
    Submodule.span ℝ ((fun x => x - p) '' {x ∈ S | dotLinear a (x - p) = 1}) = ⊤ := by
  classical
  by_contra hspan
  obtain ⟨L, hL, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hspan) inferInstance
  let w := (dotProductEquiv ℝ (Fin n)).symm L
  have hw : w ≠ 0 := by
    intro h
    apply hL
    simpa [w] using congrArg (dotProductEquiv ℝ (Fin n)) h
  have hzero (x : Point n) (hx : x ∈ S) (hex : dotLinear a (x - p) = 1) :
      dotLinear w (x - p) = 0 := by
    have hmem := Submodule.subset_span (R := ℝ)
      (show x - p ∈ (fun x => x - p) '' {x ∈ S | dotLinear a (x - p) = 1} from
        ⟨x, ⟨hx, hex⟩, rfl⟩)
    have he := Submodule.mem_map_of_mem (f := L) hmem
    rw [hker] at he
    simpa [w] using he
  let U : Set (Point n) := ⋂ x : {x ∈ S | dotLinear a (x - p) ≠ 1},
    dotLinear (x.1 - p) ⁻¹' Iio 1
  haveI : Finite {x ∈ S | dotLinear a (x - p) ≠ 1} := (hS.subset inter_subset_left).to_subtype
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun x =>
      isOpen_Iio.preimage (dotLinear (x.1 - p)).continuous_of_finiteDimensional
  have haU : a ∈ U := by
    apply mem_iInter.mpr
    intro x
    change dotLinear (x.1 - p) a < 1
    rw [dotLinear_comm]
    exact lt_of_le_of_ne (ha.1 x.1 x.2.1) x.2.2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds haU)
  let d := (r / (‖w‖ + 1)) • w
  have hscale : 0 < r / (‖w‖ + 1) := by positivity
  have hd : d ≠ 0 := smul_ne_zero hscale.ne' hw
  have hdr : ‖d‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hscale.le, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity : 0 < ‖w‖ + 1)]
    nlinarith
  have hperturb (u : Point n) (hu : u ∈ U)
      (hagree : ∀ x ∈ S, dotLinear a (x - p) = 1 → dotLinear u (x - p) = 1) :
      u ∈ finitePolar S p := by
    intro x hx
    by_cases he : dotLinear a (x - p) = 1
    · exact (hagree x hx he).le
    · have h := mem_iInter.mp hu ⟨x, hx, he⟩
      change dotLinear (x - p) u < 1 at h
      rw [dotLinear_comm] at h
      exact h.le
  have h₁ : a - d ∈ finitePolar S p := by
    refine hperturb _ (hball ?_) fun x hx he => ?_
    · rwa [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    · rw [dotLinear_comm, map_sub, dotLinear_comm (x - p) a, dotLinear_comm (x - p) d, he]
      simp [d, hzero x hx he]
  have h₂ : a + d ∈ finitePolar S p := by
    refine hperturb _ (hball ?_) fun x hx he => ?_
    · rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    · rw [dotLinear_comm, map_add, dotLinear_comm (x - p) a, dotLinear_comm (x - p) d, he]
      simp [d, hzero x hx he]
  have hm : a ∈ openSegment ℝ (a - d) (a + d) := by
    convert midpoint_mem_openSegment (𝕜 := ℝ) (a - d) (a + d) using 1
    rw [midpoint_sub_add]
  exact hd (by simpa using sub_eq_self.mp (ha.2 h₁ h₂ hm))

private theorem real_facet_separation {n : ℕ} {S : Set (Point n)} (hS : S.Finite)
    {p x : Point n} (hp : p ∈ interior (convexHull ℝ S)) (hx : x ∉ convexHull ℝ S) :
    ∃ a : Point n, ∃ b : ℝ,
      (∀ y ∈ convexHull ℝ S, dotLinear a y ≤ b) ∧ b < dotLinear a x ∧
      (affineSpan ℝ {y ∈ S | dotLinear a y = b} : Set (Point n)) =
        {y | dotLinear a y = b} := by
  classical
  let K := finitePolar S p
  obtain ⟨L, c, hL, hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ S)
    (hS.isCompact_convexHull ℝ).isClosed hx
  have hpL : 0 < c - L p := sub_pos.mpr (hL p (interior_subset hp))
  let u := (dotProductEquiv ℝ (Fin n)).symm
    ((c - L p)⁻¹ • L.toLinearMap)
  have hu (y : Point n) : dotLinear u (y - p) = (L y - L p) / (c - L p) := by
    change (dotProductEquiv ℝ (Fin n) u) (y - p) = _
    rw [show dotProductEquiv ℝ (Fin n) u = (c - L p)⁻¹ • L.toLinearMap from
      LinearEquiv.apply_symm_apply _ _, LinearMap.smul_apply, smul_eq_mul,
      div_eq_inv_mul]
    congr 1
    exact L.map_sub y p
  have huK : u ∈ K := by
    intro y hy
    rw [hu, div_le_iff₀ hpL, one_mul]
    exact sub_le_sub_right (hL y (subset_convexHull ℝ S hy)).le _
  have hux : 1 < dotLinear u (x - p) := by
    rw [hu, lt_div_iff₀ hpL, one_mul]
    linarith
  let H : Set (Point n) := dotLinear (x - p) ⁻¹' Iic 1
  have hH : IsClosed H :=
    isClosed_Iic.preimage (dotLinear (x - p)).continuous_of_finiteDimensional
  have hHC : Convex ℝ H := (convex_Iic _).is_linear_preimage (dotLinear (x - p)).isLinear
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ K.extremePoints ℝ, a ∉ H := by
    by_contra! h
    have hh := closure_minimal (convexHull_min h hHC) hH
    rw [closure_convexHull_extremePoints (finitePolar_compact hp) (finitePolar_convex S p)] at hh
    have huH : dotLinear (x - p) u ≤ 1 := hh huK
    rw [dotLinear_comm] at huH
    exact hux.not_ge huH
  have haK := mem_finitePolar_convexHull.mpr ha.1
  let A := {y ∈ S | dotLinear a (y - p) = 1}
  have hspan := finitePolar_extreme_span hS ha
  change Submodule.span ℝ ((fun y => y - p) '' A) = ⊤ at hspan
  have hax' : 1 < dotLinear a (x - p) := by
    have : ¬ dotLinear (x - p) a ≤ 1 := hax
    rwa [dotLinear_comm, not_le] at this
  obtain ⟨q, hq⟩ : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, image_empty, Submodule.span_empty] at hspan
    have hz : x - p ∈ (⊥ : Submodule ℝ (Point n)) := hspan.symm ▸ Submodule.mem_top
    have hz' := (Submodule.mem_bot ℝ).mp hz
    rw [hz', map_zero] at hax'
    norm_num at hax'
  let b := 1 + dotLinear a p
  have hA : A = {y ∈ S | dotLinear a y = b} := by
    ext y
    simp only [A, mem_setOf_eq, map_sub, sub_eq_iff_eq_add, b]
  refine ⟨a, b, fun y hy => ?_, ?_, ?_⟩
  · have h := haK y hy
    rw [map_sub] at h
    dsimp [b]
    linarith
  · rw [map_sub] at hax'
    dsimp [b]
    linarith
  · rw [← hA]
    let W := affineSpan ℝ A
    have hqW : q ∈ W := subset_affineSpan ℝ A hq
    apply Subset.antisymm
    · let V := (affineSpan ℝ ({b} : Set ℝ)).comap (dotLinear a).toAffineMap
      have hWV : W ≤ V := by
        apply affineSpan_le.mpr
        rw [hA]
        intro y hy
        simpa [V, AffineSubspace.mem_comap] using hy.2
      intro y hy
      have := hWV hy
      simpa [V, AffineSubspace.mem_comap] using this
    · intro y hy
      change dotLinear a y = b at hy
      have hproj (z : Point n) : z - dotLinear a z • (q - p) ∈ W.direction := by
        have hz : z ∈ Submodule.span ℝ ((fun y => y - p) '' A) := by
          rw [hspan]
          exact Submodule.mem_top
        refine Submodule.span_induction (p := fun z _ => z - dotLinear a z • (q - p) ∈ W.direction)
          ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨t, ht, rfl⟩
          rw [show dotLinear a (t - p) = 1 from ht.2, one_smul,
            show t - p - (q - p) = t - q by abel]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A ht) hqW
        · simp
        · intro u v _ _ hu hv
          rw [map_add, add_smul, add_sub_add_comm]
          exact W.direction.add_mem hu hv
        · intro r u _ hu
          rw [map_smul, smul_eq_mul, mul_smul, ← smul_sub]
          exact W.direction.smul_mem r hu
      have hq' : dotLinear a q = b := (hA ▸ hq).2
      have h := hproj (y - q)
      rw [map_sub, hy, hq', sub_self, zero_smul, sub_zero] at h
      simpa using AffineSubspace.vadd_mem_of_mem_direction h hqW

private theorem integer_primitive_direction {n : ℕ} {u : Fin n → ℤ} (hu : u ≠ 0) :
    ∃ a v : Fin n → ℤ, ∃ d : ℤ, 0 < d ∧ integerNormal a v = 1 ∧
      ∀ i, u i = d * a i := by
  classical
  let d := Finset.univ.gcd u
  have hd : d ≠ 0 := by
    intro h
    exact hu (funext fun i => Finset.gcd_eq_zero_iff.mp h i (Finset.mem_univ i))
  have hd' : 0 < d := by
    have h := Finset.normalize_gcd (s := Finset.univ) (f := u)
    change normalize d = d at h
    rw [← Int.abs_eq_normalize] at h
    exact lt_of_le_of_ne (h ▸ abs_nonneg d) (Ne.symm hd)
  choose a ha using fun i : Fin n =>
    Finset.gcd_dvd (s := Finset.univ) (f := u) (Finset.mem_univ i)
  obtain ⟨v, hv⟩ := Finset.gcd_eq_sum_mul Finset.univ u
  refine ⟨a, v, d, hd', ?_, ha⟩
  change d = _ at hv
  have h : d * integerNormal a v = d * 1 := by
    rw [mul_one]
    nth_rw 2 [hv]
    change d * (∑ i, a i * v i) = ∑ i, u i * v i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ha i, mul_assoc]
  exact mul_left_cancel₀ hd h

private theorem rat_direction_to_primitive {n : ℕ} {q : Fin n → ℚ} (hq : q ≠ 0) :
    ∃ a v : Fin n → ℤ, ∃ t : ℝ, 0 < t ∧ integerNormal a v = 1 ∧
      ∀ i, (a i : ℝ) = t * (q i : ℝ) := by
  classical
  let D : ℝ := ∏ i, ((q i).den : ℝ)
  have hD : 0 < D := Finset.prod_pos fun i _ => by exact_mod_cast (q i).pos
  let u (i : Fin n) : ℤ := (∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)) * (q i).num
  have hu (i : Fin n) : (u i : ℝ) = D * (q i : ℝ) := by
    have hq' : ((q i).num : ℝ) = ((q i).den : ℝ) * (q i : ℝ) := by
      have h : ((q i).num : ℝ) / ((q i).den : ℝ) = (q i : ℝ) := by
        exact_mod_cast (q i).num_div_den
      rw [div_eq_iff (by exact_mod_cast (q i).den_nz), mul_comm] at h
      exact h
    dsimp [u, D]
    push_cast
    rw [hq', ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hne : u ≠ 0 := by
    intro h
    apply hq
    funext i
    have hi := hu i
    rw [h, Pi.zero_apply, Int.cast_zero, eq_comm, mul_eq_zero] at hi
    exact_mod_cast hi.resolve_left hD.ne'
  obtain ⟨a, v, d, hd, hv, ha⟩ := integer_primitive_direction hne
  refine ⟨a, v, D / d, by positivity, hv, fun i => ?_⟩
  have hi := hu i
  rw [ha i, Int.cast_mul] at hi
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  calc
    (a i : ℝ) = (D * (q i : ℝ)) / d := by
      apply (eq_div_iff hd').mpr
      simpa [mul_comm] using hi
    _ = D / d * (q i : ℝ) := by ring

private theorem integer_orthogonal_of_real {n : ℕ} {S : Set (Fin n → ℤ)}
    {w : Point n} (hw : w ≠ 0) (hS : ∀ z ∈ S, dotLinear w (latticePoint z) = 0) :
    ∃ a v : Fin n → ℤ, integerNormal a v = 1 ∧ ∀ z ∈ S, integerNormal a z = 0 := by
  classical
  let ratPoint (z : Fin n → ℤ) : Fin n → ℚ := fun i => z i
  let castPoint (z : Fin n → ℚ) : Point n := fun i => z i
  let W := Submodule.span ℚ (ratPoint '' S)
  have hperp (y : Fin n → ℚ) (hy : y ∈ W) : dotLinear w (castPoint y) = 0 := by
    refine Submodule.span_induction (p := fun y _ => dotLinear w (castPoint y) = 0)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨z, hz, rfl⟩
      have hh : castPoint (ratPoint z) = latticePoint z := by
        funext i
        exact Rat.cast_intCast (z i)
      rw [hh]
      exact hS z hz
    · simp [castPoint]
    · intro y z _ _ hy hz
      rw [show castPoint (y + z) = castPoint y + castPoint z by ext i; simp [castPoint],
        map_add, hy, hz, add_zero]
    · intro t y _ hy
      rw [show castPoint (t • y) = (t : ℝ) • castPoint y by ext i; simp [castPoint],
        map_smul, hy, smul_zero]
  have hW : W ≠ ⊤ := by
    intro h
    apply hw
    funext i
    have hi : Pi.single i (1 : ℚ) ∈ W := h.symm ▸ Submodule.mem_top
    have he : castPoint (Pi.single i (1 : ℚ)) = Pi.single i (1 : ℝ) := by
      ext j
      by_cases hij : i = j
      · subst j
        simp [castPoint]
      · simp [castPoint, Pi.single_eq_of_ne (Ne.symm hij)]
    have hh := hperp _ hi
    rw [he] at hh
    change w ⬝ᵥ Pi.single i 1 = 0 at hh
    change w i = 0
    simpa only [dotProduct_single_one] using hh
  obtain ⟨L, hL, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hW.lt_top inferInstance
  let q := (dotProductEquiv ℚ (Fin n)).symm L
  have hq : q ≠ 0 := by
    intro h
    apply hL
    simpa [q] using congrArg (dotProductEquiv ℚ (Fin n)) h
  obtain ⟨a, v, t, _, hv, ha⟩ := rat_direction_to_primitive hq
  refine ⟨a, v, hv, fun z hz => ?_⟩
  have hz' : ratPoint z ∈ W := Submodule.subset_span ⟨z, hz, rfl⟩
  have he := Submodule.mem_map_of_mem (f := L) hz'
  rw [hker] at he
  have hqz : q ⬝ᵥ ratPoint z = 0 := by
    change dotProductEquiv ℚ (Fin n) q (ratPoint z) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact (Submodule.mem_bot ℚ).mp he
  have hqz' : (∑ i, (q i : ℝ) * (z i : ℝ)) = 0 := by
    change (∑ i, q i * (z i : ℚ)) = 0 at hqz
    exact_mod_cast hqz
  have haz : (integerNormal a z : ℝ) = 0 := by
    change ((∑ i, a i * z i : ℤ) : ℝ) = 0
    push_cast
    simp_rw [ha, mul_assoc, ← Finset.mul_sum, hqz', mul_zero]
  exact_mod_cast haz

private theorem realNormal_neg_left {n : ℕ} (a : Fin n → ℤ) (x : Point n) :
    realNormal (-a) x = -realNormal a x := by
  change (∑ i, ((-a i : ℤ) : ℝ) * x i) = -∑ i, (a i : ℝ) * x i
  simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

private theorem facet_halfspace_representation {n : ℕ} {P : Set (Point n)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) :
    ∀ x : Point n, x ∈ P ↔
      ∀ (a : Fin n → ℤ) (b : ℤ), IsFacetEquation P a b → realNormal a x ≤ (b : ℝ) := by
  classical
  intro x
  refine ⟨fun hx a b hab => hab.2.1 x hx, ?_⟩
  intro h
  by_contra hx
  obtain ⟨vs, rfl⟩ := hP
  let S := latticePoint '' (vs : Set (Fin n → ℤ))
  obtain ⟨p, hp⟩ := hPint
  obtain ⟨w, b, hsupport, hsep, hspan⟩ := real_facet_separation
    (vs.finite_toSet.image latticePoint) hp hx
  have hw : w ≠ 0 := by
    intro hzero
    have hh := hsupport p (interior_subset hp)
    rw [hzero] at hh hsep
    simp [dotLinear] at hh hsep
    linarith
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! hh
    exact hw (funext hh)
  let e : Point n := (w i)⁻¹ • Pi.single i 1
  have he : dotLinear w e = 1 := by
    rw [show dotLinear w e = (w i)⁻¹ * (w ⬝ᵥ Pi.single i 1) by
      simp only [e, map_smul, smul_eq_mul]; rfl, dotProduct_single_one, inv_mul_cancel₀ hi]
  let A := {y ∈ S | dotLinear w y = b}
  change (affineSpan ℝ A : Set (Point n)) = _ at hspan
  obtain ⟨_, ⟨q, hqS, rfl⟩, hq⟩ : A.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hspan
    have hm : b • e ∈ {y | dotLinear w y = b} := by
      change dotLinear w (b • e) = b
      rw [map_smul, he, smul_eq_mul, mul_one]
    rw [← hspan] at hm
    exact hm
  change dotLinear w (latticePoint q) = b at hq
  let D := {z - q | (z : Fin n → ℤ) (_ : z ∈ vs) (_ : dotLinear w (latticePoint z) = b)}
  obtain ⟨a, v, hv, hperp⟩ := integer_orthogonal_of_real (S := D) hw (by
    rintro _ ⟨z, _, hz, rfl⟩
    rw [show latticePoint (z - q) = latticePoint z - latticePoint q by
      ext i; exact Int.cast_sub (z i) (q i)]
    rw [map_sub, hz, hq, sub_self])
  have hA (y : Point n) (hy : y ∈ A) :
      realNormal a y = (integerNormal a q : ℝ) := by
    obtain ⟨⟨z, hz, rfl⟩, hzt⟩ := hy
    have hh := hperp (z - q) ⟨z, hz, hzt, rfl⟩
    rw [map_sub, sub_eq_zero] at hh
    rw [realNormal_latticePoint, hh]
  have hplane (y : Point n) (hy : dotLinear w y = b) :
      realNormal a y = (integerNormal a q : ℝ) := by
    let V := (affineSpan ℝ ({(integerNormal a q : ℝ)} : Set ℝ)).comap
      (realNormal a).toAffineMap
    have hWV : affineSpan ℝ A ≤ V := by
      refine affineSpan_le.mpr fun y hy => ?_
      simpa [V, AffineSubspace.mem_comap] using hA y hy
    have hy' : y ∈ (affineSpan ℝ A : Set (Point n)) := hspan.symm ▸ hy
    simpa [V, AffineSubspace.mem_comap] using hWV hy'
  have hker (y : Point n) (hy : dotLinear w y = 0) : realNormal a y = 0 := by
    have hh := hplane (y + latticePoint q) (by rw [map_add, hy, hq, zero_add])
    rw [map_add, realNormal_latticePoint] at hh
    linarith
  let c := realNormal a e
  have hscale (y : Point n) : realNormal a y = c * dotLinear w y := by
    have hh := hker (y - dotLinear w y • e) (by rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hh
    simpa only [mul_comm] using hh
  have hc : c ≠ 0 := by
    intro hz
    have hh := hscale (latticePoint v)
    simp [realNormal_latticePoint, hv, hz] at hh
  have mk (u t : Fin n → ℤ) (hprim : integerNormal u t = 1)
      (r : ℝ) (hr : 0 < r) (hs : ∀ y, realNormal u y = r * dotLinear w y) : False := by
    let B := integerNormal u q
    have hB : (B : ℝ) = r * b := by rw [← realNormal_latticePoint, hs, hq]
    have hlevel : supportingHyperplane u B = {y | dotLinear w y = b} := by
      ext y
      change realNormal u y = (B : ℝ) ↔ dotLinear w y = b
      rw [hs, hB]
      exact mul_right_inj' hr.ne'
    have hbound (y : Point n) (hy : y ∈ convexHull ℝ S) :
        realNormal u y ≤ (B : ℝ) := by
      rw [hs, hB]
      exact mul_le_mul_of_nonneg_left (hsupport y hy) hr.le
    have hfac : IsFacetEquation (convexHull ℝ S) u B := by
      refine ⟨⟨t, hprim⟩, hbound, ?_⟩
      have hf : facet (convexHull ℝ S) u B = convexHull ℝ (S ∩ supportingHyperplane u B) :=
        convexHull_inter_linear_level S (realNormal u) B fun y hy =>
          hbound y (subset_convexHull ℝ S hy)
      rw [hf, affineSpan_convexHull, hlevel]
      exact hspan
    have hh := h u B hfac
    rw [hs, hB] at hh
    exact hsep.not_ge ((mul_le_mul_iff_right₀ hr).mp (by simpa only [mul_comm r] using hh))
  rcases lt_or_gt_of_ne hc with hn | hp'
  · refine mk (-a) (-v) ?_ (-c) (neg_pos.mpr hn) fun y => ?_
    · change (∑ i, -a i * -v i) = 1
      simpa only [neg_mul_neg] using (show (∑ i, a i * v i) = 1 from hv)
    · rw [realNormal_neg_left, hscale, neg_mul]
  · exact mk a v hv c hp' hscale

private def gridFromResidue {ι : Type*} {m : ℕ} (r : ι → ZMod m) (u : ι → ℤ) : ι → ℤ :=
  fun i => (m : ℤ) * u i + (r i).val

private theorem gridFromResidue_cast {ι : Type*} {m : ℕ} [NeZero m]
    (r : ι → ZMod m) (u : ι → ℤ) :
    (fun i => (gridFromResidue r u i : ZMod m)) = r := by
  funext i
  simp [gridFromResidue, ZMod.natCast_val]

private noncomputable def gridResidueEquiv (ι : Type*) (m : ℕ) [NeZero m] :
    ((ι → ZMod m) × (ι → ℤ)) ≃ (ι → ℤ) where
  toFun ru := gridFromResidue ru.1 ru.2
  invFun z := (fun i => (z i : ZMod m), fun i => z i / (m : ℤ))
  right_inv z := by
    funext i
    change (m : ℤ) * (z i / (m : ℤ)) + (((z i : ZMod m).val : ℤ)) = z i
    rw [ZMod.val_intCast, add_comm, Int.emod_add_mul_ediv]
  left_inv := by
    rintro ⟨r, u⟩
    apply Prod.ext
    · exact gridFromResidue_cast r u
    · funext i
      have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
      have hp : 0 ≤ ((r i).val : ℤ) := by positivity
      have hlt : ((r i).val : ℤ) < (m : ℤ) := by exact_mod_cast (r i).val_lt
      change ((m : ℤ) * u i + (r i).val) / (m : ℤ) = u i
      rw [mul_comm, Int.mul_add_ediv_right _ _ hm, Int.ediv_eq_zero_of_lt hp hlt, add_zero]

private noncomputable def normalLayerProjectionEquiv {n : ℕ} {a : Fin n → ℤ} {j : Fin n}
    (hj : a j ≠ 0) (c : ℤ) :
    {z : Fin n → ℤ // integerNormal a z = c} ≃
      {y : ({i : Fin n // i ≠ j} → ℤ) //
        residueNormal a j (fun i => (y i : ZMod (a j).natAbs)) = (c : ZMod (a j).natAbs)} := by
  classical
  have he (y : {i : Fin n // i ≠ j} → ℤ) :
      residueNormal a j (fun i => (y i : ZMod (a j).natAbs)) = (c : ZMod (a j).natAbs) ↔
      a j ∣ c - ∑ i : {i : Fin n // i ≠ j}, a i * y i := by
    rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, eq_comm]
    unfold residueNormal
    push_cast
    rfl
  let f : {z : Fin n → ℤ // integerNormal a z = c} →
      {y : ({i : Fin n // i ≠ j} → ℤ) //
        residueNormal a j (fun i => (y i : ZMod (a j).natAbs)) = (c : ZMod (a j).natAbs)} :=
    fun z => ⟨fun i => z.1 i, (he _).mpr ((integerNormal_lift_iff hj _ _).mp
      ⟨z.1, ⟨fun _ => rfl, z.2⟩, fun w hw => by
        have hh := hw.2
        rw [← z.2, integerNormal_split a w j, integerNormal_split a z.1 j] at hh
        simp only [hw.1] at hh
        funext i
        by_cases hi : i = j
        · subst i
          exact mul_left_cancel₀ hj (add_right_cancel hh)
        · exact hw.1 ⟨i, hi⟩⟩)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro z w h
    have hl := (integerNormal_lift_iff hj _ _).mpr ((he _).mp (f z).2)
    exact Subtype.ext (hl.unique ⟨fun _ => rfl, z.2⟩
      ⟨fun i => congrFun (congrArg Subtype.val h.symm) i, w.2⟩)
  · intro y
    obtain ⟨z, ⟨hz, hzc⟩, _⟩ := (integerNormal_lift_iff hj y.1 c).mpr ((he _).mp y.2)
    exact ⟨⟨z, hzc⟩, Subtype.ext (funext hz)⟩

private noncomputable def hyperplaneChartReal {n : ℕ} (a : Fin n → ℤ) (c : ℝ) (j : Fin n)
    (y : {i : Fin n // i ≠ j} → ℝ) : Point n :=
  fun i => if h : i ≠ j then y ⟨i, h⟩
    else (c - ∑ l : {l : Fin n // l ≠ j}, (a l.val : ℝ) * y l) / (a j : ℝ)

private theorem hyperplaneChartReal_continuous {n : ℕ} (a : Fin n → ℤ) (j : Fin n) :
    Continuous (fun cy : ℝ × ({i : Fin n // i ≠ j} → ℝ) =>
      hyperplaneChartReal a cy.1 j cy.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ≠ j
  · simp only [hyperplaneChartReal, dif_pos hi]
    exact (continuous_apply _).comp continuous_snd
  · simp only [hyperplaneChartReal, dif_neg hi]
    fun_prop

private theorem hyperplaneChartReal_eval {n : ℕ} {a : Fin n → ℤ} {j : Fin n} (hj : a j ≠ 0)
    (c : ℝ) (y : {i : Fin n // i ≠ j} → ℝ) :
    realNormal a (hyperplaneChartReal a c j y) = c := by
  change (∑ i, (a i : ℝ) * hyperplaneChartReal a c j y i) = c
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
  have hj' : (a j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hself : hyperplaneChartReal a c j y j =
      (c - ∑ l : {l : Fin n // l ≠ j}, (a l.val : ℝ) * y l) / (a j : ℝ) := by
    rw [hyperplaneChartReal, dif_neg (not_not_intro rfl)]
  have hother (l : {l : Fin n // l ≠ j}) : hyperplaneChartReal a c j y l = y l := by
    rw [hyperplaneChartReal, dif_pos l.property]
  simp only [hself, hother]
  rw [mul_div_cancel₀ _ hj']
  ring

private theorem hyperplaneChartReal_projection {n : ℕ} {a : Fin n → ℤ} {j : Fin n} (hj : a j ≠ 0)
    (x : Point n) :
    hyperplaneChartReal a (realNormal a x) j (fun i => x i) = x := by
  funext i
  by_cases hi : i = j
  · subst i
    rw [hyperplaneChartReal, dif_neg (not_not_intro rfl), div_eq_iff (by exact_mod_cast hj)]
    change (∑ l, (a l : ℝ) * x l) - (∑ l : {i : Fin n // i ≠ j}, (a l.val : ℝ) * x l) = _
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
    ring
  · simp [hyperplaneChartReal, hi]

private theorem integral_sampled_indicator_tendsto {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {P : Set E} (hP : IsCompact P) (hfrontier : μ (frontier P) = 0)
    {g : E → ℝ} (hg : Continuous g) (sample : ℕ → E → E)
    (hmeas : ∀ k, Measurable (sample k))
    (hclose : ∀ᶠ k in atTop, ∀ x, dist x (sample k x) ≤ 1)
    (hlim : ∀ x, Tendsto (fun k => sample k x) atTop (𝓝 x)) :
    Tendsto (fun k => ∫ x, P.indicator g (sample k x) ∂μ) atTop
      (𝓝 (∫ x in P, g x ∂μ)) := by
  classical
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hP.isBounded
  obtain ⟨C, hC⟩ := hP.exists_bound_of_continuousOn hg.continuousOn
  let B := Metric.closedBall (0 : E) (R + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  rw [← integral_indicator hP.isClosed.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence
    (B.indicator fun _ => max C 0) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun k =>
      ((hg.measurable.indicator hP.isClosed.measurableSet).comp (hmeas k)).aestronglyMeasurable
  · filter_upwards [hclose] with k hk
    exact Eventually.of_forall fun x => by
      by_cases hx : sample k x ∈ P
      · have h : x ∈ B := by
          have hsx : dist (sample k x) 0 ≤ R := hR hx
          change dist x 0 ≤ R + 1
          linarith [dist_triangle x (sample k x) 0, hk x]
        rw [indicator_of_mem hx, indicator_of_mem h]
        exact (hC _ hx).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx, norm_zero]
        by_cases h : x ∈ B <;> simp [h]
  · exact (integrable_indicator_iff hB.isClosed.measurableSet).mpr
      (integrableOn_const hB.measure_ne_top)
  · have h : ∀ᵐ x ∂μ, x ∉ frontier P := by
      rw [ae_iff]
      simpa using hfrontier
    filter_upwards [h] with x hx
    by_cases hxi : x ∈ interior P
    · rw [indicator_of_mem (interior_subset hxi)]
      refine (hg.continuousAt.tendsto.comp (hlim x)).congr' ?_
      filter_upwards [(hlim x).eventually (isOpen_interior.mem_nhds hxi)] with k hk
      exact (indicator_of_mem (interior_subset hk) g).symm
    · have hxp : x ∉ P := by
        intro hp
        exact hx (show x ∈ closure P \ interior P from ⟨subset_closure hp, hxi⟩)
      rw [indicator_of_notMem hxp]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hlim x).eventually (hP.isClosed.isOpen_compl.mem_nhds hxp)] with k hk
      exact (indicator_of_notMem hk g).symm

private noncomputable def roundingIndex {ι : Type*} (q : ℝ) (x : ι → ℝ) : ι → ℤ :=
  fun i => ⌊q * x i + 1 / 2⌋

private theorem roundingIndex_measurable {ι : Type*} (q : ℝ) :
    Measurable (roundingIndex (ι := ι) q) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_id.const_mul q |>.comp (measurable_pi_apply i) |>.add_const (1 / 2)).floor

private theorem roundingIndex_error {ι : Type*} (q : ℝ) (x : ι → ℝ) (i : ι) :
    |(roundingIndex q x i : ℝ) - q * x i| ≤ 1 / 2 := by
  have h := Int.floor_eq_iff.mp (show ⌊q * x i + 1 / 2⌋ = roundingIndex q x i from rfl)
  rw [abs_le]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem integral_comp_roundingIndex {ι : Type*} [Fintype ι]
    {q : ℝ} (hq : 0 < q) (F : (ι → ℤ) → ℝ)
    (hF : (Function.support F).Finite) :
    (∫ x, F (roundingIndex q x)) = q⁻¹ ^ Fintype.card ι * ∑ᶠ z, F z := by
  classical
  let L (z : ι → ℤ) (i : ι) : ℝ := ((z i : ℝ) - 1 / 2) / q
  let U (z : ι → ℤ) (i : ι) : ℝ := ((z i : ℝ) + 1 / 2) / q
  let tile (z : ι → ℤ) : Set (ι → ℝ) := Set.univ.pi (fun i => Ico (L z i) (U z i))
  have htile (z : ι → ℤ) (x : ι → ℝ) :
      x ∈ tile z ↔ roundingIndex q x = z := by
    simp only [tile, mem_univ_pi, mem_Ico, L, U, div_le_iff₀ hq, lt_div_iff₀ hq]
    constructor
    · intro h
      funext i
      exact Int.floor_eq_iff.mpr ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
    · intro h i
      have hi := Int.floor_eq_iff.mp (congrFun h i)
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hm (z : ι → ℤ) : MeasurableSet (tile z) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hvol (z : ι → ℤ) :
      volume.real (tile z) = q⁻¹ ^ Fintype.card ι := by
    change (volume (Set.univ.pi fun i => Ico (L z i) (U z i))).toReal = _
    rw [Real.volume_pi_Ico_toReal (show L z ≤ U z from fun i => by
      dsimp [L, U]
      gcongr
      linarith)]
    have hd (i : ι) : U z i - L z i = q⁻¹ := by
      dsimp [U, L]
      rw [← sub_div]
      ring
    simp [hd]
  have hfin (z : ι → ℤ) : volume (tile z) ≠ ⊤ := by
    change volume (Set.univ.pi fun i => Ico (L z i) (U z i)) ≠ ⊤
    rw [Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top
  let s := hF.toFinset
  have hsum (x : ι → ℝ) :
      F (roundingIndex q x) = ∑ z ∈ s, (tile z).indicator (fun _ => F z) x := by
    by_cases hx : roundingIndex q x ∈ s
    · rw [Finset.sum_eq_single_of_mem _ hx]
      · symm
        exact indicator_of_mem ((htile _ _).mpr rfl) _
      · intro z _ hz
        exact indicator_of_notMem (fun hz' => hz ((htile _ _).mp hz').symm) _
    · have hzero : F (roundingIndex q x) = 0 := by simpa [s, Function.support] using hx
      rw [hzero]
      symm
      exact Finset.sum_eq_zero fun z hz =>
        indicator_of_notMem (fun he => hx ((htile _ _).mp he ▸ hz)) _
  simp_rw [hsum]
  rw [integral_finset_sum]
  · rw [finsum_eq_sum_of_support_subset (s := s) F
      (by intro z hz; exact hF.mem_toFinset.mpr hz), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [integral_indicator (hm z), setIntegral_const, smul_eq_mul, hvol]
  · exact fun z _ => (integrable_indicator_iff (hm z)).mpr (integrableOn_const (hfin z))

private noncomputable def roundedCenter {n : ℕ} (k : ℕ) (x : Point n) : Point n :=
  gridCenter k (fun i => ⌊(k : ℝ) * x i + 1 / 2⌋)

private theorem roundedCenter_measurable {n : ℕ} (k : ℕ) :
    Measurable (roundedCenter (n := n) k) := by
  unfold roundedCenter
  apply (measurable_of_countable (gridCenter k)).comp
  exact measurable_pi_lambda _ fun i =>
    ((measurable_const.mul (measurable_pi_apply i)).add measurable_const).floor

private theorem roundedCenter_dist_le {n k : ℕ} (hk : k ≠ 0) (x : Point n) :
    dist x (roundedCenter k x) ≤ meshRadius k := by
  have hx : x ∈ gridTile k (fun i => ⌊(k : ℝ) * x i + 1 / 2⌋) :=
    (mem_gridTile_iff_floor hk).2 fun _ => rfl
  exact gridCube_dist_le ⟨fun i => (hx i (mem_univ i)).1, fun i => (hx i (mem_univ i)).2.le⟩

private theorem roundedCenter_tendsto {n : ℕ} (x : Point n) :
    Tendsto (fun k => roundedCenter k x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp (tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)) ε hε
  filter_upwards [eventually_ne_atTop 0, h] with k hk h
  rw [dist_comm]
  apply (roundedCenter_dist_le hk x).trans_lt
  simpa [meshRadius_eq hk, Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) / k)]
    using h

private theorem integral_roundedCenter {n k : ℕ} (hk : k ≠ 0) (g : Point n → ℝ)
    (hg : Integrable (fun x => g (roundedCenter k x))) :
    (∫ x, g (roundedCenter k x)) =
      ∑' z : Fin n → ℤ, ((k : ℝ)⁻¹) ^ n * g (gridCenter k z) := by
  have hgi : IntegrableOn (fun x => g (roundedCenter k x))
      (⋃ z : Fin n → ℤ, gridTile k z) := by
    rw [iUnion_gridTile hk, integrableOn_univ]
    exact hg
  calc
    _ = ∫ x in ⋃ z : Fin n → ℤ, gridTile k z, g (roundedCenter k x) := by
      rw [iUnion_gridTile hk, Measure.restrict_univ]
    _ = ∑' z : Fin n → ℤ, ∫ x in gridTile k z, g (roundedCenter k x) :=
      integral_iUnion (gridTile_measurable k) (gridTile_pairwise hk) hgi
    _ = _ := by
      congr 1
      funext z
      have heq : EqOn (fun x => g (roundedCenter k x))
          (fun _ => g (gridCenter k z)) (gridTile k z) := by
        intro x hx
        have h := funext ((mem_gridTile_iff_floor hk).mp hx)
        simp only [roundedCenter, ← h]
      rw [setIntegral_congr_fun (gridTile_measurable k z) heq,
        setIntegral_congr_set (gridTile_ae_eq k z), setIntegral_const, gridCube_volume hk,
        smul_eq_mul, inv_pow]

private theorem sum_centered_secondDiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (s : Finset G) (v : G) (f : G → ℝ) :
    let t := s.map (Equiv.addRight v).toEmbedding
    let d := fun z => f z - f (z - v)
    (∑ z ∈ s, (2 * f z - f (z - v) - f (z + v))) =
      (∑ z ∈ s \ t, d z) - ∑ z ∈ t \ s, d z := by
  dsimp only
  rw [Finset.sum_sdiff_sub_sum_sdiff, Finset.sum_map]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  change _ = (f z - f (z - v)) - (f (z + v) - f (z + v - v))
  rw [add_sub_cancel_right]
  ring

private def normalWidth {d : ℕ} (a : Fin d → ℤ) : ℤ := ∑ i, |a i|

private theorem normalWidth_cast {d : ℕ} (a : Fin d → ℤ) :
    (normalWidth a : ℝ) = ∑ i, |(a i : ℝ)| := by
  unfold normalWidth
  push_cast
  rfl

private def HasFacetMargin {d : ℕ} (P : Set (Point d)) (k : ℕ) (z : Fin d → ℤ) : Prop :=
  ∀ (a : Fin d → ℤ) (b : ℤ), IsFacetEquation P a b →
    integerNormal a z ≤ (k : ℤ) * b - normalWidth a

private theorem normal_bound_of_coords {d : ℕ} (a : Fin d → ℤ) {u : Point d}
    (hu : ∀ i, |u i| ≤ 1) : |realNormal a u| ≤ (normalWidth a : ℝ) := by
  rw [normalWidth_cast]
  change |∑ i, (a i : ℝ) * u i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hu i)

private theorem margin_mem {d k : ℕ} (hk : k ≠ 0) {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) {z : Fin d → ℤ}
    (hz : HasFacetMargin P k z) {u : Point d} (hu : ∀ i, |u i| ≤ 1) :
    gridCenter k z + (k : ℝ)⁻¹ • u ∈ P := by
  apply (facet_halfspace_representation hP hPint _).mpr
  intro a b hab
  have hkpos : 0 < (k : ℝ) := by positivity
  rw [map_add, map_smul, smul_eq_mul, realNormal_gridCenter, ← div_eq_inv_mul, ← add_div,
    div_le_iff₀ hkpos]
  have hb : (integerNormal a z : ℝ) ≤ (k : ℝ) * (b : ℝ) - (normalWidth a : ℝ) := by
    exact_mod_cast hz a b hab
  linarith [(abs_le.mp (normal_bound_of_coords a hu)).2]

private theorem gridCenter_smul_latticePoint {d k : ℕ} (z v : Fin d → ℤ) :
    gridCenter k (z + v) = gridCenter k z + (k : ℝ)⁻¹ • latticePoint v := by
  funext i
  simp [gridCenter, latticePoint, mul_add]

private theorem gridZoom_coords_le {d k : ℕ} (hk : k ≠ 0) {z : Fin d → ℤ}
    {x : Point d} (hx : x ∈ gridCube k z) : ∀ i, |gridZoom k z x i| ≤ 1 := by
  have hkpos : 0 < (k : ℝ) := by positivity
  intro i
  change |(k : ℝ) * (x i - gridCenter k z i)| ≤ 1
  have h := abs_le.mp (show |x i - gridCenter k z i| ≤ meshRadius k from
    abs_le.mpr ⟨by have hh : gridCenter k z i - meshRadius k ≤ x i := hx.1 i; linarith,
      by have hh : x i ≤ gridCenter k z i + meshRadius k := hx.2 i; linarith⟩)
  rw [meshRadius_eq hk] at h
  rw [abs_mul, abs_of_pos hkpos, ← le_div_iff₀' hkpos, abs_le]
  constructor
  · exact (neg_le_neg (div_le_div_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hkpos.le)).trans h.1
  · exact h.2.trans (div_le_div_of_nonneg_right (by norm_num) hkpos.le)

private theorem gridCenter_add_unzoom {d k : ℕ} (hk : k ≠ 0) (z : Fin d → ℤ) (x : Point d) :
    gridCenter k z + (k : ℝ)⁻¹ • gridZoom k z x = x := by
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp [gridZoom, smul_smul, hkn]

private def signedDirections (d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => {(-1 : ℤ), 1})

private theorem mem_signedDirections {d : ℕ} {v : Fin d → ℤ} :
    v ∈ signedDirections d ↔ ∀ i, v i = -1 ∨ v i = 1 := by
  simp [signedDirections, Fintype.mem_piFinset]

private theorem convexHull_signedDirections {d : ℕ} :
    convexHull ℝ (latticePoint '' (signedDirections d : Set (Fin d → ℤ))) =
      Set.univ.pi (fun _ => Icc (-1 : ℝ) 1) := by
  have hv : latticePoint '' (signedDirections d : Set (Fin d → ℤ)) =
      Set.univ.pi (fun _ => {(-1 : ℝ), 1}) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      intro i _
      rcases mem_signedDirections.mp (Finset.mem_coe.mp hv) i with h | h <;> simp [latticePoint, h]
    · intro hx
      let v : Fin d → ℤ := fun i => if x i = -1 then -1 else 1
      refine ⟨v, Finset.mem_coe.mpr (mem_signedDirections.mpr fun i => by
        by_cases hi : x i = -1 <;> simp [v, hi]), ?_⟩
      funext i
      have hi : x i = -1 ∨ x i = 1 := by simpa using hx i (mem_univ i)
      rcases hi with h | h <;> norm_num [v, latticePoint, h]
  rw [hv, convexHull_pi]
  simp_rw [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem centered_difference_le_sum {d k : ℕ} (hk : k ≠ 0)
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    {g : Point d → ℝ} (hg : ConcaveOn ℝ P g) {z : Fin d → ℤ} (hz : HasFacetMargin P k z)
    {u : Point d} (hu : ∀ i, |u i| ≤ 1) :
    let c := gridCenter k z
    0 ≤ 2 * g c - g (c - (k : ℝ)⁻¹ • u) - g (c + (k : ℝ)⁻¹ • u) ∧
    2 * g c - g (c - (k : ℝ)⁻¹ • u) - g (c + (k : ℝ)⁻¹ • u) ≤
      ∑ v ∈ signedDirections d,
        (2 * g c - g (gridCenter k (z - v)) - g (gridCenter k (z + v))) := by
  let c := gridCenter k z
  let C : Set (Point d) := Set.univ.pi (fun _ => Icc (-1 : ℝ) 1)
  let Fplus (u : Point d) : Point d := c + (k : ℝ)⁻¹ • u
  let Fminus (u : Point d) : Point d := c - (k : ℝ)⁻¹ • u
  let D (u : Point d) := 2 * g c - g (Fminus u) - g (Fplus u)
  have hmplus (u : Point d) (hu : u ∈ C) : Fplus u ∈ P :=
    margin_mem hk hP hPint hz fun i => abs_le.mpr (hu i (mem_univ i))
  have hmminus (u : Point d) (hu : u ∈ C) : Fminus u ∈ P := by
    rw [show Fminus u = Fplus (-u) by simp [Fminus, Fplus, sub_eq_add_neg]]
    apply hmplus
    intro i _
    have h := hu i (mem_univ i)
    change -1 ≤ -u i ∧ -u i ≤ 1
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hD₀ (u : Point d) (hu : u ∈ C) : 0 ≤ D u := by
    have hh := hg.2 (hmminus u hu) (hmplus u hu) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have he : (1 / 2 : ℝ) • Fminus u + (1 / 2 : ℝ) • Fplus u = c := by
      funext i
      simp [Fminus, Fplus, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he] at hh
    dsimp [D]
    simp only [smul_eq_mul] at hh
    linarith
  have hD : ConvexOn ℝ C D := by
    refine ⟨convex_pi fun _ _ => convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hplus : Fplus (a • x + b • y) = a • Fplus x + b • Fplus y := by
      funext i
      have h : a * c i + b * c i = c i := by rw [← add_mul, hab, one_mul]
      simp [Fplus, Pi.smul_apply, smul_eq_mul]
      linarith only [h]
    have hminus : Fminus (a • x + b • y) = a • Fminus x + b • Fminus y := by
      funext i
      have h : a * c i + b * c i = c i := by rw [← add_mul, hab, one_mul]
      simp [Fminus, Pi.smul_apply, smul_eq_mul]
      linarith only [h]
    have h₁ := hg.2 (hmplus x hx) (hmplus y hy) ha hb hab
    have h₂ := hg.2 (hmminus x hx) (hmminus y hy) ha hb hab
    rw [← hplus] at h₁
    rw [← hminus] at h₂
    simp only [D, smul_eq_mul] at *
    have h : a * (2 * g c) + b * (2 * g c) = 2 * g c := by rw [← add_mul, hab, one_mul]
    linarith
  have hmem (v : Fin d → ℤ) (hv : v ∈ signedDirections d) : latticePoint v ∈ C := by
    change latticePoint v ∈ Set.univ.pi (fun _ => Icc (-1 : ℝ) 1)
    rw [← convexHull_signedDirections]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hcorner (v : Fin d → ℤ) : D (latticePoint v) =
      2 * g c - g (gridCenter k (z - v)) - g (gridCenter k (z + v)) := by
    have hn : latticePoint (-v) = -latticePoint v := by ext i; simp [latticePoint]
    simp [D, Fminus, Fplus, sub_eq_add_neg, gridCenter_smul_latticePoint, c, hn]
  have hu' : u ∈ C := fun i _ => abs_le.mp (hu i)
  change 0 ≤ D u ∧ D u ≤ _
  refine ⟨hD₀ u hu', ?_⟩
  let V := latticePoint '' (signedDirections d : Set (Fin d → ℤ))
  have huV : u ∈ convexHull ℝ V := by
    rw [show V = _ from rfl, convexHull_signedDirections]
    exact hu'
  have hVC : V ⊆ C := by
    rintro _ ⟨v, hv, rfl⟩
    exact hmem v hv
  obtain ⟨_, ⟨v, hv, rfl⟩, hle⟩ := hD.exists_ge_of_mem_convexHull hVC huV
  apply hle.trans
  rw [hcorner]
  exact Finset.single_le_sum (fun v hv => hcorner v ▸ hD₀ _ (hmem v hv)) hv

private theorem cube_mass_mul_pow {d k : ℕ} (hk : k ≠ 0) (z : Fin d → ℤ) :
    (k : ℝ) ^ d * (volume : Measure (Point d)).real (gridCube k z) = 1 := by
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [gridCube_volume hk]
  exact mul_inv_cancel₀ (pow_ne_zero _ hkn)

private theorem abs_cellIntegralError_le {d k : ℕ} (hk : k ≠ 0) (P : Set (Point d))
    (g : Point d → ℝ) (z : Fin d → ℤ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ gridCube k z ∩ P, |g (gridCenter k z) - g x| ≤ ε)
    (hm : MeasurableSet P) : |cellIntegralError P k g z| ≤ ε := by
  have hc : IsCompact (gridCube k z) := isCompact_Icc
  have hfin := hc.measure_lt_top (μ := (volume : Measure (Point d)))
  have he := norm_setIntegral_le_of_norm_le_const_ae
    (f := fun x => g (gridCenter k z) - g x) (C := ε)
    ((measure_mono inter_subset_left).trans_lt hfin)
    ((ae_restrict_iff' (hc.measurableSet.inter hm)).mpr (ae_of_all _ fun x hx => by
      simpa only [Real.norm_eq_abs] using h x hx))
  simp only [Real.norm_eq_abs] at he
  rw [cellIntegralError, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) ^ d)]
  calc
    _ ≤ (k : ℝ) ^ d * (ε * (volume : Measure (Point d)).real (gridCube k z ∩ P)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ (k : ℝ) ^ d * (ε * (volume : Measure (Point d)).real (gridCube k z)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hfin.ne) hε)
        (by positivity)
    _ = ε := by rw [mul_comm ε, ← mul_assoc, cube_mass_mul_pow hk, one_mul]

private theorem margin_cellIntegralError {d k : ℕ} (hk : k ≠ 0)
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    {g : Point d → ℝ} (hg : ConcaveOn ℝ P g) (hgc : Continuous g)
    {z : Fin d → ℤ} (hz : HasFacetMargin P k z) :
    0 ≤ cellIntegralError P k g z ∧
    2 * cellIntegralError P k g z ≤ ∑ v ∈ signedDirections d,
      (2 * g (gridCenter k z) - g (gridCenter k (z - v)) - g (gridCenter k (z + v))) := by
  let c := gridCenter k z
  let C := gridCube k z
  let r (x : Point d) := (c + c) - x
  have hC : IsCompact C := isCompact_Icc
  have hCP : C ⊆ P := by
    intro x hx
    rw [← gridCenter_add_unzoom hk z x]
    exact margin_mem hk hP hPint hz (gridZoom_coords_le hk hx)
  have hrpre : r ⁻¹' C = C := by
    ext x
    change ((∀ i, c i - meshRadius k ≤ (c i + c i) - x i) ∧
      (∀ i, (c i + c i) - x i ≤ c i + meshRadius k)) ↔
      ((∀ i, c i - meshRadius k ≤ x i) ∧ (∀ i, x i ≤ c i + meshRadius k))
    constructor <;> intro h <;> exact ⟨fun i => by linarith [h.2 i],
      fun i => by linarith [h.1 i]⟩
  have hrvol : MeasurePreserving r (volume : Measure (Point d)) volume := by
    rw [show r = ((fun x => c + c + x) ∘ fun x => -x) from funext fun x => sub_eq_add_neg _ _]
    exact
      (measurePreserving_add_left (volume : Measure (Point d)) (c + c)).comp
        (Measure.measurePreserving_neg (volume : Measure (Point d)))
  have hremb : MeasurableEmbedding r := by
    rw [show r = (⇑(Homeomorph.addLeft (c + c)) ∘ ⇑(Homeomorph.neg (Point d))) from
      funext fun x => sub_eq_add_neg _ _]
    exact
      (Homeomorph.addLeft (c + c)).measurableEmbedding.comp
        (Homeomorph.neg (Point d)).measurableEmbedding
  let D (x : Point d) := g c - g (r x) + (g c - g x)
  let S := ∑ v ∈ signedDirections d, (2 * g c - g (gridCenter k (z - v)) -
    g (gridCenter k (z + v)))
  have hD (x : Point d) (hx : x ∈ C) : 0 ≤ D x ∧ D x ≤ S := by
    have he := gridCenter_add_unzoom hk z x
    have he' : c - (k : ℝ)⁻¹ • gridZoom k z x = r x := by
      change c + (k : ℝ)⁻¹ • gridZoom k z x = x at he
      calc
        _ = (c + c) - (c + (k : ℝ)⁻¹ • gridZoom k z x) := by abel
        _ = r x := by rw [he]
    have := centered_difference_le_sum hk hP hPint hg hz (gridZoom_coords_le hk hx)
    dsimp only at this
    rw [he, he'] at this
    have hD' : D x = 2 * g c - g (r x) - g x := by dsimp [D]; ring
    simpa only [S, hD'] using this
  have h₁ : IntegrableOn (fun x => g c - g (r x)) C :=
    (continuous_const.sub (hgc.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact hC
  have h₂ : IntegrableOn (fun x => g c - g x) C :=
    (continuous_const.sub hgc).continuousOn.integrableOn_compact hC
  have hcongr : (∫ x in C, g c - g (r x)) = ∫ x in C, g c - g x := by
    simpa only [hrpre] using hrvol.setIntegral_preimage_emb hremb (fun x => g c - g x) C
  have hDint : (k : ℝ) ^ d * (∫ x in C, D x) = 2 * cellIntegralError P k g z := by
    rw [show (∫ x in C, D x) = _ from integral_add h₁ h₂, hcongr, cellIntegralError,
      inter_eq_left.mpr hCP]
    ring
  have hn : 0 ≤ ∫ x in C, D x := integral_nonneg_of_ae
    ((ae_restrict_iff' hC.measurableSet).mpr (ae_of_all _ fun x hx => (hD x hx).1))
  have hle : (∫ x in C, D x) ≤ ∫ _ in C, S := integral_mono_ae (h₁.add h₂)
    (integrableOn_const hC.measure_ne_top)
    ((ae_restrict_iff' hC.measurableSet).mpr (ae_of_all _ fun x hx => (hD x hx).2))
  rw [setIntegral_const, smul_eq_mul] at hle
  have hle' := mul_le_mul_of_nonneg_left hle (show 0 ≤ (k : ℝ) ^ d by positivity)
  rw [hDint, ← mul_assoc, cube_mass_mul_pow hk, one_mul] at hle'
  have hn' : 0 ≤ 2 * cellIntegralError P k g z := hDint ▸ mul_nonneg (by positivity) hn
  exact ⟨by linarith, hle'⟩


private noncomputable def gridBox {d : ℕ} (M : ℤ) (k : ℕ) : Finset (Fin d → ℤ) :=
  Finset.Icc (fun _ => -(k : ℤ) * M) (fun _ => (k : ℤ) * M)

private theorem gridBox_mem {d k : ℕ} {M : ℤ} {z : Fin d → ℤ} :
    z ∈ gridBox M k ↔ ∀ i, |z i| ≤ (k : ℤ) * M := by
  simp only [gridBox, Finset.mem_Icc, Pi.le_def, abs_le, neg_mul]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem gridCenter_norm_le {d k : ℕ} (hk : k ≠ 0) {M : ℤ} (hM : 0 ≤ M)
    {z : Fin d → ℤ} (hz : z ∈ gridBox M k) : ‖gridCenter k z‖ ≤ (M : ℝ) := by
  have hkpos : 0 < (k : ℝ) := by positivity
  rw [pi_norm_le_iff_of_nonneg (by exact_mod_cast hM)]
  intro i
  rw [gridCenter_coord, Real.norm_eq_abs, abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos, mul_comm]
  exact_mod_cast gridBox_mem.mp hz i

private theorem latticeNormal_bound_of_coords {d : ℕ} (a v : Fin d → ℤ)
    (hv : ∀ i, |v i| ≤ 1) : |integerNormal a v| ≤ normalWidth a := by
  have hv' (i : Fin d) : |latticePoint v i| ≤ 1 := by
    change |(v i : ℝ)| ≤ 1
    exact_mod_cast hv i
  have h := normal_bound_of_coords a hv'
  rw [realNormal_latticePoint] at h
  exact_mod_cast h

private theorem normalWidth_nonneg {d : ℕ} (a : Fin d → ℤ) : 0 ≤ normalWidth a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem gridCenter_shift_dist {d k : ℕ} (hk : k ≠ 0) (z v : Fin d → ℤ)
    (hv : ∀ i, |v i| ≤ 1) :
    dist (gridCenter k (z + v)) (gridCenter k z) ≤ 1 / (k : ℝ) := by
  have hkpos : 0 < (k : ℝ) := by positivity
  rw [dist_eq_norm, gridCenter_smul_latticePoint, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ)⁻¹), one_div]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  change |(v i : ℝ)| ≤ 1
  exact_mod_cast hv i

private noncomputable def facetEquations {d : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) : Finset ((Fin d → ℤ) × ℤ) := by
  let S : Set ((Fin d → ℤ) × ℤ) := {ab | IsFacetEquation P ab.1 ab.2}
  letI : Finite S := finite_facet_equations hP hPint
  exact S.toFinite.toFinset

private theorem mem_facetEquations {d : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) {a : Fin d → ℤ} {b : ℤ} :
    (a, b) ∈ facetEquations hP hPint ↔ IsFacetEquation P a b := by
  rw [facetEquations, Set.Finite.mem_toFinset]
  rfl

private noncomputable def facetStrip {d : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) (M : ℤ) (k : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact (facetEquations hP hPint).biUnion fun ab => (gridBox M k).filter
    (fun z => |integerNormal ab.1 z - (k : ℤ) * ab.2| ≤ 2 * normalWidth ab.1)

private theorem mem_facetStrip {d k : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) {M : ℤ} {z : Fin d → ℤ} :
    z ∈ facetStrip hP hPint M k ↔ z ∈ gridBox M k ∧
      ∃ a b, IsFacetEquation P a b ∧ |integerNormal a z - (k : ℤ) * b| ≤ 2 * normalWidth a := by
  simp only [facetStrip, Finset.mem_biUnion, Finset.mem_filter, Prod.exists, mem_facetEquations]
  constructor
  · rintro ⟨a, b, hab, hx, hl⟩
    exact ⟨hx, a, b, hab, hl⟩
  · rintro ⟨hx, a, b, hab, hl⟩
    exact ⟨a, b, hab, hx, hl⟩

private theorem facetStrip_card_le {d : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) {M : ℤ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, k ≠ 0 →
      ((facetStrip hP hPint M k).card : ℝ) ≤ C * (k : ℝ) ^ (d - 1) := by
  classical
  let W (ab : (Fin d → ℤ) × ℤ) : ℤ := normalWidth ab.1
  let C (ab : (Fin d → ℤ) × ℤ) : ℝ := (2 * (M : ℝ) + 1) ^ (d - 1) * (4 * (W ab : ℝ) + 1)
  have hC (ab : (Fin d → ℤ) × ℤ) : 0 ≤ C ab := by
    unfold C
    have : 0 ≤ (M : ℝ) := by exact_mod_cast hM
    have : 0 ≤ (W ab : ℝ) := by exact_mod_cast normalWidth_nonneg ab.1
    positivity
  refine ⟨∑ ab ∈ facetEquations hP hPint, C ab, Finset.sum_nonneg (fun ab _ => hC ab), ?_⟩
  intro k hk
  let T (ab : (Fin d → ℤ) × ℤ) := (gridBox M k).filter
    (fun z => |integerNormal ab.1 z - (k : ℤ) * ab.2| ≤ 2 * W ab)
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hKM : 0 ≤ (k : ℤ) * M := mul_nonneg (Int.natCast_nonneg _) hM
  have hX : ((Finset.Icc (-(k : ℤ) * M) ((k : ℤ) * M)).card : ℝ) ≤
      (2 * (M : ℝ) + 1) * (k : ℝ) := by
    have h : (-(k : ℤ) * M) ≤ (k : ℤ) * M + 1 := by rw [neg_mul]; omega
    have he := Int.card_Icc_of_le _ _ h
    have he' := congrArg (fun x : ℤ => (x : ℝ)) he
    push_cast at he'
    rw [he']
    nlinarith
  have hT (ab : (Fin d → ℤ) × ℤ) (hab : ab ∈ facetEquations hP hPint) :
      ((T ab).card : ℝ) ≤ C ab * (k : ℝ) ^ (d - 1) := by
    obtain ⟨v, hv⟩ := (mem_facetEquations hP hPint (a := ab.1) (b := ab.2)).mp hab |>.1
    have hne : ∃ j : Fin d, ab.1 j ≠ 0 := by
      by_contra! h
      simp [h] at hv
    obtain ⟨j, hj⟩ := hne
    let L := Finset.Icc ((k : ℤ) * ab.2 - 2 * W ab) ((k : ℤ) * ab.2 + 2 * W ab)
    have hcard := normal_slab_card_le hj (T ab) (-(k : ℤ) * M) ((k : ℤ) * M) L (by
      intro z hz
      obtain ⟨hb, hl⟩ := Finset.mem_filter.mp hz
      refine ⟨fun i => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hb).1 i, (Finset.mem_Icc.mp hb).2 i⟩, ?_⟩
      apply Finset.mem_Icc.mpr
      have h := abs_le.mp hl
      constructor <;> linarith [h.1, h.2])
    have hL : (L.card : ℝ) = 4 * (W ab : ℝ) + 1 := by
      have hn := normalWidth_nonneg ab.1
      have he := Int.card_Icc_of_le _ _ (show (k : ℤ) * ab.2 - 2 * W ab ≤
        (k : ℤ) * ab.2 + 2 * W ab + 1 by dsimp [W]; linarith)
      have he' := congrArg (fun x : ℤ => (x : ℝ)) he
      push_cast at he'
      change (L.card : ℝ) = _ at he'
      linarith
    calc
      _ ≤ ((Finset.Icc (-(k : ℤ) * M) ((k : ℤ) * M)).card : ℝ) ^ (d - 1) * L.card := by
        exact_mod_cast hcard
      _ ≤ ((2 * (M : ℝ) + 1) * (k : ℝ)) ^ (d - 1) * L.card := by gcongr
      _ = _ := by rw [mul_pow, hL]; unfold C; ring
  have h := Finset.card_biUnion_le (s := facetEquations hP hPint) (t := T)
  have h' : ((facetStrip hP hPint M k).card : ℝ) ≤ ∑ ab ∈ facetEquations hP hPint, ((T ab).card : ℝ) :=
    by exact_mod_cast h
  rw [Finset.sum_mul]
  exact h'.trans (Finset.sum_le_sum hT)

private theorem cube_nonempty_not_margin_strip {d k : ℕ} (hk : k ≠ 0)
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) {M : ℤ} {z : Fin d → ℤ}
    (hb : z ∈ gridBox M k) (hx : (gridCube k z ∩ P).Nonempty) (hz : ¬ HasFacetMargin P k z) :
    z ∈ facetStrip hP hPint M k := by
  obtain ⟨x, hx, hxP⟩ := hx
  unfold HasFacetMargin at hz
  push Not at hz
  obtain ⟨a, b, hab, habz⟩ := hz
  have h₁ := (abs_le.mp (gridCube_normal_scaled_le hk a hx)).1
  have h₂ := mul_le_mul_of_nonneg_left (hab.2.1 x hxP) (show 0 ≤ (k : ℝ) by positivity)
  change (k : ℝ) * realNormal a x ≤ _ at h₂
  have h₃ := normalWidth_nonneg a
  rw [← normalWidth_cast] at h₁
  refine (mem_facetStrip hP hPint).mpr ⟨hb, a, b, hab, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith
  · have hh : (integerNormal a z : ℝ) - (k : ℝ) * (b : ℝ) ≤ 2 * (normalWidth a : ℝ) := by
      have h₃' : 0 ≤ (normalWidth a : ℝ) := by exact_mod_cast h₃
      linarith
    exact_mod_cast hh

private theorem facetMargin_shift_strip {d k : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) {M : ℤ} {z v : Fin d → ℤ} (hv : ∀ i, |v i| ≤ 1)
    (hb : z ∈ gridBox M k)
    (h : (HasFacetMargin P k z ∧ ¬ HasFacetMargin P k (z - v)) ∨
      (¬ HasFacetMargin P k z ∧ HasFacetMargin P k (z - v))) :
    z ∈ facetStrip hP hPint M k := by
  refine (mem_facetStrip hP hPint).mpr ⟨hb, ?_⟩
  rcases h with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · unfold HasFacetMargin at hn
    push Not at hn
    obtain ⟨a, b, hab, hn⟩ := hn
    have hh := hp a b hab
    rw [map_sub] at hn
    have hN := abs_le.mp (latticeNormal_bound_of_coords a v hv)
    have hw := normalWidth_nonneg a
    exact ⟨a, b, hab, abs_le.mpr ⟨by linarith [hN.1], by linarith⟩⟩
  · unfold HasFacetMargin at hn
    push Not at hn
    obtain ⟨a, b, hab, hn⟩ := hn
    have hh := hp a b hab
    rw [map_sub] at hh
    have hN := abs_le.mp (latticeNormal_bound_of_coords a v hv)
    have hw := normalWidth_nonneg a
    exact ⟨a, b, hab, abs_le.mpr ⟨by linarith, by linarith [hN.2]⟩⟩


private theorem abs_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) {ε : ℝ}
    (h : ∀ x ∈ s, |f x| ≤ ε) : |∑ x ∈ s, f x| ≤ (s.card : ℝ) * ε := by
  calc
    _ ≤ ∑ x ∈ s, |f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, ε := Finset.sum_le_sum h
    _ = _ := by simp

private theorem cell_error_sum_tendsto {d : ℕ} {P : Set (Point d)} (hP : IsLatticePolytope P)
    (hPint : (interior P).Nonempty) {g : Point d → ℝ} (hg : Continuous g)
    (hconc : ConcaveOn ℝ P g) {M : ℤ} (hM : 0 < M)
    (hbox : ∀ k : ℕ, k ≠ 0 → ∀ z, (gridCube k z ∩ P).Nonempty → z ∈ gridBox M k) :
    Tendsto (fun k : ℕ => (∑ z ∈ gridBox M k, cellIntegralError P k g z) /
      (k : ℝ) ^ (d - 1)) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hcard⟩ := facetStrip_card_le hP hPint (M := M + 1) (by omega)
  let A : ℝ := 2 * ((signedDirections d).card : ℝ) + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith [show 0 ≤ ((signedDirections d).card : ℝ) by positivity]
  let K : Set (Point d) := Metric.closedBall 0 ((M : ℝ) + 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hU := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hg.continuousOn)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η : ℝ := ε / (2 * A * (C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hclose⟩ := hU η hη
  have hconv := (tendsto_order.mp (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))).2 δ hδ
  filter_upwards [eventually_ne_atTop (0 : ℕ), hconv] with k hk hkδ
  have hkpos : 0 < (k : ℝ) := by positivity
  have hk₁ : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hk₁' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  let s : Finset (Fin d → ℤ) := gridBox M k
  let U := facetStrip hP hPint (M + 1) k
  let G := s.filter (HasFacetMargin P k)
  let N := s.filter (fun z => ¬ HasFacetMargin P k z)
  let B := N.filter (fun z => (gridCube k z ∩ P).Nonempty)
  let e := cellIntegralError P k g
  let f := g ∘ gridCenter k
  have hG (z : Fin d → ℤ) : z ∈ G ↔ HasFacetMargin P k z := by
    refine ⟨fun hz => (Finset.mem_filter.mp hz).2, fun hz => Finset.mem_filter.mpr ⟨?_, hz⟩⟩
    apply hbox k hk z
    refine ⟨gridCenter k z, gridCenter_mem_gridCube k z, ?_⟩
    simpa using margin_mem hk hP hPint hz (u := 0) (by simp)
  have hUbox (z : Fin d → ℤ) (hz : z ∈ s) (v : Fin d → ℤ) (hv : ∀ i, |v i| ≤ 1) :
      z + v ∈ gridBox (M + 1) k := by
    apply gridBox_mem.mpr
    intro i
    have hh := (abs_add_le (z i) (v i)).trans (add_le_add (gridBox_mem.mp hz i) (hv i))
    rw [mul_add, mul_one]
    exact hh.trans (add_le_add_right hk₁ _)
  have hKcenter (z : Fin d → ℤ) (hz : z ∈ gridBox (M + 1) k) : gridCenter k z ∈ K := by
    change dist (gridCenter k z) 0 ≤ _
    rw [dist_zero_right]
    have h := gridCenter_norm_le hk (show 0 ≤ M + 1 by omega) hz
    push_cast at h
    linarith
  have hUinc (z v : Fin d → ℤ) (hz : z ∈ gridBox (M + 1) k) (hv : ∀ i, |v i| ≤ 1) :
      |f z - f (z - v)| ≤ η := by
    have hdist : dist (gridCenter k z) (gridCenter k (z - v)) ≤ 1 / (k : ℝ) := by
      simpa only [sub_add_cancel] using gridCenter_shift_dist hk (z - v) v hv
    have hw : gridCenter k (z - v) ∈ K := by
      change dist (gridCenter k (z - v)) 0 ≤ _
      have h := gridCenter_norm_le hk (show 0 ≤ M + 1 by omega) hz
      have h₁ : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_iff₀ hkpos).mpr (by linarith)
      have h₂ := dist_triangle (gridCenter k (z - v)) (gridCenter k z) 0
      rw [dist_comm (gridCenter k (z - v)) (gridCenter k z), dist_zero_right (gridCenter k z)] at h₂
      push_cast at h
      linarith
    exact le_of_lt (by simpa only [f, Function.comp_apply, Real.dist_eq] using
      (hclose _ (hKcenter z hz) _ hw (hdist.trans_lt hkδ)))
  have hBad (z : Fin d → ℤ) (hz : z ∈ B) : |e z| ≤ η := by
    have hzs : z ∈ s := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
    refine abs_cellIntegralError_le hk P g z hη.le (fun x hx => ?_)
      (latticePolytope_isCompact hP).measurableSet
    have hzK := hKcenter z (by simpa using hUbox z hzs 0 (by simp))
    have hdist := gridCube_dist_le hx.1
    have hkr : meshRadius k ≤ 1 / (k : ℝ) := by
      rw [meshRadius_eq hk]
      exact div_le_div_of_nonneg_right (by norm_num) hkpos.le
    have hxK : x ∈ K := by
      change dist x 0 ≤ _
      have hh := gridCenter_norm_le hk hM.le hzs
      have h₁ : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_iff₀ hkpos).mpr (by linarith)
      have h₂ := dist_triangle x (gridCenter k z) 0
      rw [dist_zero_right (gridCenter k z)] at h₂
      linarith
    exact le_of_lt (by simpa only [Real.dist_eq] using
      (hclose _ hzK _ hxK ((dist_comm _ _).trans_le (hdist.trans hkr) |>.trans_lt hkδ)))
  have hBU : B ⊆ U := by
    intro z hz
    obtain ⟨hn, hmeet⟩ := Finset.mem_filter.mp hz
    obtain ⟨hs, hng⟩ := Finset.mem_filter.mp hn
    apply cube_nonempty_not_margin_strip hk hP hPint _ hmeet hng
    simpa using hUbox z hs 0 (by simp)
  have hdecomp : (∑ z ∈ s, e z) = (∑ z ∈ G, e z) + ∑ z ∈ B, e z := by
    have hpart : (∑ z ∈ G, e z) + ∑ z ∈ N, e z = ∑ z ∈ s, e z :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    rw [← hpart]
    congr 1
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have hempty : gridCube k z ∩ P = ∅ :=
      not_nonempty_iff_eq_empty.mp (fun h => hn (Finset.mem_filter.mpr ⟨hz, h⟩))
    simp [e, cellIntegralError, hempty]
  let D (v z : Fin d → ℤ) := 2 * f z - f (z - v) - f (z + v)
  have hD (v : Fin d → ℤ) (hv : v ∈ signedDirections d) :
      (∑ z ∈ G, D v z) ≤ 2 * (U.card : ℝ) * η := by
    have hv' (i : Fin d) : |v i| ≤ 1 := by
      rcases mem_signedDirections.mp hv i with h | h <;> norm_num [h]
    let T := G.map (Equiv.addRight v).toEmbedding
    have hT (z : Fin d → ℤ) : z ∈ T ↔ HasFacetMargin P k (z - v) := by
      rw [← hG]
      refine ⟨?_, ?_⟩
      · rintro hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
        simpa using hw
      · intro hz
        exact Finset.mem_map.mpr ⟨z - v, hz, by simp⟩
    have hTU (z : Fin d → ℤ) (hz : z ∈ G \ T ∨ z ∈ T \ G) : z ∈ U := by
      apply facetMargin_shift_strip hP hPint hv'
      · rcases hz with hz | hz
        · have hzs := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1
          simpa using hUbox z hzs 0 (by simp)
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp hz).1
          exact hUbox _ (Finset.mem_filter.mp hw).1 _ hv'
      · simpa only [Finset.mem_sdiff, hG, hT, and_comm] using hz
    have hbound (Q : Finset (Fin d → ℤ)) (hQ : Q ⊆ U) :
        |∑ z ∈ Q, (f z - f (z - v))| ≤ (U.card : ℝ) * η :=
      (abs_sum_le_card_mul Q _ (fun z hz =>
        hUinc z v ((mem_facetStrip hP hPint).mp (hQ hz)).1 hv')).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hQ) hη.le)
    have h₁ := hbound (G \ T) (fun _ hz => hTU _ (Or.inl hz))
    have h₂ := hbound (T \ G) (fun _ hz => hTU _ (Or.inr hz))
    have heq := sum_centered_secondDiff G v f
    change (∑ z ∈ G, D v z) = _ at heq
    rw [heq]
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  have hposG : 0 ≤ ∑ z ∈ G, e z := Finset.sum_nonneg fun z hz =>
    (margin_cellIntegralError hk hP hPint hconc hg ((hG z).mp hz)).1
  have hsumG : 2 * (∑ z ∈ G, e z) ≤ (signedDirections d).card * (2 * (U.card : ℝ) * η) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ z ∈ G, ∑ v ∈ signedDirections d, D v z :=
        Finset.sum_le_sum fun z hz => (margin_cellIntegralError hk hP hPint hconc hg ((hG z).mp hz)).2
      _ = ∑ v ∈ signedDirections d, ∑ z ∈ G, D v z := Finset.sum_comm
      _ ≤ ∑ _ ∈ signedDirections d, (2 * (U.card : ℝ) * η) := Finset.sum_le_sum hD
      _ = _ := by simp
  have hsumB := (abs_sum_le_card_mul B e hBad).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hBU :
      (B.card : ℝ) ≤ (U.card : ℝ)) hη.le)
  have hbound : |∑ z ∈ s, e z| ≤ A * ((U.card : ℝ) * η) := by
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hposG]
    unfold A
    nlinarith [mul_nonneg (show 0 ≤ ((signedDirections d).card : ℝ) by positivity)
      (mul_nonneg (show 0 ≤ (U.card : ℝ) by positivity) hη.le)]
  have hpow : 0 < (k : ℝ) ^ (d - 1) := by positivity
  change dist ((∑ z ∈ s, e z) / (k : ℝ) ^ (d - 1)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpow, div_lt_iff₀ hpow]
  refine hbound.trans_lt ?_
  have hrate : A * ((U.card : ℝ) * η) ≤ (A * (C * η)) * (k : ℝ) ^ (d - 1) := by
    calc
      _ ≤ A * ((C * (k : ℝ) ^ (d - 1)) * η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcard k hk) hη.le) (by linarith)
      _ = _ := by ring
  refine hrate.trans_lt ((mul_lt_mul_iff_of_pos_right hpow).mpr ?_)
  have hden : 0 < 2 * A * (C + 1) := by positivity
  have hηden : η * (2 * A * (C + 1)) = ε := div_mul_cancel₀ _ hden.ne'
  have hAη : 0 < A * η := mul_pos (by linarith) hη
  nlinarith only [hηden, hAη, hε]


private theorem boundaryCellWeight_eq_zero_of_empty {d k : ℕ} {P : Set (Point d)}
    {z : Fin d → ℤ} (h : gridCube k z ∩ P = ∅) : boundaryCellWeight P k z = 0 := by
  have hc : gridCenter k z ∉ P := by
    intro hp
    have : gridCenter k z ∈ gridCube k z ∩ P := ⟨gridCenter_mem_gridCube k z, hp⟩
    simpa [h] using this
  simp [boundaryCellWeight, indicator_of_notMem hc, h]

private theorem boundaryCellWeight_eq_zero_of_subset {d k : ℕ} (hk : k ≠ 0)
    {P : Set (Point d)} {z : Fin d → ℤ} (h : gridCube k z ⊆ P) :
    boundaryCellWeight P k z = 0 := by
  rw [boundaryCellWeight, indicator_of_mem (h (gridCenter_mem_gridCube k z)),
    inter_eq_left.mpr h, cube_mass_mul_pow hk, sub_self]

private theorem abs_boundaryCellWeight_le_one {d k : ℕ} (hk : k ≠ 0)
    (P : Set (Point d)) (z : Fin d → ℤ) : |boundaryCellWeight P k z| ≤ 1 := by
  have hc : IsCompact (gridCube k z) := isCompact_Icc
  have hm := measureReal_mono (μ := (volume : Measure (Point d))) (s₁ := gridCube k z ∩ P)
    inter_subset_left hc.measure_ne_top
  have hp := mul_le_mul_of_nonneg_left hm (show 0 ≤ (k : ℝ) ^ d by positivity)
  rw [cube_mass_mul_pow hk] at hp
  have hn : 0 ≤ (k : ℝ) ^ d * (volume : Measure (Point d)).real (gridCube k z ∩ P) :=
    mul_nonneg (by positivity) measureReal_nonneg
  rw [boundaryCellWeight, abs_le]
  by_cases hx : gridCenter k z ∈ P
  · rw [indicator_of_mem hx]
    constructor <;> linarith
  · rw [indicator_of_notMem hx]
    constructor <;> linarith

private noncomputable def nearFacets {d : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) (k : ℕ) (z : Fin d → ℤ) :
    Finset ((Fin d → ℤ) × ℤ) := (facetEquations hP hPint).filter fun ab =>
  |integerNormal ab.1 z - (k : ℤ) * ab.2| ≤ normalWidth ab.1

private noncomputable def assignedBoundaryWeight {d : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty) (k : ℕ) (z : Fin d → ℤ)
    (ab : (Fin d → ℤ) × ℤ) : ℝ := by
  classical
  let A := nearFacets hP hPint k z
  exact if ab ∈ A then boundaryCellWeight P k z / (A.card : ℝ) else 0

private theorem abs_assignedBoundaryWeight_le_one {d k : ℕ} (hk : k ≠ 0)
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    (z : Fin d → ℤ) (ab : (Fin d → ℤ) × ℤ) :
    |assignedBoundaryWeight hP hPint k z ab| ≤ 1 := by
  classical
  unfold assignedBoundaryWeight
  dsimp only
  split
  next h =>
    have hc : (1 : ℝ) ≤ ((nearFacets hP hPint k z).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨ab, h⟩
    have hc' : 0 < ((nearFacets hP hPint k z).card : ℝ) := by linarith
    rw [abs_div, abs_of_pos hc', div_le_iff₀ hc', one_mul]
    exact (abs_boundaryCellWeight_le_one hk P z).trans hc
  next => simp

private theorem gridCube_rel_halfspace_of_not_near {d k : ℕ} (hk : k ≠ 0)
    (a z : Fin d → ℤ) (b : ℤ) (h : ¬ |integerNormal a z - (k : ℤ) * b| ≤ normalWidth a) :
    gridCube k z ⊆ {x | realNormal a x ≤ (b : ℝ)} ∨
      gridCube k z ∩ {x | realNormal a x ≤ (b : ℝ)} = ∅ := by
  rw [abs_le, not_and_or] at h
  have hw : 0 ≤ (normalWidth a : ℝ) := by exact_mod_cast normalWidth_nonneg a
  rcases h with h | h
  · left
    apply gridCube_subset_halfspace_of_layer_le hk
    have hh : (integerNormal a z : ℝ) - (k : ℝ) * (b : ℝ) < -(normalWidth a : ℝ) := by
      exact_mod_cast lt_of_not_ge h
    rw [← normalWidth_cast]
    linarith
  · right
    apply gridCube_inter_halfspace_eq_empty_of_layer_lt hk
    have hh : (normalWidth a : ℝ) < (integerNormal a z : ℝ) - (k : ℝ) * (b : ℝ) := by
      exact_mod_cast lt_of_not_ge h
    rw [← normalWidth_cast]
    linarith

private theorem sum_assignedBoundaryWeight {d k : ℕ} (hk : k ≠ 0)
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    (z : Fin d → ℤ) :
    (∑ ab ∈ facetEquations hP hPint, assignedBoundaryWeight hP hPint k z ab) =
      boundaryCellWeight P k z := by
  classical
  let A := nearFacets hP hPint k z
  unfold assignedBoundaryWeight
  change (∑ ab ∈ facetEquations hP hPint,
    if ab ∈ A then boundaryCellWeight P k z / (A.card : ℝ) else 0) = _
  rw [← Finset.sum_filter]
  have hfilter : (facetEquations hP hPint).filter (fun ab => ab ∈ A) = A :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  rw [hfilter, Finset.sum_const, nsmul_eq_mul]
  by_cases hA : A.Nonempty
  · have hAn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_ne_zero
    field_simp
  · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    have hd (a : Fin d → ℤ) (b : ℤ) (hab : IsFacetEquation P a b) :
        gridCube k z ⊆ {x | realNormal a x ≤ (b : ℝ)} ∨
          gridCube k z ∩ {x | realNormal a x ≤ (b : ℝ)} = ∅ := by
      apply gridCube_rel_halfspace_of_not_near hk
      intro h
      have hn : (a, b) ∈ A := Finset.mem_filter.mpr ⟨(mem_facetEquations hP hPint).mpr hab, h⟩
      simpa [hAe] using hn
    by_cases h : gridCube k z ⊆ P
    · rw [boundaryCellWeight_eq_zero_of_subset hk h]
      simp
    · obtain ⟨x, hx, hxP⟩ := Set.not_subset.mp h
      have hf := mt ((facet_halfspace_representation hP hPint x).mpr) hxP
      push Not at hf
      obtain ⟨a, b, hab, hxab⟩ := hf
      have hempty := (hd a b hab).resolve_left (fun h => hxab.not_ge (h hx))
      have hC : gridCube k z ∩ P = ∅ := Set.eq_empty_of_subset_empty
        (hempty ▸ inter_subset_inter_right _ (hab.2.1))
      rw [boundaryCellWeight_eq_zero_of_empty hC]
      simp

private theorem assignedBoundaryWeight_eq_layer_of_unique {d k : ℕ} (hk : k ≠ 0)
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    (a z : Fin d → ℤ) (b : ℤ) (hA : nearFacets hP hPint k z = {(a, b)})
    (hhalf : ∀ a' b', IsFacetEquation P a' b' → (a', b') ≠ (a, b) →
      gridCube k z ⊆ {x | realNormal a' x ≤ (b' : ℝ)}) :
    assignedBoundaryWeight hP hPint k z (a, b) =
      layerWeight (normalDistribution a) (integerNormal a z - (k : ℤ) * b) := by
  classical
  have hab : IsFacetEquation P a b := by
    have hm : (a, b) ∈ nearFacets hP hPint k z := by simp [hA]
    exact (mem_facetEquations hP hPint).mp (Finset.mem_filter.mp hm).1
  let H : Set (Point d) := {x | realNormal a x ≤ (b : ℝ)}
  have he : gridCube k z ∩ P = gridCube k z ∩ H := by
    ext x
    refine ⟨fun hx => ⟨hx.1, hab.2.1 x hx.2⟩, fun hx => ⟨hx.1, ?_⟩⟩
    apply (facet_halfspace_representation hP hPint x).mpr
    intro a' b' hab'
    by_cases hh : (a', b') = (a, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      exact hx.2
    · exact hhalf a' b' hab' hh hx.1
  have hc : gridCenter k z ∈ P ↔ gridCenter k z ∈ H := by
    have h := Set.ext_iff.mp he (gridCenter k z)
    exact ⟨fun hp => (h.mp ⟨gridCenter_mem_gridCube k z, hp⟩).2,
      fun hp => (h.mpr ⟨gridCenter_mem_gridCube k z, hp⟩).2⟩
  unfold assignedBoundaryWeight
  dsimp only
  rw [hA]
  simp only [Finset.mem_singleton, if_pos, Finset.card_singleton, Nat.cast_one, div_one]
  rw [← boundaryCellWeight_halfspace hk]
  unfold boundaryCellWeight
  change _ = H.indicator (fun _ => 1) (gridCenter k z) -
    (k : ℝ) ^ d * volume.real (gridCube k z ∩ H)
  simp only [he, indicator, hc]

private noncomputable def hyperplaneChartLinear {d : ℕ} (a : Fin d → ℤ) (j : Fin d) :
    ({i : Fin d // i ≠ j} → ℝ) →ₗ[ℝ] Point d where
  toFun := hyperplaneChartReal a 0 j
  map_add' x y := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [hyperplaneChartReal, dif_neg (not_not_intro rfl), zero_sub, Pi.add_apply,
        mul_add, Finset.sum_add_distrib, neg_add, add_div]
    · simp [hyperplaneChartReal, hi]
  map_smul' r y := by
    funext i
    by_cases hi : i = j
    · subst i
      simp only [hyperplaneChartReal, dif_neg (not_not_intro rfl), zero_sub,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h : (∑ l : {i : Fin d // i ≠ j}, (a l.val : ℝ) * (r * y l)) =
          r * ∑ l : {i : Fin d // i ≠ j}, (a l.val : ℝ) * y l := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ring
      rw [h]
      ring
    · simp [hyperplaneChartReal, hi]

private theorem hyperplaneChartReal_eq_add {d : ℕ} (a : Fin d → ℤ) (c : ℝ) (j : Fin d)
    (y : {i : Fin d // i ≠ j} → ℝ) :
    hyperplaneChartReal a c j y =
      hyperplaneChartReal a c j 0 + hyperplaneChartLinear a j y := by
  funext i
  by_cases hi : i = j
  · subst i
    simp only [hyperplaneChartLinear, LinearMap.coe_mk, AddHom.coe_mk, hyperplaneChartReal,
      dif_neg (not_not_intro rfl), Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, Pi.add_apply]
    ring
  · simp [hyperplaneChartLinear, hyperplaneChartReal, hi]

private theorem hyperplaneChart_otherLevel_null {d : ℕ} {P : Set (Point d)}
    (hPint : (interior P).Nonempty) {a a' : Fin d → ℤ} {b b' : ℤ} {j : Fin d} (hj : a j ≠ 0)
    (ha : IsFacetEquation P a b) (ha' : IsFacetEquation P a' b')
    (hne : (a', b') ≠ (a, b)) :
    volume {y : {i : Fin d // i ≠ j} → ℝ |
      realNormal a' (hyperplaneChartReal a b j y) = (b' : ℝ)} = 0 := by
  let L := (realNormal a').comp (hyperplaneChartLinear a j)
  let c := realNormal a' (hyperplaneChartReal a b j 0)
  have he (y : {i : Fin d // i ≠ j} → ℝ) :
      realNormal a' (hyperplaneChartReal a b j y) = c + L y := by
    rw [hyperplaneChartReal_eq_add, map_add]
    rfl
  have hs : {y : {i : Fin d // i ≠ j} → ℝ |
      realNormal a' (hyperplaneChartReal a b j y) = (b' : ℝ)} = L ⁻¹' {(b' : ℝ) - c} := by
    ext y
    change realNormal a' (hyperplaneChartReal a b j y) = (b' : ℝ) ↔ L y = (b' : ℝ) - c
    rw [he]
    constructor <;> intro h <;> linarith
  rw [hs]
  by_cases h : L = 0
  · have hbc : c ≠ (b' : ℝ) := by
      intro hbc
      have hinc : supportingHyperplane a b ⊆ supportingHyperplane a' b' := by
        intro x hx
        have heq : hyperplaneChartReal a b j (fun i => x i) = x := by
          change realNormal a x = (b : ℝ) at hx
          rw [← hx, hyperplaneChartReal_projection hj]
        change realNormal a' x = (b' : ℝ)
        rw [← heq, he, h, LinearMap.zero_apply, add_zero, hbc]
      obtain ⟨hae, hbe⟩ := facet_equation_unique hPint ha ha' hinc
      exact hne (Prod.ext hae.symm hbe.symm)
    have hpre : L ⁻¹' {(b' : ℝ) - c} = ∅ := by
      ext y
      change L y = (b' : ℝ) - c ↔ False
      rw [h, LinearMap.zero_apply, iff_false]
      intro hz
      apply hbc
      linarith
    rw [hpre, measure_empty]
  · have hsur : Function.Surjective L := by
      have hh : ∃ y, L y ≠ 0 := by
        by_contra! hn
        exact h (LinearMap.ext hn)
      obtain ⟨y, hy⟩ := hh
      intro t
      exact ⟨(t / L y) • y, by simp [hy]⟩
    obtain ⟨u, -, hu⟩ := L.exists_map_addHaar_eq_smul_addHaar volume volume hsur
    rw [← Measure.map_apply L.continuous_of_finiteDimensional.measurable
      (measurableSet_singleton _), hu]
    simp

private noncomputable def residueFiberEquiv {d : ℕ} (a : Fin d → ℤ) (j : Fin d)
    (hsur : Function.Surjective (residueNormal a j)) (c : ℤ) :
    {r // residueNormal a j r = 0} ≃ {r // residueNormal a j r = (c : ZMod (a j).natAbs)} := by
  let t := (hsur (c : ZMod (a j).natAbs)).choose
  have ht := (hsur (c : ZMod (a j).natAbs)).choose_spec
  exact
    { toFun := fun r => ⟨r.val + t, by rw [map_add, r.property, zero_add, ht]⟩
      invFun := fun r => ⟨r.val - t, by rw [map_sub, r.property, ht, sub_self]⟩
      left_inv := fun r => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun r => Subtype.ext (sub_add_cancel _ _) }

private noncomputable def normalLayerEquiv {d : ℕ} {a : Fin d → ℤ} {j : Fin d}
    (hj : a j ≠ 0) (hsur : Function.Surjective (residueNormal a j)) (c : ℤ) :
    ({r // residueNormal a j r = 0} × ({i : Fin d // i ≠ j} → ℤ)) ≃
      {z : Fin d → ℤ // integerNormal a z = c} := by
  letI : NeZero (a j).natAbs := ⟨Int.natAbs_ne_zero.mpr hj⟩
  refine (Equiv.prodCongr (residueFiberEquiv a j hsur c) (Equiv.refl _)).trans
    (Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
      ((gridResidueEquiv _ (a j).natAbs).subtypeEquiv ?_ |>.trans
        (normalLayerProjectionEquiv hj c).symm))
  rintro ⟨r, u⟩
  change residueNormal a j r = _ ↔ residueNormal a j
    (fun i => (gridFromResidue r u i : ZMod (a j).natAbs)) = _
  rw [gridFromResidue_cast]

private theorem normalLayerEquiv_proj {d : ℕ} {a : Fin d → ℤ} {j : Fin d}
    (hj : a j ≠ 0) (hsur : Function.Surjective (residueNormal a j)) (c : ℤ)
    (r : {r // residueNormal a j r = 0}) (u : {i : Fin d // i ≠ j} → ℤ)
    (i : {i : Fin d // i ≠ j}) :
    (normalLayerEquiv hj hsur c (r, u)).val i =
      gridFromResidue (residueFiberEquiv a j hsur c r).val u i := by
  unfold normalLayerEquiv
  change ((normalLayerProjectionEquiv hj c)
    ((normalLayerProjectionEquiv hj c).symm _)).val i = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem normalLayer_sample_proj_bound {d k : ℕ} (hk : k ≠ 0)
    {a : Fin d → ℤ} {j : Fin d} (hj : a j ≠ 0)
    (hsur : Function.Surjective (residueNormal a j)) (c : ℤ)
    (r : {r // residueNormal a j r = 0}) (x : {i : Fin d // i ≠ j} → ℝ) :
    let m : ℝ := (a j).natAbs
    let z := (normalLayerEquiv hj hsur c (r, roundingIndex ((k : ℝ) / m) x)).val
    ∀ i : {i : Fin d // i ≠ j}, |gridCenter k z i - x i| ≤ (3 * m / 2) / (k : ℝ) := by
  letI : NeZero (a j).natAbs := ⟨Int.natAbs_ne_zero.mpr hj⟩
  dsimp only
  intro i
  let m : ℝ := (a j).natAbs
  let u := roundingIndex ((k : ℝ) / m) x
  let t : ZMod (a j).natAbs := (residueFiberEquiv a j hsur c r).val i
  have hm : 0 < m := by
    dsimp [m]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (a j).natAbs)
  have hk' : 0 < (k : ℝ) := by positivity
  have ht : (t.val : ℝ) ≤ m := by
    have hh := t.val_lt
    change (t.val : ℝ) ≤ ((a j).natAbs : ℝ)
    exact_mod_cast hh.le
  have ht0 : 0 ≤ (t.val : ℝ) := by positivity
  rw [gridCenter_coord, normalLayerEquiv_proj]
  change |(((a j).natAbs : ℤ) * u i + t.val : ℤ) / (k : ℝ) - x i| ≤ _
  push_cast only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have he : (m * (u i : ℝ) + (t.val : ℝ)) / (k : ℝ) - x i =
      (m * ((u i : ℝ) - (k : ℝ) / m * x i) + (t.val : ℝ)) / (k : ℝ) := by
    field_simp
    <;> ring
  change |(m * (u i : ℝ) + (t.val : ℝ)) / (k : ℝ) - x i| ≤ _
  rw [he, abs_div, abs_of_pos hk']
  apply (div_le_div_iff_of_pos_right hk').mpr
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos hm, abs_of_nonneg ht0]
  have hh := mul_le_mul_of_nonneg_left (roundingIndex_error ((k : ℝ) / m) x i) hm.le
  change m * |(u i : ℝ) - (k : ℝ) / m * x i| ≤ _ at hh
  change m * |(u i : ℝ) - (k : ℝ) / m * x i| + (t.val : ℝ) ≤ 3 * m / 2
  linarith


private theorem eventually_layer_lt {d : ℕ} {z : ℕ → Fin d → ℤ} {x : Point d}
    (hz : Tendsto (fun k => gridCenter k (z k)) atTop (𝓝 x))
    (a : Fin d → ℤ) (b : ℤ) (hx : realNormal a x < (b : ℝ)) :
    ∀ᶠ k in atTop, integerNormal a (z k) - (k : ℤ) * b < -(normalWidth a) := by
  have h := ((realNormal a).continuous_of_finiteDimensional.continuousAt.tendsto.comp hz).add
    (tendsto_const_div_atTop_nhds_zero_nat (normalWidth a : ℝ))
  rw [add_zero] at h
  filter_upwards [eventually_ne_atTop (0 : ℕ), (tendsto_order.mp h).2 _ hx] with k hk hkx
  have hp : 0 < (k : ℝ) := by positivity
  change realNormal a (gridCenter k (z k)) + (normalWidth a : ℝ) / (k : ℝ) < _ at hkx
  rw [realNormal_gridCenter, ← add_div, div_lt_iff₀ hp] at hkx
  have hr : (integerNormal a (z k) : ℝ) - (k : ℝ) * (b : ℝ) < -(normalWidth a : ℝ) := by
    linarith [mul_comm (k : ℝ) (b : ℝ)]
  exact_mod_cast hr

private theorem eventually_layer_gt {d : ℕ} {z : ℕ → Fin d → ℤ} {x : Point d}
    (hz : Tendsto (fun k => gridCenter k (z k)) atTop (𝓝 x))
    (a : Fin d → ℤ) (b : ℤ) (hx : (b : ℝ) < realNormal a x) :
    ∀ᶠ k in atTop, normalWidth a < integerNormal a (z k) - (k : ℤ) * b := by
  have h := ((realNormal a).continuous_of_finiteDimensional.continuousAt.tendsto.comp hz).sub
    (tendsto_const_div_atTop_nhds_zero_nat (normalWidth a : ℝ))
  rw [sub_zero] at h
  filter_upwards [eventually_ne_atTop (0 : ℕ), (tendsto_order.mp h).1 _ hx] with k hk hkx
  have hp : 0 < (k : ℝ) := by positivity
  change (b : ℝ) < realNormal a (gridCenter k (z k)) - (normalWidth a : ℝ) / (k : ℝ) at hkx
  rw [realNormal_gridCenter, ← sub_div, lt_div_iff₀ hp] at hkx
  have hr : (normalWidth a : ℝ) < (integerNormal a (z k) : ℝ) - (k : ℝ) * (b : ℝ) := by
    linarith [mul_comm (k : ℝ) (b : ℝ)]
  exact_mod_cast hr

private theorem assignedBoundaryWeight_eventually {d : ℕ} {P : Set (Point d)}
    (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    {a : Fin d → ℤ} {b m : ℤ} (hab : IsFacetEquation P a b) (hm : |m| ≤ normalWidth a)
    {z : ℕ → Fin d → ℤ} {x : Point d}
    (hz : Tendsto (fun k => gridCenter k (z k)) atTop (𝓝 x))
    (hlevel : ∀ᶠ k in atTop, integerNormal a (z k) - (k : ℤ) * b = m)
    (hother : ∀ a' b', IsFacetEquation P a' b' → (a', b') ≠ (a, b) →
      realNormal a' x ≠ (b' : ℝ)) :
    ∀ᶠ k in atTop, assignedBoundaryWeight hP hPint k (z k) (a, b) =
      P.indicator (fun _ => layerWeight (normalDistribution a) m) x := by
  classical
  by_cases hx : x ∈ P
  · have hev : ∀ᶠ k in atTop, ∀ ab ∈ facetEquations hP hPint, ab ≠ (a, b) →
        integerNormal ab.1 (z k) - (k : ℤ) * ab.2 < -(normalWidth ab.1) := by
      rw [Filter.eventually_all_finset]
      rintro ⟨a', b'⟩ hab'
      by_cases he : (a', b') = (a, b)
      · exact Eventually.of_forall fun _ hn => (hn he).elim
      · have hf := (mem_facetEquations hP hPint).mp hab'
        exact (eventually_layer_lt hz a' b' (lt_of_le_of_ne (hf.2.1 x hx)
          (hother a' b' hf he))).mono fun _ h _ => h
    filter_upwards [eventually_ne_atTop (0 : ℕ), hlevel, hev] with k hk hkl hv
    have hA : nearFacets hP hPint k (z k) = {(a, b)} := by
      ext ab
      simp only [nearFacets, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hw⟩
        by_contra! hn
        exact (not_lt_of_ge (abs_le.mp hw).1) (hv ab hf hn)
      · rintro rfl
        exact ⟨(mem_facetEquations hP hPint).mpr hab, hkl.symm ▸ hm⟩
    rw [assignedBoundaryWeight_eq_layer_of_unique hk hP hPint a (z k) b hA, hkl,
      indicator_of_mem hx]
    intro a' b' hf hne
    apply gridCube_subset_halfspace_of_layer_le hk
    have hh : (integerNormal a' (z k) : ℝ) - (k : ℝ) * (b' : ℝ) < -(normalWidth a' : ℝ) :=
      by exact_mod_cast hv (a', b') ((mem_facetEquations hP hPint).mpr hf) hne
    rw [← normalWidth_cast]
    have hW : 0 ≤ (normalWidth a' : ℝ) := by exact_mod_cast normalWidth_nonneg a'
    linarith
  · have hfail := mt ((facet_halfspace_representation hP hPint x).mpr) hx
    push Not at hfail
    obtain ⟨a', b', hf, hx'⟩ := hfail
    filter_upwards [eventually_ne_atTop (0 : ℕ), eventually_layer_gt hz a' b' hx'] with k hk hv
    have hC : gridCube k (z k) ∩ P = ∅ := by
      apply eq_empty_of_subset_empty
      have he := gridCube_inter_halfspace_eq_empty_of_layer_lt hk a' b' (z k) (by
        have hh : (normalWidth a' : ℝ) < (integerNormal a' (z k) : ℝ) - (k : ℝ) * (b' : ℝ) :=
          by exact_mod_cast hv
        rw [← normalWidth_cast]
        have hW : 0 ≤ (normalWidth a' : ℝ) := by exact_mod_cast normalWidth_nonneg a'
        linarith)
      rw [← he]
      exact inter_subset_inter_right _ hf.2.1
    simp [assignedBoundaryWeight, boundaryCellWeight_eq_zero_of_empty hC, indicator_of_notMem hx]

private theorem normalLayer_center_tendsto {d : ℕ}
    {a : Fin d → ℤ} {j : Fin d} (hj : a j ≠ 0)
    (hsur : Function.Surjective (residueNormal a j)) (b m : ℤ)
    (r : {r // residueNormal a j r = 0}) (x : {i : Fin d // i ≠ j} → ℝ) :
    let z (k : ℕ) := (normalLayerEquiv hj hsur ((k : ℤ) * b + m)
      (r, roundingIndex ((k : ℝ) / (a j).natAbs) x)).val
    Tendsto (fun k => gridCenter k (z k)) atTop (𝓝 (hyperplaneChartReal a b j x)) := by
  dsimp only
  let z (k : ℕ) := (normalLayerEquiv hj hsur ((k : ℤ) * b + m)
    (r, roundingIndex ((k : ℝ) / (a j).natAbs) x)).val
  let y (k : ℕ) : {i : Fin d // i ≠ j} → ℝ := fun i => gridCenter k (z k) i
  have hy : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := (tendsto_order.mp
      (tendsto_const_div_atTop_nhds_zero_nat (3 * ((a j).natAbs : ℝ) / 2))).2 ε hε
    filter_upwards [eventually_ne_atTop (0 : ℕ), h] with k hk hkε
    rw [Real.dist_eq]
    exact (normalLayer_sample_proj_bound hk hj hsur _ r x i).trans_lt hkε
  have hc : Tendsto (fun k : ℕ => (b : ℝ) + (m : ℝ) / (k : ℝ)) atTop (𝓝 (b : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ))
  refine ((hyperplaneChartReal_continuous a j).continuousAt.tendsto.comp
    (hc.prodMk_nhds hy)).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
  have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hnorm : realNormal a (gridCenter k (z k)) = (b : ℝ) + (m : ℝ) / (k : ℝ) := by
    have h : integerNormal a (z k) = (k : ℤ) * b + m :=
      (normalLayerEquiv hj hsur _ (r, roundingIndex ((k : ℝ) / (a j).natAbs) x)).property
    rw [realNormal_gridCenter, h, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div, mul_comm (k : ℝ),
      mul_div_cancel_right₀ _ hkn]
  change hyperplaneChartReal a ((b : ℝ) + (m : ℝ) / (k : ℝ)) j (y k) = _
  rw [← hnorm]
  exact hyperplaneChartReal_projection hj (gridCenter k (z k))


private noncomputable def normalLayerSample {d : ℕ} {a : Fin d → ℤ} {j : Fin d}
    (hj : a j ≠ 0) (hsur : Function.Surjective (residueNormal a j))
    (b m : ℤ) (r : {r // residueNormal a j r = 0}) (k : ℕ)
    (x : {i : Fin d // i ≠ j} → ℝ) : Fin d → ℤ :=
  (normalLayerEquiv hj hsur ((k : ℤ) * b + m)
    (r, roundingIndex ((k : ℝ) / (a j).natAbs) x)).val

private theorem assigned_weight_sample_integral_tendsto {d : ℕ}
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    {g : Point d → ℝ} (hg : Continuous g) {a : Fin d → ℤ} {b m : ℤ} {j : Fin d}
    (hj : a j ≠ 0) (hab : IsFacetEquation P a b) (hm : |m| ≤ normalWidth a)
    (hsur : Function.Surjective (residueNormal a j)) (r : {r // residueNormal a j r = 0}) :
    Tendsto (fun k : ℕ => ∫ x,
      assignedBoundaryWeight hP hPint k (normalLayerSample hj hsur b m r k x) (a, b) *
        g (gridCenter k (normalLayerSample hj hsur b m r k x))) atTop
      (𝓝 (∫ x, P.indicator (fun _ => layerWeight (normalDistribution a) m)
        (hyperplaneChartReal a b j x) * g (hyperplaneChartReal a b j x))) := by
  classical
  let I := {i : Fin d // i ≠ j}
  let z := normalLayerSample hj hsur b m r
  let F (k : ℕ) (u : Fin d → ℤ) := assignedBoundaryWeight hP hPint k u (a, b) *
    g (gridCenter k u)
  let hc := latticePolytope_isCompact hP
  obtain ⟨M, hM, hbox⟩ := exists_gridCube_box hc
  let V := Metric.closedBall (0 : Point d) (M : ℝ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Point d) (M : ℝ)).exists_bound_of_continuousOn
    hg.continuousOn
  let Q := 3 * ((a j).natAbs : ℝ) / 2
  let K := Metric.closedBall (0 : I → ℝ) ((M : ℝ) + Q)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  change Tendsto (fun k : ℕ => ∫ x : I → ℝ, F k (z k x)) atTop _
  refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => max C 0) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun k => ?_
    let A (u : I → ℤ) := F k ((normalLayerEquiv hj hsur ((k : ℤ) * b + m) (r, u)).val)
    exact ((measurable_of_countable A).comp (roundingIndex_measurable _)).aestronglyMeasurable
  · filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
    apply ae_of_all
    intro x
    by_cases hmeet : (gridCube k (z k x) ∩ P).Nonempty
    · have hzbox : z k x ∈ gridBox M k := hbox k hk _ hmeet
      have hzn := gridCenter_norm_le hk hM.le hzbox
      have hzc : gridCenter k (z k x) ∈ V := by
        change dist (gridCenter k (z k x)) 0 ≤ _
        simpa only [dist_zero_right] using hzn
      have hxK : x ∈ K := by
        change dist x 0 ≤ (M : ℝ) + Q
        have hMr : 0 ≤ (M : ℝ) := by exact_mod_cast hM.le
        rw [dist_zero_right, pi_norm_le_iff_of_nonneg (add_nonneg hMr hQ)]
        intro i
        have hb := normalLayer_sample_proj_bound hk hj hsur ((k : ℤ) * b + m) r x i
        change |gridCenter k (z k x) i - x i| ≤ Q / (k : ℝ) at hb
        have hk₁ : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        have hb' : |x i - gridCenter k (z k x) i| ≤ Q := by
          rw [abs_sub_comm]
          exact hb.trans (div_le_self hQ hk₁)
        have hz' := (norm_le_pi_norm (gridCenter k (z k x)) i.val).trans hzn
        rw [Real.norm_eq_abs] at *
        have ht := abs_sub_le (x i) (gridCenter k (z k x) i) 0
        simp only [sub_zero] at ht
        linarith
      rw [indicator_of_mem hxK]
      change ‖assignedBoundaryWeight hP hPint k (z k x) (a, b) * g (gridCenter k (z k x))‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs (assignedBoundaryWeight _ _ _ _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_assignedBoundaryWeight_le_one hk hP hPint
        (z k x) (a, b))).trans ((hC _ hzc).trans (le_max_left _ _))
    · have he := boundaryCellWeight_eq_zero_of_empty (not_nonempty_iff_eq_empty.mp hmeet)
      have hf : F k (z k x) = 0 := by simp [F, assignedBoundaryWeight, he]
      rw [hf, norm_zero]
      by_cases hx : x ∈ K <;> simp [hx]
  · exact (integrable_indicator_iff hK.isClosed.measurableSet).mpr
      (integrableOn_const hK.measure_ne_top)
  · have hae : ∀ᵐ x : I → ℝ, ∀ ab ∈ facetEquations hP hPint, ab ≠ (a, b) →
        realNormal ab.1 (hyperplaneChartReal a b j x) ≠ (ab.2 : ℝ) := by
      rw [Filter.eventually_all_finset]
      rintro ⟨a', b'⟩ h'
      by_cases he : (a', b') = (a, b)
      · exact Eventually.of_forall fun _ hh => (hh he).elim
      · have hnull := hyperplaneChart_otherLevel_null hPint hj hab
          ((mem_facetEquations hP hPint).mp h') he
        have haen : ∀ᵐ x : I → ℝ, realNormal a' (hyperplaneChartReal a b j x) ≠ (b' : ℝ) := by
          rw [ae_iff]
          simpa only [not_not] using hnull
        exact haen.mono fun _ hh _ => hh
    filter_upwards [hae] with x hx
    have hz : Tendsto (fun k => gridCenter k (z k x)) atTop
        (𝓝 (hyperplaneChartReal a b j x)) :=
      normalLayer_center_tendsto hj hsur b m r x
    have hlevel : ∀ᶠ k in atTop, integerNormal a (z k x) - (k : ℤ) * b = m :=
      Eventually.of_forall fun k => by
        change integerNormal a (normalLayerSample hj hsur b m r k x) - (k : ℤ) * b = m
        unfold normalLayerSample
        rw [(normalLayerEquiv hj hsur _ _).property, add_sub_cancel_left]
    have hweight := assignedBoundaryWeight_eventually hP hPint hab hm hz hlevel
      (fun a' b' hab' hne => hx (a', b') ((mem_facetEquations hP hPint).mpr hab') hne)
    refine (tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hz)).congr' ?_
    filter_upwards [hweight] with k hk
    simp only [F, hk, Function.comp_apply]

private theorem facetIntegral_eq_chart {d : ℕ} {P : Set (Point d)} (hP : IsCompact P)
    {g : Point d → ℝ} (hg : Continuous g) {a : Fin d → ℤ} {b : ℤ}
    (ha : ∃ j, a j ≠ 0) :
    let j := ha.choose
    (∫ x in facet P a b, g x ∂hyperplaneLatticeMeasure a b) =
      |(a j : ℝ)|⁻¹ * ∫ y in (hyperplaneChartReal a b j) ⁻¹' P,
        g (hyperplaneChartReal a b j y) := by
  classical
  dsimp only
  unfold hyperplaneLatticeMeasure
  rw [dif_pos ha, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hm : Measurable (hyperplaneChart a b ha.choose) :=
    ((hyperplaneChartReal_continuous a ha.choose).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hfac : MeasurableSet (facet P a b) :=
    hP.measurableSet.inter
      (isClosed_eq (realNormal a).continuous_of_finiteDimensional continuous_const).measurableSet
  rw [setIntegral_map hfac hg.aestronglyMeasurable hm.aemeasurable]
  have hs : hyperplaneChart a b ha.choose ⁻¹' facet P a b =
      hyperplaneChartReal a b ha.choose ⁻¹' P := by
    ext y
    change (_ ∈ P ∧ realNormal a (hyperplaneChartReal a b ha.choose y) = (b : ℝ)) ↔ _ ∈ P
    rw [hyperplaneChartReal_eval ha.choose_spec]
    exact ⟨And.left, fun hy => ⟨hy, rfl⟩⟩
  rw [hs] <;> rfl

private theorem finsum_prod_fintype {R : Type*} [Fintype R] {T : Type*} (F : R × T → ℝ)
    (hF : (Function.support F).Finite) :
    (∑ᶠ p, F p) = ∑ r, ∑ᶠ u, F (r, u) := by
  classical
  let s := (hF.image Prod.snd).toFinset
  have hs (p : R × T) (hp : p ∈ Function.support F) : p.2 ∈ s :=
    (hF.image Prod.snd).mem_toFinset.mpr ⟨p, hp, rfl⟩
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ ×ˢ s) F
    (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, hs p hp⟩), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r _
  exact (finsum_eq_sum_of_support_subset (s := s) (fun u => F (r, u))
    (fun u hu => hs (r, u) hu)).symm

private theorem finsum_layer_eq_sample {d k : ℕ} (hk : k ≠ 0)
    {a : Fin d → ℤ} {j : Fin d} (hj : a j ≠ 0)
    (hsur : Function.Surjective (residueNormal a j)) (b m : ℤ)
    (F : {z : Fin d → ℤ // integerNormal a z = (k : ℤ) * b + m} → ℝ)
    (hF : (Function.support F).Finite) :
    letI : NeZero (a j).natAbs := ⟨Int.natAbs_ne_zero.mpr hj⟩
    (∑ᶠ z, F z) / (k : ℝ) ^ (d - 1) =
      (((a j).natAbs : ℝ) ^ (d - 1))⁻¹ * ∑ r : {r // residueNormal a j r = 0},
        ∫ x, F (normalLayerEquiv hj hsur ((k : ℤ) * b + m)
          (r, roundingIndex ((k : ℝ) / (a j).natAbs) x)) := by
  classical
  letI : NeZero (a j).natAbs := ⟨Int.natAbs_ne_zero.mpr hj⟩
  let e := normalLayerEquiv hj hsur ((k : ℤ) * b + m)
  let G := F ∘ e
  have hG : (Function.support G).Finite := hF.preimage e.injective.injOn
  have hi : Fintype.card {i : Fin d // i ≠ j} = d - 1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin d => i = j)]
    simp
  have hm : 0 < ((a j).natAbs : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (a j).natAbs)
  have hkr : 0 < (k : ℝ) := by positivity
  have he (r : {r // residueNormal a j r = 0}) :
      (∫ x, G (r, roundingIndex ((k : ℝ) / (a j).natAbs) x)) =
        (((k : ℝ) / (a j).natAbs)⁻¹) ^ (d - 1) * ∑ᶠ u, G (r, u) := by
    rw [← hi]
    apply integral_comp_roundingIndex (div_pos hkr hm) (fun u => G (r, u))
    exact hG.preimage (fun _ _ _ _ h => (Prod.mk.inj h).2)
  change _ = _ * ∑ r : {r // residueNormal a j r = 0}, (∫ x, G (r, roundingIndex _ x))
  simp_rw [he]
  rw [← Finset.mul_sum, ← finsum_prod_fintype G hG]
  have hf : (∑ᶠ z, F z) = ∑ᶠ p, G p := (finsum_comp e e.bijective).symm
  rw [hf, inv_div, div_pow]
  field_simp
  <;> ring


private theorem facet_cell_sum_tendsto {d : ℕ}
    {P : Set (Point d)} (hP : IsLatticePolytope P) (hPint : (interior P).Nonempty)
    {g : Point d → ℝ} (hg : Continuous g) {a : Fin d → ℤ} {b : ℤ}
    (hab : IsFacetEquation P a b) (s : ℕ → Finset (Fin d → ℤ))
    (hbox : ∀ k, k ≠ 0 → ∀ z, (gridCube k z ∩ P).Nonempty → z ∈ s k) :
    Tendsto (fun k : ℕ =>
      (∑ z ∈ s k, assignedBoundaryWeight hP hPint k z (a, b) * g (gridCenter k z)) /
        (k : ℝ) ^ (d - 1)) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ x in facet P a b, g x ∂hyperplaneLatticeMeasure a b)) := by
  classical
  obtain ⟨v, hv⟩ := hab.1
  change integerNormal a v = 1 at hv
  have ha : ∃ j : Fin d, a j ≠ 0 := by
    by_contra! h
    simp [integerNormal, h] at hv
  let j := ha.choose
  have hj : a j ≠ 0 := ha.choose_spec
  letI : NeZero (a j).natAbs := ⟨Int.natAbs_ne_zero.mpr hj⟩
  let hsur := residueNormal_surjective hv j
  let R := {r // residueNormal a j r = 0}
  let C := hyperplaneChartReal a (b : ℝ) j
  let I := ∫ x in facet P a b, g x ∂hyperplaneLatticeMeasure a b
  let L := Finset.Icc (-normalWidth a) (normalWidth a)
  let F (k : ℕ) (z : Fin d → ℤ) :=
    assignedBoundaryWeight hP hPint k z (a, b) * g (gridCenter k z)
  let offset (k : ℕ) (z : Fin d → ℤ) := integerNormal a z - (k : ℤ) * b
  let A (k : ℕ) (m : ℤ) :=
    (∑ᶠ z : {z : Fin d → ℤ // integerNormal a z = (k : ℤ) * b + m}, F k z) /
      (k : ℝ) ^ (d - 1)
  have hs (k : ℕ) (hk : k ≠ 0) (z : Fin d → ℤ) (hz : F k z ≠ 0) : z ∈ s k := by
    by_contra hn
    have he := boundaryCellWeight_eq_zero_of_empty
      (not_nonempty_iff_eq_empty.mp (fun hm => hn (hbox k hk z hm)))
    exact hz (by simp [F, assignedBoundaryWeight, he])
  have hc := latticePolytope_isCompact hP
  have hC : Measurable C := ((hyperplaneChartReal_continuous a j).comp
    (continuous_const.prodMk continuous_id)).measurable
  have hI : I = |(a j : ℝ)|⁻¹ * ∫ x in C ⁻¹' P, g (C x) := facetIntegral_eq_chart hc hg ha
  have hint (m : ℤ) :
      (∫ x, P.indicator (fun _ => layerWeight (normalDistribution a) m) (C x) * g (C x)) =
        layerWeight (normalDistribution a) m * ∫ x in C ⁻¹' P, g (C x) := by
    rw [← integral_const_mul, ← integral_indicator (hc.measurableSet.preimage hC)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    by_cases hx : C x ∈ P <;> simp [Set.indicator, hx]
  have hcard : ((a j).natAbs : ℝ) * (Fintype.card R : ℝ) =
      ((a j).natAbs : ℝ) ^ (d - 1) := by
    exact_mod_cast residueNormal_card hv hj 0
  have hj' : ((a j).natAbs : ℝ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr hj
  have hcard' : (Fintype.card R : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hcard
    exact pow_ne_zero _ hj' hcard.symm
  have hfactor : (((a j).natAbs : ℝ) ^ (d - 1))⁻¹ * (Fintype.card R : ℝ) =
      |(a j : ℝ)|⁻¹ := by
    have habs : ((a j).natAbs : ℝ) = |(a j : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← habs, ← hcard]
    field_simp
  have hA (m : ℤ) (hm : m ∈ L) :
      Tendsto (fun k => A k m) atTop (𝓝 (layerWeight (normalDistribution a) m * I)) := by
    have hm' : |m| ≤ normalWidth a := abs_le.mpr (Finset.mem_Icc.mp hm)
    have ht : Tendsto (fun k : ℕ => ∑ r : R, ∫ x, F k (normalLayerSample hj hsur b m r k x))
        atTop (𝓝 (∑ _ : R, ∫ x,
          P.indicator (fun _ => layerWeight (normalDistribution a) m) (C x) * g (C x))) :=
      tendsto_finsetSum (Finset.univ : Finset R)
        (fun r _ => assigned_weight_sample_integral_tendsto hP hPint hg hj hab hm' hsur r)
    have ht' := tendsto_const_nhds (x := (((a j).natAbs : ℝ) ^ (d - 1))⁻¹) |>.mul ht
    simp only [hint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, hfactor] at ht'
    rw [hI, mul_left_comm, ← mul_assoc]
    refine ht'.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
    let G (z : {z : Fin d → ℤ // integerNormal a z = (k : ℤ) * b + m}) := F k z
    have hG : (Function.support G).Finite :=
      ((s k).finite_toSet.preimage Subtype.val_injective.injOn).subset (fun z hz => hs k hk z hz)
    exact (finsum_layer_eq_sample hk hj hsur b m G hG).symm
  have hgroup : ∀ᶠ k in atTop,
      (∑ z ∈ s k, F k z) / (k : ℝ) ^ (d - 1) = ∑ m ∈ L, A k m := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
    have hsum (m : ℤ) :
        (∑ᶠ z : {z : Fin d → ℤ // integerNormal a z = (k : ℤ) * b + m}, F k z) =
          ∑ z ∈ (s k).filter (fun z => offset k z = m), F k z := by
      rw [finsum_subtype_eq_finsum_cond]
      apply finsum_cond_eq_sum_of_cond_iff
      intro z hz
      simp only [Finset.mem_filter, hs k hk z hz, true_and, offset]
      omega
    dsimp only [A]
    simp_rw [hsum]
    rw [← Finset.sum_div, Finset.sum_fiberwise_eq_sum_filter]
    congr 1
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z hz hn
    have hnot : (a, b) ∉ nearFacets hP hPint k z := by
      intro h
      exact hn (Finset.mem_filter.mpr ⟨hz,
        Finset.mem_Icc.mpr (abs_le.mp (Finset.mem_filter.mp h).2)⟩)
    simp [F, assignedBoundaryWeight, hnot]
  haveI := normalDistribution_prob a
  haveI := normalDistribution_nullSingleton hv
  have hweight : ∑ m ∈ L, layerWeight (normalDistribution a) m = 1 / 2 := by
    simpa only [L, Int.toNat_of_nonneg (normalWidth_nonneg a)] using
      sum_layerWeight_Icc (normalDistribution_neg a) (normalWidth a).toNat
  have ht := tendsto_finsetSum L hA
  rw [← Finset.sum_mul, hweight] at ht
  exact ht.congr' (hgroup.mono fun _ h => h.symm)


end OMA.S_mo_483025

open scoped Topology in
open OMA.S_mo_483025 Asymptotics Filter MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_483025.main := by
  intro n P hP hPint f hconc hcont
  cases n with
  | zero =>
    have hzero := fun k => OMA.S_mo_483025.discrepancy_zero_dim P
      (hPint.mono interior_subset) f k
    exact (Asymptotics.isLittleO_zero _ _).congr_left fun k => (hzero k).symm
  | succ n =>
    classical
    have hc := latticePolytope_isCompact hP
    obtain ⟨g, hg, hgf⟩ := continuous_extension hP hcont
    obtain ⟨M, hM, hbox⟩ := exists_gridCube_box hc
    let s (k : ℕ) : Finset (Fin (n + 1) → ℤ) :=
      Finset.Icc (fun _ => -(k : ℤ) * M) (fun _ => (k : ℤ) * M)
    have hvol : (∫ x in P, g x) = ∫ x in P, f x := setIntegral_congr_fun hc.measurableSet hgf
    have hboundary : boundaryIntegral P g = boundaryIntegral P f := by
      unfold boundaryIntegral
      congr 1
      funext ab
      have hm : MeasurableSet (supportingHyperplane ab.1.1 ab.1.2) :=
        (isClosed_eq (realNormal ab.1.1).continuous_of_finiteDimensional continuous_const).measurableSet
      exact setIntegral_congr_fun (hc.measurableSet.inter hm) (hgf.mono inter_subset_left)
    have hgrid (k : ℕ) : (∑ᶠ x : gridPoints P k, g x) = ∑ᶠ x : gridPoints P k, f x := by
      congr 1
      funext x
      exact hgf x.2.1
    simp only [Nat.cast_succ, add_sub_cancel_right, zpow_natCast]
    apply isLittleO_of_tendsto' ((eventually_ne_atTop (0 : ℕ)).mono fun k hk hz =>
      (pow_ne_zero n (by exact_mod_cast hk) hz).elim)
    let B (k : ℕ) := ∑ z ∈ s k, boundaryCellWeight P k z * g (gridCenter k z)
    let E (k : ℕ) := ∑ z ∈ s k, cellIntegralError P k g z
    let R (k : ℕ) := (B k / (k : ℝ) ^ n - (1 / 2 : ℝ) * boundaryIntegral P g) +
      E k / (k : ℝ) ^ n
    suffices h : Tendsto R atTop (𝓝 0) by
      refine h.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
      have hk' : (k : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hk)
      have hd := grid_discrepancy_decomposition hk hc hg.continuousOn (s k) (hbox k hk)
      dsimp only [R, B, E]
      rw [← hgrid, ← hvol, ← hboundary, hd]
      field_simp [hk']
      ring
    have hE : Tendsto (fun k : ℕ => E k / (k : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [E, s, gridBox, Nat.add_sub_cancel] using
        cell_error_sum_tendsto hP hPint hg (hconc.congr hgf.symm) hM hbox
    have hB : Tendsto (fun k : ℕ => B k / (k : ℝ) ^ n)
        atTop (𝓝 ((1 / 2 : ℝ) * boundaryIntegral P g)) := by
      let F (ab : (Fin (n + 1) → ℤ) × ℤ) :=
        ∫ x in facet P ab.1 ab.2, g x ∂hyperplaneLatticeMeasure ab.1 ab.2
      have hlim (ab) (hab : ab ∈ facetEquations hP hPint) :=
        facet_cell_sum_tendsto hP hPint hg
          ((mem_facetEquations hP hPint (a := ab.1) (b := ab.2)).mp hab) s hbox
      have ht := tendsto_finsetSum (facetEquations hP hPint) hlim
      have hb : boundaryIntegral P g = ∑ ab ∈ facetEquations hP hPint, F ab := by
        unfold boundaryIntegral
        change (∑ᶠ ab : {ab : (Fin (n + 1) → ℤ) × ℤ // IsFacetEquation P ab.1 ab.2},
          F ab) = _
        rw [finsum_subtype_eq_finsum_cond]
        exact finsum_cond_eq_sum_of_cond_iff F (fun {ab} _ =>
          (mem_facetEquations hP hPint (a := ab.1) (b := ab.2)).symm)
      rw [← Finset.mul_sum, ← hb] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
      dsimp only [B]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_mul, sum_assignedBoundaryWeight hk hP hPint]
    simpa only [R, sub_self, zero_add] using (hB.sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * boundaryIntegral P g))).add hE
