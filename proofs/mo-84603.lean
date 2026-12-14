import OMAStatements.S_mo_84603

/-!
Averaging over a subgroup fixes the average by Haar invariance. The
difference from the input is orthogonal to every invariant vector, which
characterizes the orthogonal projection. In the defining representation a
half-turn changes the signs of two coordinates outside the chosen axis. This
forces each off-axis coordinate of an invariant vector to vanish. Summing
the resulting coordinate projections gives the identity before division by n.

The compactness proof bounds every rotation matrix entry in the closed unit
interval. Normalizing Haar on each compact stabilizer gives the asserted
probability laws. Uniqueness of normalized Haar also gives inversion symmetry.
-/

noncomputable section
open OMA.S_mo_84603
namespace OMA.S_mo_84603

section
open MeasureTheory
open scoped InnerProductSpace

variable {𝕜 H E : Type*} [RCLike 𝕜] [Group H] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable [MeasurableSpace H] [MeasurableMul H] [NormedSpace ℝ E] [CompleteSpace E]

def average (μ : Measure H) (ρ : H →* (E ≃ₗᵢ[𝕜] E)) (v : E) : E := ∫ g, ρ g v ∂μ

theorem average_mem (μ : Measure H) [μ.IsMulLeftInvariant] (ρ : H →* (E ≃ₗᵢ[𝕜] E)) (v : E) :
    average μ ρ v ∈ fixed ρ := by
  intro g
  change ρ g (∫ h, ρ h v ∂μ) = ∫ h, ρ h v ∂μ
  calc
    _ = ∫ h, ρ g (ρ h v) ∂μ := ((ρ g).toLinearIsometry.integral_comp_comm (μ:=μ) (fun h => ρ h v)).symm
    _ = ∫ h, ρ (g*h) v ∂μ := by simp [map_mul]
    _ = _ := integral_mul_left_eq_self (fun h => ρ h v) g

theorem haar_projection (μ : Measure H) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]
    (ρ : H →* (E ≃ₗᵢ[𝕜] E)) [FiniteDimensional 𝕜 E] (v : E) (hv : Integrable (fun h => ρ h v) μ) :
    average μ ρ v = (fixed ρ).starProjection v := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (average_mem μ ρ v)
  intro w hw
  have hw' (g : H) : ρ g w = w := hw g
  have hi (g : H) : inner 𝕜 w (ρ g v) = inner 𝕜 w v := by
    calc
      _ = inner 𝕜 (ρ g w) (ρ g v) := by rw [hw' g]
      _ = _ := (ρ g).inner_map_map _ _
  rw [inner_eq_zero_symm,inner_sub_right,average,← integral_inner hv]
  simp [hi]

end

section
open MeasureTheory
open scoped ENNReal InnerProductSpace

theorem fourier_mix {ι G 𝕜 E : Type*} [Fintype ι] [Group G] [MeasurableSpace G]
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional 𝕜 E]
    (H : ι → Type*) [∀ i, Group (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, MeasurableMul (H i)]
    (φ : ∀ i, H i →* G) (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsMulLeftInvariant]
    [∀ i, IsProbabilityMeasure (μ i)] (ρ : G →* (E ≃ₗᵢ[𝕜] E)) (v : E)
    (hφ : ∀ i, Measurable (φ i)) (hm : StronglyMeasurable (fun g => ρ g v))
    (hv : ∀ i, Integrable (fun h => ρ (φ i h) v) (μ i)) :
    (∫ g, ρ g v ∂(uniformMix (fun i => (μ i).map (φ i)))) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, (fixed (ρ.comp (φ i))).starProjection v := by
  have hp (i) : Integrable (fun g => ρ g v) ((μ i).map (φ i)) :=
    (integrable_map_measure hm.aestronglyMeasurable (hφ i).aemeasurable).mpr (hv i)
  rw [uniformMix,integral_smul_measure,integral_finsetSum_measure (fun i _ => hp i)]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_map (hφ i).aemeasurable hm.aestronglyMeasurable]
  exact haar_projection (μ i) (ρ.comp (φ i)) v (hv i)

end

section
open Matrix WithLp MeasureTheory
open scoped Matrix RealInnerProductSpace

theorem rotate_mul {n : ℕ} (g h : Rot n) (x : Space n) : rotate (g*h) x = rotate g (rotate h x) := by
  change Matrix.toLpLin 2 2 (g.val*h.val) x = _
  rw [Matrix.toLpLin_mul 2 2 2]; rfl

theorem rotate_one {n : ℕ} (x : Space n) : rotate (1 : Rot n) x = x := by
  change Matrix.toLpLin 2 2 (1 : Matrix (Fin n) (Fin n) ℝ) x = x
  rw [Matrix.toLpLin_one]; rfl

theorem rotate_inner {n : ℕ} (g : Rot n) (x y : Space n) :
    inner ℝ (rotate g x) (rotate g y) = inner ℝ x y := by
  have ho : g.valᵀ * g.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.prop.1
  change (g.val *ᵥ ofLp y) ⬝ᵥ star (g.val *ᵥ ofLp x) = ofLp y ⬝ᵥ star (ofLp x)
  simp only [star_trivial,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,ho,Matrix.vecMul_one]

def naturalRep (n : ℕ) : Rot n →* (Space n ≃ₗᵢ[ℝ] Space n) where
  toFun g := LinearIsometryEquiv.ofSurjective ((rotate g).isometryOfInner (rotate_inner g))
    (fun x => ⟨rotate g⁻¹ x,by change rotate g (rotate g⁻¹ x) = x; rw [← rotate_mul,mul_inv_cancel,rotate_one]⟩)
  map_one' := by ext x : 1; exact rotate_one x
  map_mul' := by intro a b; ext x : 1; exact rotate_mul a b x

end

section
open Matrix WithLp MeasureTheory
open scoped Matrix RealInnerProductSpace

def axisSign {n : ℕ} (j k : Fin n) : ℝ := if k=j then -1 else 1

def halfTurn {n : ℕ} (j k : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun q => axisSign j q * axisSign k q

theorem halfTurn_mem {n : ℕ} (j k : Fin n) : halfTurn j k ∈ Rot n := by
  apply Matrix.mem_specialOrthogonalGroup_iff.mpr
  constructor
  · apply (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
    rw [halfTurn,diagonal_transpose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext q
    change (axisSign j q * axisSign k q) * (axisSign j q * axisSign k q) = 1
    unfold axisSign
    split <;> split <;> norm_num
  · rw [halfTurn,Matrix.det_diagonal,Finset.prod_mul_distrib]; simp [axisSign]

theorem halfTurn_apply {n : ℕ} (j k q : Fin n) (x : Space n) :
    rotate ⟨halfTurn j k,halfTurn_mem j k⟩ x q = axisSign j q * axisSign k q * x q := by
  exact Matrix.mulVec_diagonal (fun t => axisSign j t * axisSign k t) (ofLp x) q

theorem halfTurn_axis {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    (⟨halfTurn j k,halfTurn_mem j k⟩ : Rot n) ∈ axisGroup i := by
  change rotate _ (unitVec i) = unitVec i
  ext q
  rw [halfTurn_apply]
  by_cases h : q=i
  · subst q; simp [axisSign,hij,hik]
  · simp [unitVec,h]

theorem third_axis {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  by_contra! h
  have he : (Finset.univ : Finset (Fin n)) ⊆ {i,j} := by
    intro q _
    by_cases hq : q=i
    · simp [hq]
    · simp [h q hq]
  have hh := (Finset.card_le_card he).trans Finset.card_le_two
  simp only [Finset.card_univ,Fintype.card_fin] at hh
  omega

theorem fixed_coords {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (x : Space n) :
    x ∈ fixed ((naturalRep n).comp (axisGroup i).subtype) ↔ x = EuclideanSpace.single i (x i) := by
  constructor
  · intro hx
    ext j
    by_cases h : j=i
    · subst j; simp
    · obtain ⟨k,hki,hkj⟩ := third_axis hn i j
      let a := (⟨⟨halfTurn j k,halfTurn_mem j k⟩,halfTurn_axis (Ne.symm h) (Ne.symm hki)⟩ : axisGroup i)
      have he : rotate a.val x = x := hx a
      have h0 := congrArg (fun v : Space n => v j) he
      change rotate ⟨halfTurn j k,halfTurn_mem j k⟩ x j = x j at h0
      rw [halfTurn_apply] at h0
      simp [axisSign,Ne.symm hkj] at h0
      simp [h]
      linarith
  · intro hx g
    have h' : rotate g.val (unitVec i) = unitVec i := g.prop
    have hs : EuclideanSpace.single i (x i) = (x i) • unitVec i := by
      ext j; by_cases h : j=i <;> simp [unitVec,h]
    have hv := hx.trans hs
    change rotate g.val x = x
    calc
      _ = rotate g.val ((x i) • unitVec i) := congrArg (rotate g.val) hv
      _ = _ := by rw [map_smul,h']; exact hv.symm

theorem axis_project {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (x : Space n) :
    (fixed ((naturalRep n).comp (axisGroup i).subtype)).starProjection x = EuclideanSpace.single i (x i) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · apply (fixed_coords hn i _).mpr
    simp
  · intro w hw
    rw [(fixed_coords hn i w).mp hw,inner_sub_left,EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_right]
    simp

theorem sum_axis_project {n : ℕ} (hn : 3 ≤ n) (x : Space n) :
    (∑ i : Fin n,(fixed ((naturalRep n).comp (axisGroup i).subtype)).starProjection x) = x := by
  simp only [axis_project hn]
  ext j
  simp

end

section
open Matrix WithLp MeasureTheory
open scoped Matrix

theorem rot_top (n : ℕ) : IsTopologicalGroup (Rot n) where
  continuous_mul := continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr
    (show Continuous (fun g : Rot n => g.valᵀ) from continuous_subtype_val.matrix_transpose)

theorem rot_second (n : ℕ) : SecondCountableTopology (Rot n) := by
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℝ) Subtype.val

theorem rot_compact (n : ℕ) : CompactSpace (Rot n) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A*Aᵀ=1 ∧ A.det=1} :=
    (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)
  have hset : (↑(Rot n) : Set (Matrix (Fin n) (Fin n) ℝ)) = {A : Matrix (Fin n) (Fin n) ℝ | A*Aᵀ=1 ∧ A.det=1} := by
    ext A; exact Matrix.mem_specialOrthogonalGroup_iff.trans (and_congr_left fun _ =>
      Matrix.mem_orthogonalGroup_iff (Fin n) ℝ)
  rw [hset]
  apply ((isCompact_Icc (α:=ℝ) (a:=-1) (b:=1)).matrix (m:=Fin n) (n:=Fin n)).of_isClosed_subset hclosed
  intro A h i j
  have hh := congrArg (fun (M : Matrix (Fin n) (Fin n) ℝ) => M i i) h.1
  simp [Matrix.mul_apply,Matrix.transpose_apply] at hh
  have h1 : A i j * A i j ≤ ∑ k, A i k * A i k :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (A i k)) (Finset.mem_univ j)
  constructor <;> nlinarith

theorem rotate_cont {n : ℕ} (x : Space n) : Continuous (fun g : Rot n => rotate g x) := by
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_subtype_val.matrix_mulVec continuous_const)

theorem axis_compact {n : ℕ} (i : Fin n) : CompactSpace (axisGroup i) := by
  let := rot_compact n
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_eq (rotate_cont (unitVec i)) continuous_const

end

section
open Matrix
open scoped Matrix

theorem block_mem {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    embedBlock B ∈ specialOrthogonalGroup (Unit ⊕ Fin m) ℝ ↔ B ∈ Rot m := by
  simp only [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff,embedBlock,
    fromBlocks_transpose,fromBlocks_multiply,transpose_one,transpose_zero,Matrix.mul_one,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,det_fromBlocks_zero₂₁,det_one,one_mul]
  have ho : (1 : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℝ) = fromBlocks 1 0 0 1 := by
    ext (i|i) (j|j) <;> simp [one_apply]
  rw [ho,fromBlocks_inj]
  simp

theorem block_characterization {m : ℕ} (A : specialOrthogonalGroup (Unit ⊕ Fin m) ℝ) :
    A.val *ᵥ Pi.single (Sum.inl ()) 1 = Pi.single (Sum.inl ()) 1 ↔
      ∃! B : Rot m, A.val = embedBlock B.val := by
  let e : Unit ⊕ Fin m → ℝ := Pi.single (Sum.inl ()) 1
  constructor
  · intro h
    have hc : A.val *ᵥ e = e := h
    have hr : A.valᵀ *ᵥ e = e := by
      calc
        _ = A.valᵀ *ᵥ (A.val *ᵥ e) := congrArg (A.valᵀ *ᵥ ·) hc.symm
        _ = _ := by rw [Matrix.mulVec_mulVec,(mem_orthogonalGroup_iff' _ _).mp A.prop.1,Matrix.one_mulVec]
    have col (q) : A.val q (.inl ()) = e q := by
      simpa only [e,mulVec_single_one,Matrix.col_apply,transpose_apply] using congrFun hc q
    have row (q) : A.val (.inl ()) q = e q := by
      simpa only [e,mulVec_single_one,Matrix.col_apply,transpose_apply] using congrFun hr q
    have hb : A.val = embedBlock A.val.toBlocks₂₂ := by
      ext (i|i) (j|j)
      · cases i; cases j; simpa [embedBlock,e] using col (.inl ())
      · cases i; simpa [embedBlock,e] using row (.inr j)
      · cases j; simpa [embedBlock,e] using col (.inr i)
      · rfl
    refine ⟨⟨A.val.toBlocks₂₂,(block_mem _).mp (hb ▸ A.prop)⟩,hb,?_⟩
    intro B hB
    apply Subtype.ext
    exact (congrArg Matrix.toBlocks₂₂ hB).symm
  · rintro ⟨B,hB,_⟩
    rw [hB,Matrix.mulVec_single_one]
    funext q
    rcases q with i|i
    · cases i; simp [embedBlock]
    · simp [embedBlock]

end

section
open MeasureTheory Matrix WithLp
open scoped Matrix ENNReal

theorem canonical_law (n : ℕ) (hn : 3 ≤ n) :
    letI : MeasurableSpace (Rot n) := borel _
    letI : ∀ i : Fin n, MeasurableSpace (axisGroup i) := fun i => borel (axisGroup i)
    ∃ μ : ∀ i : Fin n, Measure (axisGroup i),
      (∀ i, (μ i).IsHaarMeasure ∧ IsProbabilityMeasure (μ i)) ∧
      IsProbabilityMeasure (uniformMix fun i => (μ i).map (axisGroup i).subtype) ∧
      (uniformMix fun i => (μ i).map (axisGroup i).subtype).IsInvInvariant ∧
      (∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
          [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
          (ρ : Rot n →* (E ≃ₗᵢ[𝕜] E)), (∀ x, Continuous fun g => ρ g x) → ∀ x,
        (∫ g, ρ g x ∂(uniformMix fun i => (μ i).map (axisGroup i).subtype)) =
          (n : ℝ)⁻¹ • ∑ i, (fixed (ρ.comp (axisGroup i).subtype)).starProjection x) ∧
      (∀ x : Space n, (∫ g, rotate g x ∂(uniformMix fun i => (μ i).map (axisGroup i).subtype)) =
          (n : ℝ)⁻¹ • x) := by
  letI : MeasurableSpace (Rot n) := borel _
  letI : ∀ i : Fin n, MeasurableSpace (axisGroup i) := fun i => borel (axisGroup i)
  let : BorelSpace (Rot n) := ⟨rfl⟩
  let : ∀ i : Fin n, BorelSpace (axisGroup i) := fun i => ⟨rfl⟩
  let := rot_top n
  let := rot_second n
  let : ∀ i : Fin n, SecondCountableTopology (axisGroup i) := fun i =>
    TopologicalSpace.secondCountableTopology_induced _ (Rot n) Subtype.val
  let : ∀ i : Fin n, CompactSpace (axisGroup i) := axis_compact
  let K (i : Fin n) : TopologicalSpace.PositiveCompacts (axisGroup i) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ (i : Fin n) : Measure (axisGroup i) := Measure.haarMeasure (K i)
  let : ∀ i, (μ i).IsHaarMeasure := fun i => inferInstanceAs (Measure.haarMeasure (K i)).IsHaarMeasure
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => ⟨Measure.haarMeasure_self (K₀ := K i)⟩
  have hφ (i : Fin n) : Measurable (axisGroup i).subtype := continuous_subtype_val.measurable
  refine ⟨μ, fun i => ⟨inferInstance,inferInstance⟩, ?_, ?_⟩
  · constructor
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have mass (i : Fin n) : (μ i).map (Subtype.val : axisGroup i → Rot n) Set.univ = 1 := by
      rw [Measure.map_apply (show Measurable (Subtype.val : axisGroup i → Rot n) from hφ i) MeasurableSet.univ,Set.preimage_univ,measure_univ]
    simp [uniformMix,Measure.smul_apply,Measure.finsetSum_apply,mass,ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)]
  · have symmetric (i : Fin n) : (μ i).IsInvInvariant := by
      let : (μ i).IsMulRightInvariant := ⟨fun g => by
        let ν := (μ i).map (· * g)
        have hp : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
        exact ((Measure.haarMeasure_eq_iff (K i) ν).mpr (measure_univ (μ := ν))).symm⟩
      have hp : IsProbabilityMeasure (μ i).inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
      exact ⟨((Measure.haarMeasure_eq_iff (K i) (μ i).inv).mpr (measure_univ (μ := (μ i).inv))).symm⟩
    have mixInv : (uniformMix fun i => (μ i).map (axisGroup i).subtype).IsInvInvariant := by
      constructor
      ext s hs
      rw [Measure.inv_def,Measure.map_apply measurable_inv hs]
      simp only [uniformMix,Measure.smul_apply,Measure.finsetSum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Measure.map_apply (hφ i) (measurable_inv hs),Measure.map_apply (hφ i) hs]
      let := symmetric i
      exact Measure.measure_preimage_inv (μ i) ((axisGroup i).subtype ⁻¹' s)
    refine ⟨mixInv,?_⟩
    have result (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
        [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional 𝕜 E]
        (ρ : Rot n →* (E ≃ₗᵢ[𝕜] E)) (hc : ∀ x, Continuous fun g => ρ g x) (x : E) :
        (∫ g, ρ g x ∂(uniformMix fun i => (μ i).map (axisGroup i).subtype)) =
          (n : ℝ)⁻¹ • ∑ i, (fixed (ρ.comp (axisGroup i).subtype)).starProjection x := by
      have hInt (i : Fin n) : Integrable (fun h : axisGroup i => ρ h.val x) (μ i) :=
        ((hc x).comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simpa only [Fintype.card_fin] using fourier_mix (fun i => ↥(axisGroup i))
        (fun i => (axisGroup i).subtype) μ ρ x hφ (hc x).stronglyMeasurable hInt
    refine ⟨result, fun x => ?_⟩
    have h := result ℝ (Space n) (naturalRep n) rotate_cont x
    rwa [sum_axis_project hn x] at h

end

end OMA.S_mo_84603

open OMA.S_mo_84603 MeasureTheory Matrix WithLp
open scoped ENNReal Matrix

theorem OMA.solution : type_of% @OMA.S_mo_84603.main := by
  exact ⟨fun _ B => block_mem B, fun _ A => block_characterization A, canonical_law⟩
