import OMAStatements.S_mo_331686

/- Crux, chart independence of normalized divergence.
For every n : ℕ and every compact Hausdorff space M with a charted space
structure over EuclideanQuadrant n and an IsManifold (Q n) ∞ M structure,
for every smooth MetricField g and every vector field X whose section
p ↦ (⟨p, X p⟩ : TangentBundle (Q n) M) is ContMDiff from Q n to
(Q n).prod 𝓘(ℝ, E n) at order ∞, for every a b p : M with p in the
sources of both charts, the following expressions are equal for c = a and c = b.
Take z = coordinates c p and let W y = volumeDensity g c y • vectorInChart X c y.
Divide ∑ i : Fin n, fderivWithin ℝ W (coordinates c).target z
  (coordinateBasis i) i by volumeDensity g c z.
-/

open Set MeasureTheory Manifold
open scoped ContDiff BigOperators NNReal Topology
open OMA.S_mo_331686

namespace OMA
namespace Mo331686

private def quadrant (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, 0 ≤ x i}

private def openQuadrant (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, 0 < x i}

private theorem measurableSet_quadrant (ι : Type*) [Fintype ι] :
    MeasurableSet (quadrant ι) :=
  (PiLp.volume_preserving_ofLp ι).measurable
    (measurableSet_Ici (a := (0 : ι → ℝ)))

private theorem openQuadrant_ae_eq (ι : Type*) [Fintype ι] :
    openQuadrant ι =ᵐ[volume] quadrant ι := by
  have h : (Set.pi univ fun _ : ι => Ioi (0 : ℝ)) =ᵐ[volume] Ici (0 : ι → ℝ) := by
    rw [volume_pi]
    exact Measure.univ_pi_Ioi_ae_eq_Ici
  filter_upwards [(PiLp.volume_preserving_ofLp ι).quasiMeasurePreserving.ae h] with x hx
  change (x.ofLp ∈ (Set.pi univ fun _ : ι => Ioi (0 : ℝ))) =
    (x.ofLp ∈ Ici (0 : ι → ℝ)) at hx
  change (∀ i, 0 < x i) = (∀ i, 0 ≤ x i)
  simpa only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioi, Set.mem_Ici,
    Pi.le_def, Pi.zero_apply] using hx

private theorem insertZero_apply_same {n : ℕ} (i : Fin n)
    (u : EuclideanSpace ℝ (FaceIndices i)) : insertZero i u i = 0 := by
  simp [insertZero]

private theorem insertZero_apply_ne {n : ℕ} (i : Fin n)
    (u : EuclideanSpace ℝ (FaceIndices i)) (j : Fin n) (h : j ≠ i) :
    insertZero i u j = u ⟨j, h⟩ := by
  simp [insertZero, h]

private theorem insertZero_mem_quadrant {n : ℕ} (i : Fin n)
    {u : EuclideanSpace ℝ (FaceIndices i)} (hu : u ∈ quadrant (FaceIndices i)) :
    insertZero i u ∈ quadrant (Fin n) := by
  intro j
  by_cases h : j = i
  · subst j
    rw [insertZero_apply_same]
  · rw [insertZero_apply_ne i u j h]
    exact hu ⟨j, h⟩

private noncomputable def faceEquiv {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ FaceIndices i :=
  Equiv.ofBijective (fun j => ⟨i.succAbove j, Fin.succAbove_ne _ _⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h), by
      intro j
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨k, Subtype.ext hk⟩⟩

private theorem quadrant_divergence {n : ℕ} (W : E n → E n)
    (D : E n → E n →L[ℝ] E n)
    (hcont : ContinuousOn W (quadrant (Fin n)))
    (hderiv : ∀ x ∈ openQuadrant (Fin n), HasFDerivAt W (D x) x)
    (hint : IntegrableOn (fun x => ∑ i, D x (coordinateBasis i) i) (quadrant (Fin n)))
    (hcut : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ quadrant (Fin n), (∃ i : Fin n, R ≤ x i) →
      W x = 0 ∧ (∑ i, D x (coordinateBasis i) i) = 0) :
    (∫ x in quadrant (Fin n), ∑ i, D x (coordinateBasis i) i) =
      ∑ i : Fin n, -(∫ u in openQuadrant (FaceIndices i), W (insertZero i u) i) := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨R, hR, hcut⟩ := hcut
    let e : (Fin (n + 1) → ℝ) ≃L[ℝ] E (n + 1) :=
      (PiLp.continuousLinearEquiv 2 ℝ _).symm
    let a : Fin (n + 1) → ℝ := 0
    let b : Fin (n + 1) → ℝ := fun _ => R
    let B : Set (E (n + 1)) := WithLp.ofLp ⁻¹' Icc a b
    have ha_b : a ≤ b := fun _ => hR.le
    have hB : B ⊆ quadrant (Fin (n + 1)) := fun _ hx => hx.1
    have eB : e ⁻¹' B = Icc a b := rfl
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp _
    have hbasis (i : Fin (n + 1)) : e (Pi.single i 1) = coordinateBasis i := by
      rw [coordinateBasis, EuclideanSpace.basisFun_apply]
      ext j
      simp [e, Pi.single_apply, EuclideanSpace.single_apply]
    have hc : ∀ i : Fin (n + 1), ContinuousOn (fun x => W (e x) i) (Icc a b) := by
      intro i
      exact ((PiLp.continuous_apply 2 _ i).comp_continuousOn hcont).comp e.continuousOn
        (fun _ hx => hB (show _ ∈ e ⁻¹' B by rwa [eB]))
    have hd : ∀ x ∈ (univ.pi fun i => Ioo (a i) (b i)) \ (∅ : Set (Fin (n + 1) → ℝ)),
        ∀ i : Fin (n + 1), HasFDerivAt (fun y => W (e y) i)
          (((PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) i).comp (D (e x))).comp e.toContinuousLinearMap) x := by
      intro x hx i
      have hp : e x ∈ openQuadrant (Fin (n + 1)) := fun j => (hx.1 j (mem_univ j)).1
      exact ((PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) i).hasFDerivAt.comp (e x) (hderiv (e x) hp)).comp
        x e.hasFDerivAt
    have hi : IntegrableOn (fun x => ∑ i, D (e x) (coordinateBasis i) i) (Icc a b) := by
      have h := (he.integrableOn_comp_preimage e.toHomeomorph.measurableEmbedding).2
        (hint.mono_set hB)
      rwa [eB] at h
    have hbox := integral_divergence_of_hasFDerivAt_off_countable' a b ha_b
      (fun i x => W (e x) i)
      (fun i x => ((PiLp.proj 2 (fun _ : Fin (n + 1) => ℝ) i).comp (D (e x))).comp e.toContinuousLinearMap)
      ∅ countable_empty hc hd (by simpa only [ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hbasis, PiLp.proj_apply] using hi)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hbasis,
      PiLp.proj_apply] at hbox
    have hupper (i : Fin (n + 1)) :
        (∫ u in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          W (e (i.insertNth (b i) u)) i) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero (fun u hu => ?_)
      have hp : e (i.insertNth (b i) u) ∈ quadrant (Fin (n + 1)) := by
        intro j
        by_cases hj : j = i
        · subst j
          change 0 ≤ i.insertNth (α := fun _ => ℝ) (b i) u i
          simpa [b] using hR.le
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          change 0 ≤ i.insertNth (α := fun _ => ℝ) (b i) u (i.succAbove k)
          simpa [a] using hu.1 k
      have hz := (hcut _ hp ⟨i, by change R ≤ i.insertNth (α := fun _ => ℝ) (b i) u i; simp [b]⟩).1
      rw [hz]
      rfl
    have hlower (i : Fin (n + 1)) :
        (∫ u in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          W (e (i.insertNth (a i) u)) i) =
        ∫ u in openQuadrant (FaceIndices i), W (insertZero i u) i := by
      let j := faceEquiv i
      let P : EuclideanSpace ℝ (FaceIndices i) → (Fin n → ℝ) :=
        fun u k => u (j k)
      have hP' : P = (MeasurableEquiv.piCongrLeft (fun _ : FaceIndices i => ℝ) j).symm ∘
          WithLp.ofLp := rfl
      have hP : MeasurePreserving P volume volume := by
        rw [hP']
        exact (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft _ j)).comp
          (PiLp.volume_preserving_ofLp _)
      have hPem : MeasurableEmbedding P := by
        rw [hP']
        exact (MeasurableEquiv.measurableEmbedding _).comp
          (PiLp.continuousLinearEquiv 2 ℝ _).toHomeomorph.measurableEmbedding
      have hcoord (u : EuclideanSpace ℝ (FaceIndices i)) :
          e (i.insertNth (a i) (P u)) = insertZero i u := by
        ext k
        by_cases hk : k = i
        · subst k
          simp [e, a, insertZero_apply_same]
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
          rw [insertZero_apply_ne i u _ hk]
          change i.insertNth (α := fun _ => ℝ) (a i) (P u) (i.succAbove l) = _
          rw [Fin.insertNth_apply_succAbove]
          rfl
      have hset : P ⁻¹' Icc (a ∘ i.succAbove) (b ∘ i.succAbove) =
          {u | ∀ k : FaceIndices i, 0 ≤ u k ∧ u k ≤ R} := by
        ext u
        constructor
        · intro hu k
          obtain ⟨l, rfl⟩ := j.surjective k
          exact ⟨hu.1 l, hu.2 l⟩
        · exact fun hu => ⟨fun l => hu (j l) |>.1, fun l => hu (j l) |>.2⟩
      rw [← hP.setIntegral_preimage_emb hPem, hset]
      simp only [hcoord]
      rw [setIntegral_congr_set (openQuadrant_ae_eq (FaceIndices i))]
      symm
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_quadrant _)
        (fun u hu k => (hu k).1) (fun u hu => ?_)
      have hn : ∃ j : FaceIndices i, R < u j := by
        have hnot : ¬ ∀ k : FaceIndices i, u k ≤ R := fun h =>
          hu.2 (fun k => ⟨hu.1 k, h k⟩)
        simpa only [not_forall, not_le] using hnot
      obtain ⟨j, hj⟩ := hn
      rw [(hcut _ (insertZero_mem_quadrant i hu.1) ⟨j.val, by
        rw [insertZero_apply_ne _ _ _ j.property]
        exact hj.le⟩).1]
      rfl
    have hrestrict : (∫ x in quadrant (Fin (n + 1)), ∑ i, D x (coordinateBasis i) i) =
        ∫ x in B, ∑ i, D x (coordinateBasis i) i := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_quadrant _) hB
        (fun x hx => (hcut x hx.1 ?_).2)
      have hnot : ¬ ∀ i : Fin (n + 1), x i ≤ R := fun h => hx.2 ⟨hx.1, h⟩
      push Not at hnot
      exact hnot.imp fun _ hi => hi.le
    rw [hrestrict, ← he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding, eB, hbox]
    simp only [hupper, hlower, zero_sub]

section Metric

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M]

private theorem metricMatrix_posDef (g : MetricField (n := n) (M := M))
    (a : M) {z : E n} (hz : z ∈ (coordinates a).target) :
    (metricMatrix g a z).PosDef := by
  let p := (coordinates a).symm z
  let L : E n →L[ℝ] TangentSpace (Q n) p :=
    mfderivWithin 𝓘(ℝ, E n) (Q n) (coordinates a).symm (range (Q n)) z
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := Q n) (x := a) hz
  have hL : Function.Injective L := by
    obtain ⟨e, he⟩ := hinv
    change (e : TangentSpace 𝓘(ℝ, E n) z →L[ℝ] TangentSpace (Q n) p) = L at he
    rw [← he]
    exact e.injective
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    change g.inner p (L (coordinateBasis j)) (L (coordinateBasis i)) =
      g.inner p (L (coordinateBasis i)) (L (coordinateBasis j))
    exact g.symm p _ _
  · intro v hv
    let u := WithLp.toLp 2 v
    have hu : u ≠ (0 : E n) := by
      intro h
      exact hv (congrArg WithLp.ofLp h)
    have hLu : L u ≠ 0 := fun h => hu (hL (h.trans L.map_zero.symm))
    have hrepr : u = ∑ i, v i • coordinateBasis i := by
      simpa only [coordinateBasis, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u).symm
    have hLsum : L u = ∑ i, v i • L (coordinateBasis i) := by
      conv_lhs => rw [hrepr]
      rw [show L (∑ i, v i • coordinateBasis i) = ∑ i, L (v i • coordinateBasis i) from
        map_sum L _ _]
      exact Finset.sum_congr rfl fun i _ => L.map_smul (v i) (coordinateBasis i)
    have heq : g.inner p (L u) (L u) = dotProduct (star v) ((metricMatrix g a z).mulVec v) := by
      simp only [hLsum, map_sum, map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, star_trivial,
        metricMatrix, Matrix.of_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change v i * (v j * g.inner p (L (coordinateBasis j)) (L (coordinateBasis i))) =
        v i * (g.inner p (L (coordinateBasis i)) (L (coordinateBasis j)) * v j)
      rw [g.symm p (L (coordinateBasis j)) (L (coordinateBasis i)), mul_comm (v j)]
    rw [← heq]
    exact g.pos p _ hLu

private theorem volumeDensity_pos (g : MetricField (n := n) (M := M))
    (a : M) {z : E n} (hz : z ∈ (coordinates a).target) :
    0 < volumeDensity g a z :=
  Real.sqrt_pos.2 (metricMatrix_posDef g a hz).det_pos

private theorem adjugate_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    A.adjugate i i =
      (A.submatrix (Subtype.val : FaceIndices i → Fin n) Subtype.val).det := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul]
    simp only [neg_sq, one_pow, one_mul]
    exact Matrix.det_submatrix_equiv_self (faceEquiv i)
      (A.submatrix (Subtype.val : FaceIndices i → Fin (n + 1)) Subtype.val)

private theorem face_flux_density (g : MetricField (n := n) (M := M))
    (a : M) {z : E n} (hz : z ∈ (coordinates a).target) (i : Fin n) (v : E n) :
    normalPairing g a z i v * faceDensity g a z i = -(volumeDensity g a z * v i) := by
  let A := metricMatrix g a z
  let B := A.submatrix (Subtype.val : FaceIndices i → Fin n) (Subtype.val : FaceIndices i → Fin n)
  have hA := metricMatrix_posDef g a hz
  have hdetA : 0 < A.det := hA.det_pos
  have hdetB : 0 < B.det := (hA.submatrix Subtype.val_injective).det_pos
  have hinv : A⁻¹ i i = B.det / A.det := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      adjugate_diag, B]
    exact mul_comm _ _
  change -v i / Real.sqrt (A⁻¹ i i) * Real.sqrt B.det = -(Real.sqrt A.det * v i)
  rw [hinv, Real.sqrt_div hdetB.le]
  have h₁ := (Real.sqrt_pos.2 hdetA).ne'
  have h₂ := (Real.sqrt_pos.2 hdetB).ne'
  field_simp

end Metric
private theorem range_Q (n : ℕ) : range (Q n) = quadrant (Fin n) :=
  range_euclideanQuadrant n

private theorem quadrant_divergence_of_compact {n : ℕ} (W : E n → E n)
    (hW : ContDiffOn ℝ ∞ W (quadrant (Fin n))) (K : Set (E n)) (hK : IsCompact K)
    (hzero : ∀ x ∈ quadrant (Fin n) \ K, W x = 0) :
    (∫ x in quadrant (Fin n),
      ∑ i, fderivWithin ℝ W (quadrant (Fin n)) x (coordinateBasis i) i) =
      ∑ i : Fin n, -(∫ u in openQuadrant (FaceIndices i), W (insertZero i u) i) := by
  let S := quadrant (Fin n)
  let D := fderivWithin ℝ W S
  have hS : IsClosed S := (isClosed_Ici (a := (0 : Fin n → ℝ))).preimage (PiLp.continuous_ofLp 2 _)
  have huniq : UniqueDiffOn ℝ S := by
    rw [show S = range (Q n) from (range_Q n).symm]
    exact (Q n).uniqueDiffOn
  have hD (x : E n) (hx : x ∈ S \ K) : D x = 0 := by
    have heq : W =ᶠ[𝓝[S] x] (0 : E n → E n) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hx.2)]
        with y hy hy'
      exact hzero y ⟨hy, hy'⟩
    rw [show D x = fderivWithin ℝ W S x from rfl,
      heq.fderivWithin_eq_of_mem hx.1, fderivWithin_zero]
    rfl
  refine quadrant_divergence W D hW.continuousOn (fun x hx => ?_) ?_ ?_
  · have hx' : S ∈ 𝓝 x := mem_interior_iff_mem_nhds.1
      (show x ∈ interior S by rwa [show interior S = openQuadrant (Fin n)
        from interior_euclideanQuadrant n 2 0])
    exact ((hW.differentiableOn (by simp) x (mem_of_mem_nhds hx')).hasFDerivWithinAt).hasFDerivAt hx'
  · have hc : ContinuousOn (fun x => ∑ i, D x (coordinateBasis i) i) S := by
      have hdc : ContinuousOn D S := (hW.fderivWithin huniq (m := 0) (by simp)).continuousOn
      exact continuousOn_finset_sum _ fun i _ =>
        (PiLp.continuous_apply 2 _ i).comp_continuousOn (hdc.clm_apply continuousOn_const)
    have h₁ := (hc.mono (inter_subset_left : S ∩ K ⊆ S)).integrableOn_compact (μ := volume)
      (hK.inter_left hS)
    have h₂ : IntegrableOn (fun x => ∑ i, D x (coordinateBasis i) i) (S \ K) := by
      refine (integrableOn_zero (μ := volume)).congr_fun (fun x hx => ?_)
        (hS.measurableSet.diff hK.isClosed.measurableSet)
      simp [hD x hx]
    change IntegrableOn _ S volume
    rw [← inter_union_sdiff S K]
    exact h₁.union h₂
  · obtain ⟨b, hb⟩ := hK.bddAbove_image (f := fun x => ‖x‖) continuous_norm.continuousOn
    refine ⟨max 0 b + 1, by positivity, fun x hx hx' => ?_⟩
    have hxK : x ∉ K := by
      intro h
      obtain ⟨i, hi⟩ := hx'
      have hle := hb (mem_image_of_mem (fun x => ‖x‖) h)
      have hi' : x i ≤ ‖x‖ := (le_abs_self _).trans (PiLp.norm_apply_le x i)
      linarith [le_max_right 0 b]
    exact ⟨hzero x ⟨hx, hxK⟩, by simp [hD x ⟨hx, hxK⟩]⟩

private theorem chart_quadrant_divergence {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] (a : M) (W : E n → E n)
    (hW : ContDiffOn ℝ ∞ W (coordinates (n := n) a).target)
    (K : Set (E n)) (hK : IsCompact K) (hKT : K ⊆ (coordinates (n := n) a).target)
    (hzero : ∀ x ∈ (coordinates (n := n) a).target \ K, W x = 0) :
    (∫ x in (coordinates (n := n) a).target,
      ∑ i, fderivWithin ℝ W (coordinates (n := n) a).target x (coordinateBasis i) i) =
      ∑ i : Fin n, -(∫ u in {u ∈ openQuadrant (FaceIndices i) |
          insertZero i u ∈ (coordinates (n := n) a).target}, W (insertZero i u) i) := by
  classical
  let T := (coordinates (n := n) a).target
  let S := quadrant (Fin n)
  let W₀ := T.indicator W
  have hTS : T ⊆ S := by
    rw [show S = range (Q n) from (range_Q n).symm]
    exact extChartAt_target_subset_range (I := Q n) a
  have hout : ∀ x ∈ S \ K, W₀ x = 0 := fun x hx => by
    by_cases h : x ∈ T
    · exact (indicator_of_mem h _).trans (hzero x ⟨h, hx.2⟩)
    · exact indicator_of_notMem h _
  have hN (x : E n) (hx : x ∈ T) : T ∈ 𝓝[S] x := by
    rw [show S = range (Q n) from (range_Q n).symm]
    exact extChartAt_target_mem_nhdsWithin_of_mem hx
  have hE (x : E n) (hx : x ∈ T) : W₀ =ᶠ[𝓝[S] x] W :=
    Filter.mem_of_superset (hN x hx) fun _ hy => indicator_of_mem hy _
  have h₀ : ContDiffOn ℝ ∞ W₀ S := by
    intro x hx
    by_cases hxT : x ∈ T
    · exact ((hW x hxT).mono_of_mem_nhdsWithin (hN x hxT)).congr_of_eventuallyEq
        (hE x hxT) (indicator_of_mem hxT _)
    · have heq : W₀ =ᶠ[𝓝[S] x] (0 : E n → E n) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds (fun h => hxT (hKT h)))]
          with y hy hy'
        exact hout y ⟨hy, hy'⟩
      exact contDiffWithinAt_const.congr_of_eventuallyEq heq (indicator_of_notMem hxT _)
  have h₁ := quadrant_divergence_of_compact W₀ h₀ K hK hout
  have hS : MeasurableSet S := measurableSet_quadrant _
  have huniq : UniqueDiffOn ℝ S := by
    rw [show S = range (Q n) from (range_Q n).symm]
    exact (Q n).uniqueDiffOn
  have htrace (x : E n) (hx : x ∈ T) : fderivWithin ℝ W₀ S x = fderivWithin ℝ W T x := by
    rw [(hE x hx).fderivWithin_eq (indicator_of_mem hx _),
      fderivWithin_of_mem_nhdsWithin (hN x hx) (huniq x (hTS hx))
        (hW.differentiableOn (by simp) x hx)]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hTS (f := fun x =>
      ∑ i, fderivWithin ℝ W₀ S x (coordinateBasis i) i) (fun x hx => ?_)] at h₁
  · have hT : MeasurableSet T := by
      rw [show T = (Q n).symm ⁻¹' (chartAt (EuclideanQuadrant n) a).target ∩ range (Q n)
        from extChartAt_target (Q n) a, range_Q]
      exact ((Q n).continuous_symm.isOpen_preimage _ (chartAt _ a).open_target).measurableSet.inter hS
    rw [setIntegral_congr_fun hT (fun x hx => by rw [htrace x hx])] at h₁
    rw [h₁]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    have hq : MeasurableSet (openQuadrant (FaceIndices i)) := by
      rw [show openQuadrant (FaceIndices i) =
          ⋂ j : FaceIndices i, {u | 0 < u j} by ext u; simp [openQuadrant]]
      exact (isOpen_iInter_of_finite
        (fun j => isOpen_lt continuous_const (PiLp.continuous_apply 2 _ j))).measurableSet
    have hI : Continuous (insertZero i) := by
      apply (PiLp.continuous_toLp 2 _).comp
      refine continuous_pi fun j => ?_
      by_cases hj : j ≠ i
      · simpa only [dif_pos hj] using PiLp.continuous_apply 2 (fun _ : FaceIndices i => ℝ) ⟨j, hj⟩
      · simp only [dif_neg hj]
        exact continuous_const
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hq (fun _ h => h.1) ?_).trans
      (setIntegral_congr_fun (hq.inter (hT.preimage hI.measurable)) ?_)
    · intro u hu
      change (T.indicator W (insertZero i u)) i = 0
      rw [indicator_of_notMem (fun h => hu.2 ⟨hu.1, h⟩)]
      rfl
    · intro u hu
      change (T.indicator W (insertZero i u)) i = W (insertZero i u) i
      rw [indicator_of_mem hu.2]
  · have heq : W₀ =ᶠ[𝓝[S] x] (0 : E n → E n) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds (fun h => hx.2 (hKT h)))]
        with y hy hy'
      exact hout y ⟨hy, hy'⟩
    simp only [heq.fderivWithin_eq_of_mem hx.1, fderivWithin_zero,
      ContinuousLinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const_zero]

section Smooth

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M]

private theorem vectorInChart_smooth (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M))) (a : M) :
    ContDiffOn ℝ ∞ (vectorInChart X a) (coordinates a).target := by
  let e := trivializationAt (E n) (TangentSpace (Q n) : M → Type _) a
  have hbase : e.baseSet = (coordinates (n := n) a).source := by
    rw [show e.baseSet = (chartAt (EuclideanQuadrant n) a).source from
      TangentBundle.trivializationAt_baseSet a, extChartAt_source]
  have he : MapsTo (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M))
      (coordinates (n := n) a).source e.source := fun p hp =>
    e.mem_source.2 (hbase.symm ▸ hp : p ∈ e.baseSet)
  have hs := (e.contMDiffOn_iff he).1 hX.contMDiffOn
  refine (hs.2.comp (contMDiffOn_extChartAt_symm (I := Q n) a)
    (fun _ hx => (coordinates (n := n) a).map_target hx)).contDiffOn.congr ?_
  intro z hz
  let p := (coordinates (n := n) a).symm z
  have hp : p ∈ (coordinates (n := n) a).source := (coordinates (n := n) a).map_target hz
  have hpe : p ∈ e.baseSet := hbase.symm ▸ hp
  change mfderiv (Q n) 𝓘(ℝ, E n) (coordinates a) p (X p) =
    (e (⟨p, X p⟩ : TangentBundle (Q n) M)).2
  have hp' : p ∈ (chartAt (EuclideanQuadrant n) a).source := by
    rwa [← extChartAt_source (Q n)]
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hpe,
    show e.continuousLinearMapAt ℝ p = mfderiv (Q n) 𝓘(ℝ, E n) (coordinates a) p from
      TangentBundle.continuousLinearMapAt_trivializationAt hp']
  rfl

private theorem metricMatrix_apply_smooth (g : MetricField (n := n) (M := M))
    (a : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun z => metricMatrix g a z i j) (coordinates a).target := by
  let e := trivializationAt (E n) (TangentSpace (Q n) : M → Type _) a
  have hbase : e.baseSet = (coordinates (n := n) a).source := by
    rw [show e.baseSet = (chartAt (EuclideanQuadrant n) a).source from
      TangentBundle.trivializationAt_baseSet a, extChartAt_source]
  have hsec (k : Fin n) : ContMDiffOn (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, e.symmL ℝ p (coordinateBasis k)⟩ : TangentBundle (Q n) M)) e.baseSet := by
    have ht : MapsTo (fun p => (p, coordinateBasis k)) e.baseSet e.target := by
      intro p hp
      rw [e.target_eq]
      exact ⟨hp, mem_univ _⟩
    refine (e.contMDiffOn_symm.comp (contMDiffOn_id.prodMk contMDiffOn_const) ht).congr ?_
    intro p hp
    rw [e.symmL_apply hp, e.mk_symm hp]
    rfl
  have hinner : ContMDiffOn (Q n) 𝓘(ℝ, ℝ) ∞
      (fun p => g.inner p (e.symmL ℝ p (coordinateBasis i)) (e.symmL ℝ p (coordinateBasis j)))
      e.baseSet := by
    intro p hp
    have h := (g.contMDiff.contMDiffOn (s := e.baseSet)).clm_bundle_apply₂
      (E₃ := Bundle.Trivial M ℝ) (hsec i) (hsec j) p hp
    exact (Bundle.contMDiffWithinAt_totalSpace.mp h).2
  refine (hinner.comp (contMDiffOn_extChartAt_symm (I := Q n) a)
    (fun _ hx => hbase.symm ▸ (coordinates (n := n) a).map_target hx)).contDiffOn.congr ?_
  intro z hz
  let p := (coordinates (n := n) a).symm z
  have hp : p ∈ (coordinates (n := n) a).source := (coordinates (n := n) a).map_target hz
  change g.inner p
      (mfderivWithin 𝓘(ℝ, E n) (Q n) (coordinates a).symm (range (Q n)) z (coordinateBasis i))
      (mfderivWithin 𝓘(ℝ, E n) (Q n) (coordinates a).symm (range (Q n)) z (coordinateBasis j)) =
    g.inner p (e.symmL ℝ p (coordinateBasis i)) (e.symmL ℝ p (coordinateBasis j))
  have hp' : p ∈ (chartAt (EuclideanQuadrant n) a).source := by
    rwa [← extChartAt_source (Q n)]
  rw [show e.symmL ℝ p = mfderivWithin 𝓘(ℝ, E n) (Q n) (coordinates a).symm
      (range (Q n)) (coordinates a p) from TangentBundle.symmL_trivializationAt hp']
  rw [show coordinates a p = z from (coordinates (n := n) a).right_inv hz]
  rfl

private theorem volumeDensity_smooth (g : MetricField (n := n) (M := M)) (a : M) :
    ContDiffOn ℝ ∞ (volumeDensity g a) (coordinates a).target := by
  have hd : ContDiffOn ℝ ∞ (fun z => (metricMatrix g a z).det) (coordinates a).target := by
    simp only [Matrix.det_apply]
    apply ContDiffOn.sum
    intro σ _
    apply ContDiffOn.const_smul
    exact contDiffOn_prod fun i _ => metricMatrix_apply_smooth g a (σ i) i
  intro z hz
  exact (Real.contDiffAt_sqrt (metricMatrix_posDef g a hz).det_pos.ne').comp_contDiffWithinAt z (hd z hz)

end Smooth

section ChartDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M]

private noncomputable def weightedVector (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M)) (a : M) (z : E n) : E n :=
  volumeDensity g a z • vectorInChart X a z

private noncomputable def chartTrace {n : ℕ} (L : E n →L[ℝ] E n) : ℝ :=
  ∑ i, L (coordinateBasis i) i

private theorem weightedVector_smooth (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M))) (a : M) :
    ContDiffOn ℝ ∞ (weightedVector g X a) (coordinates a).target :=
  (volumeDensity_smooth g a).smul (vectorInChart_smooth X hX a)

private theorem fderivWithin_chartFun_apply (f : M → ℝ) (hf : ContMDiff (Q n) 𝓘(ℝ, ℝ) ∞ f)
    (X : VectorField (n := n) (M := M)) (a : M) {z : E n} (hz : z ∈ (coordinates a).target) :
    fderivWithin ℝ (f ∘ (coordinates a).symm) (coordinates a).target z (vectorInChart X a z) =
      mfderiv (Q n) 𝓘(ℝ, ℝ) f ((coordinates a).symm z) (X ((coordinates a).symm z)) := by
  let c := coordinates (n := n) a
  have hf' := hf.mdifferentiable (by simp) (c.symm z)
  have hc := mdifferentiableWithinAt_extChartAt_symm (I := Q n) hz
  have hR : z ∈ range (Q n) := extChartAt_target_subset_range a hz
  have hT : c.target ∈ 𝓝[range (Q n)] z := extChartAt_target_mem_nhdsWithin_of_mem hz
  have hcomp := mfderiv_comp_mfderivWithin z hf' hc
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 ((Q n).uniqueDiffOn z hR))
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  have hd : DifferentiableWithinAt ℝ (f ∘ c.symm) c.target z :=
    (((hf.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (I := Q n) a)
      (fun _ _ => mem_univ _)).contDiffOn.differentiableOn (by simp) z hz)
  have he := fderivWithin_of_mem_nhdsWithin hT ((Q n).uniqueDiffOn z hR) hd
  change fderivWithin ℝ (f ∘ c.symm) c.target z (vectorInChart X a z) = _
  rw [← he, hcomp]
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hz
  change mfderiv (Q n) 𝓘(ℝ, ℝ) f (c.symm z)
      ((mfderivWithin 𝓘(ℝ, E n) (Q n) c.symm (range (Q n)) z ∘L
        mfderiv (Q n) 𝓘(ℝ, E n) c (c.symm z)) (X (c.symm z))) = _
  rw [hi]
  rfl

private theorem chartTrace_smul_fderivWithin {n : ℕ} (f : E n → ℝ) (V : E n → E n)
    (s : Set (E n)) {z : E n} (hz : UniqueDiffWithinAt ℝ s z)
    (hf : DifferentiableWithinAt ℝ f s z) (hV : DifferentiableWithinAt ℝ V s z) :
    chartTrace (fderivWithin ℝ (fun y => f y • V y) s z) =
      (fderivWithin ℝ f s z) (V z) + f z * chartTrace (fderivWithin ℝ V s z) := by
  rw [fderivWithin_fun_smul hz hf hV]
  let A := fderivWithin ℝ V s z
  let L := fderivWithin ℝ f s z
  have hrepr : V z = ∑ i, V z i • coordinateBasis i := by
    simpa only [coordinateBasis, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (V z)).symm
  have hL : L (V z) = ∑ i, L (coordinateBasis i) * V z i := by
    conv_lhs => rw [hrepr]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  change chartTrace (f z • A + L.smulRight (V z)) = L (V z) + f z * chartTrace A
  simp only [chartTrace, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hL]
  exact add_comm _ _

private theorem chartTrace_smul_weightedVector (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)))
    (a : M) (f : M → ℝ) (hf : ContMDiff (Q n) 𝓘(ℝ, ℝ) ∞ f)
    {z : E n} (hz : z ∈ (coordinates a).target) :
    chartTrace (fderivWithin ℝ (fun y => f ((coordinates a).symm y) • weightedVector g X a y)
      (coordinates a).target z) =
      HMul.hMul (α := ℝ) (β := ℝ) (γ := ℝ) (volumeDensity g a z)
        (mfderiv (Q n) 𝓘(ℝ, ℝ) f ((coordinates a).symm z) (X ((coordinates a).symm z))) +
      f ((coordinates a).symm z) *
        chartTrace (fderivWithin ℝ (weightedVector g X a) (coordinates a).target z) := by
  let c := coordinates (n := n) a
  have hd : DifferentiableWithinAt ℝ (f ∘ c.symm) c.target z :=
    ((hf.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (I := Q n) a)
      (fun _ _ => mem_univ _)).contDiffOn.differentiableOn (by simp) z hz
  rw [show (fun y => f (c.symm y) • weightedVector g X a y) =
      (fun y => (f ∘ c.symm) y • weightedVector g X a y) from rfl,
    chartTrace_smul_fderivWithin _ _ _
      (uniqueDiffOn_extChartAt_target (I := Q n) a z hz) hd
      ((weightedVector_smooth g X hX a).differentiableOn (by simp) z hz)]
  rw [weightedVector, map_smul, smul_eq_mul, fderivWithin_chartFun_apply f hf X a hz]
  rfl

end ChartDerivative

section Overlap

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M]

private noncomputable def chartFrame (a p : M) :
    TangentSpace (Q n) p →L[ℝ] E n :=
  (trivializationAt (E n) (TangentSpace (Q n)) a).continuousLinearMapAt ℝ p

private noncomputable def chartFrameInv (a p : M) :
    E n →L[ℝ] TangentSpace (Q n) p :=
  (trivializationAt (E n) (TangentSpace (Q n)) a).symmL ℝ p

private theorem chartFrame_left_inv (a : M) {p : M}
    (hp : p ∈ (coordinates (n := n) a).source) (v : TangentSpace (Q n) p) :
    chartFrameInv (n := n) a p (chartFrame (n := n) a p v) = v := by
  apply Bundle.Trivialization.symmL_continuousLinearMapAt
  simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (Q n)] using hp

private theorem chartFrame_right_inv (a : M) {p : M}
    (hp : p ∈ (coordinates (n := n) a).source) (v : E n) :
    chartFrame (n := n) a p (chartFrameInv (n := n) a p v) = v := by
  apply Bundle.Trivialization.continuousLinearMapAt_symmL
  simpa only [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (Q n)] using hp

private theorem chartFrame_eq (a : M) {p : M} (hp : p ∈ (coordinates (n := n) a).source) :
    chartFrame (n := n) a p = mfderiv (Q n) 𝓘(ℝ, E n) (coordinates (n := n) a) p := by
  rw [extChartAt_source (Q n)] at hp
  exact TangentBundle.continuousLinearMapAt_trivializationAt hp

private theorem chartFrameInv_eq (a : M) {p : M}
    (hp : p ∈ (coordinates (n := n) a).source) :
    chartFrameInv (n := n) a p = mfderivWithin 𝓘(ℝ, E n) (Q n) (coordinates a).symm
      (range (Q n)) (coordinates a p) := by
  rw [extChartAt_source (Q n)] at hp
  exact TangentBundle.symmL_trivializationAt hp

private noncomputable def transitionDeriv (a b p : M) : E n →L[ℝ] E n :=
  (chartFrame (n := n) b p).comp (chartFrameInv (n := n) a p)

private theorem transition_hasFDerivWithinAt (a b : M) {p : M}
    (ha : p ∈ (coordinates (n := n) a).source) (hb : p ∈ (coordinates (n := n) b).source) :
    HasFDerivWithinAt ((coordinates b) ∘ (coordinates a).symm)
      (transitionDeriv (n := n) a b p) (range (Q n)) (coordinates a p) := by
  let za := coordinates (n := n) a p
  have haz : za ∈ (coordinates (n := n) a).target := (coordinates (n := n) a).map_source ha
  have hleft : (coordinates (n := n) a).symm za = p := (coordinates (n := n) a).left_inv ha
  have hd := (mdifferentiableAt_extChartAt (I := Q n) (x := b)
    (show p ∈ (chartAt (EuclideanQuadrant n) b).source by
      rwa [← extChartAt_source (Q n)])).hasMFDerivAt
  have hi := (mdifferentiableWithinAt_extChartAt_symm (I := Q n) haz).hasMFDerivWithinAt
  rw [← hleft] at hd
  have h := hd.comp_hasMFDerivWithinAt za hi
  rw [transitionDeriv, chartFrame_eq b hb, chartFrameInv_eq a ha]
  rw [hleft] at h
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h

private theorem transition_vector (X : VectorField (n := n) (M := M)) (a b : M) {p : M}
    (ha : p ∈ (coordinates (n := n) a).source) (hb : p ∈ (coordinates (n := n) b).source) :
    transitionDeriv (n := n) a b p (vectorInChart X a (coordinates a p)) =
      vectorInChart X b (coordinates b p) := by
  have hv (c : M) (hc : p ∈ (coordinates (n := n) c).source) :
      vectorInChart X c (coordinates c p) = chartFrame (n := n) c p (X p) := by
    unfold vectorInChart
    change (mfderiv (Q n) 𝓘(ℝ, E n) (coordinates c)
      ((coordinates (n := n) c).symm (coordinates c p)))
      (X ((coordinates (n := n) c).symm (coordinates c p))) = _
    rw [(coordinates (n := n) c).left_inv hc, chartFrame_eq c hc]
    rfl
  rw [hv a ha, hv b hb]
  change chartFrame (n := n) b p (chartFrameInv (n := n) a p (chartFrame (n := n) a p (X p))) = _
  rw [chartFrame_left_inv a ha]

private theorem transition_volumeDensity (g : MetricField (n := n) (M := M)) (a b : M)
    {p : M} (ha : p ∈ (coordinates (n := n) a).source) (hb : p ∈ (coordinates (n := n) b).source) :
    volumeDensity g a (coordinates a p) =
      |(transitionDeriv (n := n) a b p).det| * volumeDensity g b (coordinates b p) := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let D := transitionDeriv (n := n) a b p
  let G : LinearMap.BilinForm ℝ (TangentSpace (Q n) p) :=
    { toFun := fun v => (g.inner p v).toLinearMap
      map_add' := fun v w => by ext u; simp
      map_smul' := fun r v => by ext u; simp }
  let L (c : M) := (chartFrameInv (n := n) c p).toLinearMap
  let GB := G.comp (L b) (L b)
  have hM (c : M) (hc : p ∈ (coordinates (n := n) c).source) :
      metricMatrix g c (coordinates c p) = LinearMap.BilinForm.toMatrix e (G.comp (L c) (L c)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply, metricMatrix, Matrix.of_apply]
    change g.inner ((coordinates c).symm (coordinates c p))
        (mfderivWithin 𝓘(ℝ, E n) (Q n) (coordinates c).symm (range (Q n))
          (coordinates c p) (coordinateBasis i))
        (mfderivWithin 𝓘(ℝ, E n) (Q n) (coordinates c).symm (range (Q n))
          (coordinates c p) (coordinateBasis j)) =
      g.inner p (chartFrameInv (n := n) c p (coordinateBasis i))
        (chartFrameInv (n := n) c p (coordinateBasis j))
    rw [chartFrameInv_eq c hc, (coordinates (n := n) c).left_inv hc]
    rfl
  have hGB : G.comp (L a) (L a) = GB.comp D.toLinearMap D.toLinearMap := by
    ext v w
    simp only [GB, LinearMap.BilinForm.comp_apply]
    change g.inner p (chartFrameInv (n := n) a p v) (chartFrameInv (n := n) a p w) =
      g.inner p (chartFrameInv (n := n) b p (chartFrame (n := n) b p (chartFrameInv (n := n) a p v)))
        (chartFrameInv (n := n) b p (chartFrame (n := n) b p (chartFrameInv (n := n) a p w)))
    rw [chartFrame_left_inv b hb, chartFrame_left_inv b hb]
  have hdet : (metricMatrix g a (coordinates a p)).det =
      D.det ^ 2 * (metricMatrix g b (coordinates b p)).det := by
    rw [hM a ha, hGB, LinearMap.BilinForm.toMatrix_comp e e GB, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, hM b hb]
    ring
  unfold volumeDensity
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Overlap

private theorem basis_coord {n : ℕ} (i j : Fin n) :
    coordinateBasis i j = if j = i then 1 else 0 := by
  simp [coordinateBasis, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private theorem convex_quadrant (n : ℕ) : Convex ℝ (quadrant (Fin n)) := by
  intro x hx y hy r s hr hs _ j
  exact add_nonneg (mul_nonneg hr (hx j)) (mul_nonneg hs (hy j))

private theorem basis_posTangentCone {n : ℕ} {x : E n} (hx : x ∈ quadrant (Fin n)) (k : Fin n) :
    coordinateBasis k ∈ posTangentConeAt (quadrant (Fin n)) x := by
  have hy : coordinateBasis k + x ∈ quadrant (Fin n) := by
    intro j
    change 0 ≤ coordinateBasis k j + x j
    rw [basis_coord]
    exact add_nonneg (by split <;> norm_num) (hx j)
  simpa only [add_sub_cancel_right] using sub_mem_posTangentConeAt_of_openSegment_subset
    ((convex_quadrant n).openSegment_subset hx hy)

private theorem neg_basis_posTangentCone {n : ℕ} {x : E n} (hx : x ∈ quadrant (Fin n))
    (k : Fin n) (hk : 0 < x k) :
    -coordinateBasis k ∈ posTangentConeAt (quadrant (Fin n)) x := by
  refine mem_tangentConeAt_of_add_smul_mem (𝕜 := ℝ≥0)
    (Filter.tendsto_id'.mpr <| nhdsGT_le_nhdsNE (0 : ℝ≥0)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < ⟨x k, hk.le⟩ from hk)] with t ht
  intro j
  change 0 ≤ x j + (t : ℝ) * -(coordinateBasis k j)
  rw [basis_coord]
  split
  · rename_i hj
    subst j
    have ht' : (t : ℝ) < x k := ht.2
    linarith
  · simpa using hx j

private theorem face_row {n : ℕ} {φ : E n → E n} {A : E n →L[ℝ] E n} {x : E n}
    (hx : x ∈ quadrant (Fin n)) (hφ : HasFDerivWithinAt φ A (quadrant (Fin n)) x)
    (hmap : ∀ᶠ z in 𝓝[quadrant (Fin n)] x, φ z ∈ quadrant (Fin n))
    (i j : Fin n) (hi : ∀ k ≠ i, 0 < x k) (hj : φ x j = 0) :
    (∀ k ≠ i, A (coordinateBasis k) j = 0) ∧ 0 ≤ A (coordinateBasis i) j := by
  let L : E n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) j
  have hm : IsLocalMinOn (L ∘ φ) (quadrant (Fin n)) x := by
    filter_upwards [hmap] with z hz
    change φ x j ≤ φ z j
    rw [hj]
    exact hz j
  have hd := L.hasFDerivAt.comp_hasFDerivWithinAt x hφ
  exact ⟨fun k hk => hm.hasFDerivWithinAt_eq_zero hd (basis_posTangentCone hx k)
    (neg_basis_posTangentCone hx k (hi k hk)),
    hm.hasFDerivWithinAt_nonneg hd (basis_posTangentCone hx i)⟩

private theorem face_row_eval {n : ℕ} {A : E n →L[ℝ] E n} (i j : Fin n)
    (hzero : ∀ k ≠ i, A (coordinateBasis k) j = 0) (v : E n) :
    A v j = A (coordinateBasis i) j * v i := by
  have hrepr : v = ∑ k, v k • coordinateBasis k := by
    simpa only [coordinateBasis, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  let L : E n →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin n => ℝ) j).comp A
  change L v = L (coordinateBasis i) * v i
  conv_lhs => rw [hrepr]
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul, mul_comm]
  · intro k _ hk
    rw [map_smul]
    change v k * A (coordinateBasis k) j = 0
    rw [hzero k hk, mul_zero]
  · simp

private theorem abs_det_face_minor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) (hzero : ∀ k ≠ i, A j k = 0) (hpos : 0 ≤ A j i) :
    |A.det| = A j i * |(A.submatrix j.succAbove i.succAbove).det| := by
  rw [Matrix.det_succ_row A j, Finset.sum_eq_single i]
  · simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos]
  · intro k _ hk
    rw [hzero k hk, mul_zero, zero_mul]
  · simp

section Transfer

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (Q n) ∞ M]

private theorem measurableSet_chartTarget (a : M) :
    MeasurableSet (coordinates (n := n) a).target := by
  rw [extChartAt_target]
  exact ((chartAt (EuclideanQuadrant n) a).open_target.preimage (Q n).continuous_symm).measurableSet.inter
    (Q n).isClosed_range.measurableSet

private def overlapTarget (a b : M) : Set (E n) :=
  {z ∈ (coordinates (n := n) a).target |
    (coordinates (n := n) a).symm z ∈ (coordinates (n := n) b).source}

private theorem overlap_mem_nhdsWithin (a b : M) {z : E n} (hz : z ∈ overlapTarget a b) :
    overlapTarget a b ∈ 𝓝[range (Q n)] z := by
  have ht := extChartAt_target_mem_nhdsWithin_of_mem hz.1
  have hcont := continuousOn_extChartAt_symm (I := Q n) a z hz.1
  have hs := (isOpen_extChartAt_source (I := Q n) b).mem_nhds hz.2
  have hpre := hcont hs
  rw [nhdsWithin_extChartAt_target_eq_of_mem hz.1] at hpre
  exact Filter.inter_mem ht hpre

private theorem chartChange_hasDeriv (a b : M) {s : Set (E n)} (hs : s ⊆ overlapTarget a b)
    {z : E n} (hz : z ∈ s) :
    HasFDerivWithinAt ((coordinates b) ∘ (coordinates a).symm)
      (transitionDeriv (n := n) a b ((coordinates a).symm z)) s z := by
  have h := hs hz
  have hsrc := (coordinates (n := n) a).map_target h.1
  have hder := transition_hasFDerivWithinAt a b hsrc h.2
  rw [(coordinates (n := n) a).right_inv h.1] at hder
  exact hder.mono (fun x hx => extChartAt_target_subset_range a (hs hx).1)

private theorem chartChange_injOn (a b : M) {s : Set (E n)} (hs : s ⊆ overlapTarget a b) :
    InjOn ((coordinates (n := n) b) ∘ (coordinates (n := n) a).symm) s :=
  fun _ hx _ hy h =>
    (coordinates (n := n) a).symm.injOn (hs hx).1 (hs hy).1
      ((coordinates (n := n) b).injOn (hs hx).2 (hs hy).2 h)

private theorem chartChange_density (g : MetricField (n := n) (M := M)) (a b : M)
    {z : E n} (hz : z ∈ overlapTarget a b) :
    volumeDensity g a z = |(transitionDeriv (n := n) a b ((coordinates a).symm z)).det| *
      volumeDensity g b (coordinates b ((coordinates a).symm z)) := by
  have h := transition_volumeDensity g a b ((coordinates (n := n) a).map_target hz.1) hz.2
  rwa [(coordinates (n := n) a).right_inv hz.1] at h

private theorem overlap_transfer (g : MetricField (n := n) (M := M)) (a b : M)
    {s : Set (E n)} (hs : MeasurableSet s) (hab : s ⊆ overlapTarget a b) (F : M → ℝ) :
    (∫ y in ((coordinates b) ∘ (coordinates a).symm) '' s,
      F ((coordinates b).symm y) * volumeDensity g b y) =
    ∫ z in s, F ((coordinates a).symm z) * volumeDensity g a z := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun z hz => chartChange_hasDeriv a b hab hz) (chartChange_injOn a b hab)]
  apply setIntegral_congr_fun hs
  intro z hz
  simp only [Function.comp_apply, (coordinates (n := n) b).left_inv (hab hz).2, smul_eq_mul]
  rw [chartChange_density g a b (hab hz)]
  ring

private theorem overlap_transfer_integrable (g : MetricField (n := n) (M := M)) (a b : M)
    {s : Set (E n)} (hs : MeasurableSet s) (hab : s ⊆ overlapTarget a b) (F : M → ℝ) :
    IntegrableOn (fun y => F ((coordinates b).symm y) * volumeDensity g b y)
      (((coordinates b) ∘ (coordinates a).symm) '' s) ↔
    IntegrableOn (fun z => F ((coordinates a).symm z) * volumeDensity g a z) s := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun z hz => chartChange_hasDeriv a b hab hz) (chartChange_injOn a b hab)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hs] with z hz
  simp only [Function.comp_apply, (coordinates (n := n) b).left_inv (hab hz).2, smul_eq_mul]
  rw [chartChange_density g a b (hab hz)]
  ring

end Transfer

section Depth

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (Q n) ∞ M]

private theorem transition_surjective (a b : M) {p : M}
    (ha : p ∈ (coordinates (n := n) a).source) (hb : p ∈ (coordinates (n := n) b).source) :
    Function.Surjective (transitionDeriv (n := n) a b p) := by
  intro v
  refine ⟨chartFrame (n := n) a p (chartFrameInv (n := n) b p v), ?_⟩
  change chartFrame (n := n) b p (chartFrameInv (n := n) a p
    (chartFrame (n := n) a p (chartFrameInv (n := n) b p v))) = _
  rw [chartFrame_left_inv a ha, chartFrame_right_inv b hb]

private theorem chart_positive_iff (a : M) {p : M}
    (ha : p ∈ (coordinates (n := n) a).source) :
    (∀ i : Fin n, 0 < coordinates a p i) ↔ (Q n).IsInteriorPoint p := by
  let e := chartAt (EuclideanQuadrant n) a
  have he : p ∈ e.source := by rwa [extChartAt_source (Q n)] at ha
  have h := (Q n).isInteriorPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp)
    (chart_mem_atlas (EuclideanQuadrant n) a) he
  change (Q n).IsInteriorPoint p ↔ coordinates a p ∈ interior (coordinates a).target at h
  rw [h, extChartAt_target, interior_inter, (e.open_target.preimage (Q n).continuous_symm).interior_eq]
  have hz := (coordinates (n := n) a).map_source ha
  rw [extChartAt_target] at hz
  rw [mem_inter_iff, and_iff_right hz.1]
  rw [range_Q n]
  unfold quadrant
  rw [interior_euclideanQuadrant]
  rfl

private theorem transition_face_row (a b : M) {p : M}
    (ha : p ∈ (coordinates (n := n) a).source) (hb : p ∈ (coordinates (n := n) b).source)
    (i j : Fin n) (hi : ∀ k ≠ i, 0 < coordinates a p k) (hj : coordinates b p j = 0) :
    (∀ k ≠ i, transitionDeriv (n := n) a b p (coordinateBasis k) j = 0) ∧
      0 ≤ transitionDeriv (n := n) a b p (coordinateBasis i) j := by
  let z := coordinates (n := n) a p
  have hz : z ∈ overlapTarget a b :=
    ⟨(coordinates (n := n) a).map_source ha, by rwa [(coordinates (n := n) a).left_inv ha]⟩
  have hmap : ∀ᶠ y in 𝓝[quadrant (Fin n)] z,
      ((coordinates b) ∘ (coordinates a).symm) y ∈ quadrant (Fin n) := by
    rw [← range_Q n]
    filter_upwards [overlap_mem_nhdsWithin a b hz] with y hy
    exact extChartAt_target_subset_range b ((coordinates (n := n) b).map_source hy.2)
  have hd := transition_hasFDerivWithinAt a b ha hb
  rw [range_Q n] at hd
  have hzx : z ∈ quadrant (Fin n) := by
    rw [← range_Q n]
    exact extChartAt_target_subset_range a hz.1
  apply face_row hzx hd hmap i j hi
  simpa only [z, Function.comp_apply, (coordinates (n := n) a).left_inv ha] using hj

private theorem transition_unique_face (a b : M) {p : M}
    (ha : p ∈ (coordinates (n := n) a).source) (hb : p ∈ (coordinates (n := n) b).source)
    (i : Fin n) (hi0 : coordinates a p i = 0) (hip : ∀ k ≠ i, 0 < coordinates a p k) :
    ∃ j : Fin n, coordinates b p j = 0 ∧ ∀ k ≠ j, 0 < coordinates b p k := by
  have hnb : ¬ ∀ j : Fin n, 0 < coordinates b p j := by
    intro h
    have h' := (chart_positive_iff a ha).mpr ((chart_positive_iff b hb).mp h) i
    rw [hi0] at h'
    exact (lt_irrefl _ h')
  have hq : coordinates (n := n) b p ∈ quadrant (Fin n) := by
    rw [← range_Q n]
    exact extChartAt_target_subset_range b ((coordinates (n := n) b).map_source hb)
  push_neg at hnb
  obtain ⟨j, hj⟩ := hnb
  have hj0 := le_antisymm hj (hq j)
  refine ⟨j, hj0, fun k hk => lt_of_le_of_ne (hq k) ?_⟩
  intro hk0
  let A := transitionDeriv (n := n) a b p
  have hrowj := transition_face_row a b ha hb i j hip hj0
  have hrowk := transition_face_row a b ha hb i k hip hk0.symm
  obtain ⟨w, hw⟩ := transition_surjective a b ha hb (coordinateBasis k)
  obtain ⟨v, hv⟩ := transition_surjective a b ha hb (coordinateBasis j)
  have hvj : A (coordinateBasis i) j * v i = 1 := by
    rw [← face_row_eval i j hrowj.1 v, hv, basis_coord, if_pos rfl]
  have hwj : A (coordinateBasis i) j * w i = 0 := by
    rw [← face_row_eval i j hrowj.1 w, hw, basis_coord, if_neg (Ne.symm hk)]
  have hwi : w i = 0 := (mul_eq_zero.mp hwj).resolve_left (fun h => by simp [h] at hvj)
  have hwk := face_row_eval i k hrowk.1 w
  rw [hw, basis_coord, if_pos rfl, hwi, mul_zero] at hwk
  exact one_ne_zero hwk

end Depth


private theorem measurableSet_inter_preimage_continuousOn {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [MeasurableSpace A] [MeasurableSpace B]
    [OpensMeasurableSpace A] [BorelSpace B] {f : A → B} {s : Set A} {t : Set B}
    (hf : ContinuousOn f s) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ∩ f ⁻¹' t) := by
  have hc := (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  convert (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr (hc ht) using 1
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    exact ⟨⟨x, hx⟩, hxt, rfl⟩
  · rintro ⟨⟨x, hx⟩, hxt, rfl⟩
    exact ⟨hx, hxt⟩

section Weak

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant n) M]
  [IsManifold (Q n) ∞ M]

private noncomputable def chartDiv (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M)) (a p : M) : ℝ :=
  chartTrace (fderivWithin ℝ (weightedVector g X a) (coordinates a).target (coordinates a p)) /
    volumeDensity g a (coordinates a p)

private noncomputable def directional (f : M → ℝ) (X : VectorField (n := n) (M := M))
    (p : M) : ℝ := mfderiv (Q n) 𝓘(ℝ, ℝ) f p (X p)

private theorem chartTrace_continuousOn {W : E n → E n} {s : Set (E n)}
    (hW : ContDiffOn ℝ ∞ W s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (fun z => chartTrace (fderivWithin ℝ W s z)) s := by
  have hd := (hW.fderivWithin hs (m := 0) (by simp)).continuousOn
  exact continuousOn_finset_sum _ fun i _ =>
    (PiLp.continuous_apply 2 _ i).comp_continuousOn (hd.clm_apply continuousOn_const)

private theorem chartDiv_mul_density (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M)) (a : M) {z : E n} (hz : z ∈ (coordinates a).target) :
    chartDiv g X a ((coordinates a).symm z) * volumeDensity g a z =
      chartTrace (fderivWithin ℝ (weightedVector g X a) (coordinates a).target z) := by
  unfold chartDiv
  rw [(coordinates (n := n) a).right_inv hz, div_mul_cancel₀ _ (volumeDensity_pos g a hz).ne']

private theorem chartDiv_continuousOn (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M))) (a : M) :
    ContinuousOn (chartDiv g X a) (coordinates (n := n) a).source := by
  have h := (chartTrace_continuousOn (weightedVector_smooth g X hX a)
    (uniqueDiffOn_extChartAt_target (I := Q n) a)).div (volumeDensity_smooth g a).continuousOn
      (fun z hz => (volumeDensity_pos g a hz).ne')
  exact h.comp (continuousOn_extChartAt a) fun _ hp => (coordinates a).map_source hp

private theorem directional_continuousOn (f : M → ℝ) (hf : ContMDiff (Q n) 𝓘(ℝ, ℝ) ∞ f)
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M))) (a : M) :
    ContinuousOn (fun z => directional f X ((coordinates (n := n) a).symm z)) (coordinates (n := n) a).target := by
  have h : ContDiffOn ℝ ∞ (f ∘ (coordinates (n := n) a).symm) (coordinates a).target :=
    ((hf.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (I := Q n) a)
      (fun _ _ => mem_univ _)).contDiffOn
  exact ((h.fderivWithin (uniqueDiffOn_extChartAt_target (I := Q n) a) (m := 0) (by simp)).continuousOn.clm_apply
    (vectorInChart_smooth X hX a).continuousOn).congr
      (fun _ hz => (fderivWithin_chartFun_apply f hf X a hz).symm)

private theorem fderivWithin_zero_of_outside (f : M → ℝ) (a : M) {z : E n}
    (hz : z ∈ (coordinates (n := n) a).target) (h : (coordinates a).symm z ∉ tsupport f) :
    fderivWithin ℝ (f ∘ (coordinates (n := n) a).symm) (coordinates a).target z = 0 := by
  have hN : ∀ᶠ p in 𝓝 ((coordinates (n := n) a).symm z), f p = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with p hp
    exact Function.notMem_support.mp (fun hm => hp (subset_closure hm))
  have heq : f ∘ (coordinates (n := n) a).symm =ᶠ[𝓝[(coordinates (n := n) a).target] z] 0 :=
    (continuousOn_extChartAt_symm a z hz).eventually hN
  rw [heq.fderivWithin_eq_of_mem hz, fderivWithin_zero]
  rfl

private theorem directional_zero_of_outside (f : M → ℝ) (hf : ContMDiff (Q n) 𝓘(ℝ, ℝ) ∞ f)
    (X : VectorField (n := n) (M := M)) {p : M} (hp : p ∉ tsupport f) :
    directional f X p = 0 := by
  have h := mem_extChartAt_source (I := Q n) p
  have hz := (coordinates (n := n) p).map_source h
  have hd := fderivWithin_chartFun_apply f hf X p hz
  have hp' : (coordinates (n := n) p).symm (coordinates p p) ∉ tsupport f := by
    simpa only [(coordinates (n := n) p).left_inv h] using hp
  rw [fderivWithin_zero_of_outside f p hz hp', ContinuousLinearMap.zero_apply,
    (coordinates (n := n) p).left_inv h] at hd
  exact hd.symm

private theorem chart_image_subset (a : M) {K : Set M}
    (hK : K ⊆ (coordinates (n := n) a).source) :
    coordinates a '' K ⊆ (coordinates (n := n) a).target :=
  image_subset_iff.mpr (fun _ hp => (coordinates a).map_source (hK hp))

private theorem chart_image_compact (a : M) {K : Set M} (hc : IsCompact K)
    (hK : K ⊆ (coordinates (n := n) a).source) : IsCompact (coordinates (n := n) a '' K) :=
  hc.image_of_continuousOn ((continuousOn_extChartAt a).mono hK)

private theorem chart_change_image (a b : M) {K : Set M}
    (ha : K ⊆ (coordinates (n := n) a).source) :
    ((coordinates (n := n) b) ∘ (coordinates (n := n) a).symm) ''
      (coordinates (n := n) a '' K) = coordinates (n := n) b '' K := by
  rw [image_image]
  exact image_congr (fun p hp => by simp only [Function.comp_apply, (coordinates (n := n) a).left_inv (ha hp)])

private theorem chart_image_overlap (a b : M) {K : Set M}
    (ha : K ⊆ (coordinates (n := n) a).source) (hb : K ⊆ (coordinates (n := n) b).source) :
    coordinates a '' K ⊆ overlapTarget (n := n) a b := by
  rintro z ⟨p, hp, rfl⟩
  exact ⟨(coordinates a).map_source (ha hp), by rw [(coordinates (n := n) a).left_inv (ha hp)]; exact hb hp⟩

private theorem chart_integrable_of_cutoff (a : M) {K : Set M}
    (hK : IsCompact K) (ha : K ⊆ (coordinates (n := n) a).source)
    {G : E n → ℝ} (hG : ContinuousOn G (coordinates a).target)
    (hzero : ∀ z ∈ (coordinates a).target \ (coordinates a '' K), G z = 0) :
    IntegrableOn G (coordinates a).target := by
  have hc := chart_image_compact a hK ha
  have hs := chart_image_subset a ha
  have h₁ := (hG.mono hs).integrableOn_compact (μ := volume) hc
  have h₂ : IntegrableOn G ((coordinates a).target \ (coordinates a '' K)) := by
    exact (integrableOn_zero (μ := volume)).congr_fun (fun z hz => (hzero z hz).symm)
      ((measurableSet_chartTarget a).diff hc.isClosed.measurableSet)
  rw [← union_sdiff_cancel hs]
  exact h₁.union h₂

private theorem chart_test_identity (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)))
    (a : M) (h : M → ℝ) (hh : ContMDiff (Q n) 𝓘(ℝ, ℝ) ∞ h) {K : Set M}
    (hK : IsCompact K) (hhs : tsupport h ⊆ K)
    (ha : K ⊆ (coordinates (n := n) a).source)
    (hi : ∀ p ∈ K, (Q n).IsInteriorPoint p) :
    (∫ z in coordinates a '' K,
      (directional h X ((coordinates a).symm z) +
        h ((coordinates a).symm z) * chartDiv g X a ((coordinates a).symm z)) *
          volumeDensity g a z) = 0 := by
  let c := coordinates (n := n) a
  let W := fun z => h (c.symm z) • weightedVector g X a z
  have hW : ContDiffOn ℝ ∞ W c.target :=
    (((hh.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (I := Q n) a)
      (fun _ _ => mem_univ _)).contDiffOn).smul (weightedVector_smooth g X hX a)
  have hsub := chart_image_subset a ha
  have hc := chart_image_compact a hK ha
  have hout (z : E n) (hz : z ∈ c.target \ (c '' K)) : c.symm z ∉ K := by
    intro hzK
    exact hz.2 ⟨_, hzK, c.right_inv hz.1⟩
  have hzero : ∀ z ∈ c.target \ (c '' K), W z = 0 := by
    intro z hz
    have h' : h (c.symm z) = 0 := Function.notMem_support.mp
      (fun hmem => hout z hz (hhs (subset_closure hmem)))
    simp [W, h']
  have hlocal := chart_quadrant_divergence a W hW (c '' K) hc hsub hzero
  change (∫ z in c.target, chartTrace (fderivWithin ℝ W c.target z)) = _ at hlocal
  have hface (i : Fin n) (u : EuclideanSpace ℝ (FaceIndices i))
      (hu : insertZero i u ∈ c.target) : W (insertZero i u) = 0 := by
    apply hzero
    refine ⟨hu, ?_⟩
    rintro ⟨p, hp, heq⟩
    have hpos := (chart_positive_iff a (ha hp)).mpr (hi p hp) i
    change 0 < c p i at hpos
    rw [heq, insertZero_apply_same] at hpos
    exact (lt_irrefl 0 hpos)
  have hfaces : (∑ i : Fin n, -(∫ u in {u ∈ openQuadrant (FaceIndices i) |
      insertZero i u ∈ c.target}, W (insertZero i u) i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [setIntegral_eq_zero_of_forall_eq_zero (fun u hu => by rw [hface i u hu.2]; rfl), neg_zero]
  rw [hfaces] at hlocal
  rw [← hlocal]
  have heq (z : E n) (hz : z ∈ c.target) :
      chartTrace (fderivWithin ℝ W c.target z) =
        (directional h X (c.symm z) + h (c.symm z) * chartDiv g X a (c.symm z)) *
          volumeDensity g a z := by
    change chartTrace (fderivWithin ℝ (fun y => h (c.symm y) • weightedVector g X a y) c.target z) = _
    rw [chartTrace_smul_weightedVector g X hX a h hh hz, add_mul, mul_assoc,
      chartDiv_mul_density g X a hz]
    exact congrArg (fun t : ℝ => t + h (c.symm z) *
      chartTrace (fderivWithin ℝ (weightedVector g X a) c.target z)) (mul_comm _ _)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_chartTarget a)
    hsub (f := fun z => chartTrace (fderivWithin ℝ W c.target z)) (fun z hz => ?_)]
  · exact setIntegral_congr_fun hc.isClosed.measurableSet (fun z hz => (heq z (hsub hz)).symm)
  · rw [heq z hz.1, directional_zero_of_outside h hh X (fun h' => hout z hz (hhs h'))]
    have h' : h (c.symm z) = 0 := Function.notMem_support.mp
      (fun hm => hout z hz (hhs (subset_closure hm)))
    simp [h']

end Weak

section Covariance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M]

private theorem chart_weighted_continuous (g : MetricField (n := n) (M := M)) (a : M)
    {F : M → ℝ} (hF : ContinuousOn F (coordinates (n := n) a).source) :
    ContinuousOn (fun z => F ((coordinates a).symm z) * volumeDensity g a z)
      (coordinates a).target :=
  (hF.comp (continuousOn_extChartAt_symm a) fun _ hz => (coordinates a).map_target hz).mul
    (volumeDensity_smooth g a).continuousOn

private theorem chart_interior_range (a : M) {p : M}
    (ha : p ∈ (coordinates (n := n) a).source) (hi : (Q n).IsInteriorPoint p) :
    coordinates a p ∈ interior (range (Q n)) := by
  rw [range_Q, show interior (quadrant (Fin n)) = openQuadrant (Fin n)
    from interior_euclideanQuadrant n 2 0]
  exact (chart_positive_iff a ha).mpr hi

private theorem chart_test_compare (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)))
    (a b : M) (h : M → ℝ) (hh : ContMDiff (Q n) 𝓘(ℝ, ℝ) ∞ h) {K : Set M}
    (hK : IsCompact K) (hs : tsupport h ⊆ K)
    (ha : K ⊆ (coordinates (n := n) a).source) (hb : K ⊆ (coordinates (n := n) b).source)
    (hi : ∀ p ∈ K, (Q n).IsInteriorPoint p) :
    (∫ z in coordinates a '' K, (h ((coordinates a).symm z) *
      (chartDiv g X b ((coordinates a).symm z) - chartDiv g X a ((coordinates a).symm z))) *
        volumeDensity g a z) = 0 := by
  let c := coordinates (n := n) a
  let d := coordinates (n := n) b
  let A := c '' K
  let B := d '' K
  have hAc := chart_image_compact a hK ha
  have hBc := chart_image_compact b hK hb
  have hAt := chart_image_subset a ha
  have hBt := chart_image_subset b hb
  have hAk : MapsTo c.symm A K := by
    rintro z ⟨p, hp, rfl⟩
    rwa [c.left_inv (ha hp)]
  have hBk : MapsTo d.symm B K := by
    rintro z ⟨p, hp, rfl⟩
    rwa [d.left_inv (hb hp)]
  let U (e : M) (z : E n) := directional h X ((coordinates e).symm z) * volumeDensity g e z
  let V (e l : M) (z : E n) :=
    (h ((coordinates e).symm z) * chartDiv g X l ((coordinates e).symm z)) * volumeDensity g e z
  have hU (e : M) : ContinuousOn (U e) (coordinates e).target :=
    (directional_continuousOn h hh X hX e).mul (volumeDensity_smooth g e).continuousOn
  have hV (e l : M) (S : Set (E n)) (hS : S ⊆ (coordinates (n := n) e).target)
      (hm : MapsTo (coordinates (n := n) e).symm S (coordinates (n := n) l).source) :
      ContinuousOn (V e l) S := by
    exact (((hh.continuous.continuousOn.mul (chartDiv_continuousOn g X hX l)).comp
        ((continuousOn_extChartAt_symm e).mono hS) hm).mul ((volumeDensity_smooth g e).continuousOn.mono hS))
  have hTestA := chart_test_identity g X hX a h hh hK hs ha hi
  have hTestB := chart_test_identity g X hX b h hh hK hs hb hi
  have hVA : IntegrableOn (V a a) A := (hV a a A hAt (fun _ hz => ha (hAk hz))).integrableOn_compact hAc
  have hVBA : IntegrableOn (V a b) A := (hV a b A hAt (fun _ hz => hb (hAk hz))).integrableOn_compact hAc
  have hVB : IntegrableOn (V b b) B := (hV b b B hBt (fun _ hz => hb (hBk hz))).integrableOn_compact hBc
  simp only [add_mul] at hTestA hTestB
  change (∫ z in A, U a z + V a a z) = 0 at hTestA
  change (∫ z in B, U b z + V b b z) = 0 at hTestB
  rw [integral_add ((hU a).mono hAt |>.integrableOn_compact hAc) hVA] at hTestA
  rw [integral_add ((hU b).mono hBt |>.integrableOn_compact hBc) hVB] at hTestB
  have hmove (F : M → ℝ) := overlap_transfer g a b hAc.isClosed.measurableSet
    (chart_image_overlap a b ha hb) F
  simp only [chart_change_image a b ha] at hmove
  have hmoveU : (∫ z in B, U b z) = ∫ z in A, U a z := hmove (directional h X)
  have hmoveV : (∫ z in B, V b b z) = ∫ z in A, V a b z := hmove (fun p => h p * chartDiv g X b p)
  rw [hmoveU, hmoveV] at hTestB
  change (∫ z in A, _) = 0
  simp only [mul_sub, sub_mul]
  change (∫ z in A, V a b z - V a a z) = 0
  rw [integral_sub hVBA hVA]
  linarith

private theorem chartDiv_not_lt (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)))
    (a b : M) {p : M} (ha : p ∈ (coordinates (n := n) a).source)
    (hb : p ∈ (coordinates (n := n) b).source) (hi : (Q n).IsInteriorPoint p) :
    ¬ chartDiv g X a p < chartDiv g X b p := by
  intro hlt
  have hoa := isOpen_extChartAt_source (I := Q n) a
  have hob := isOpen_extChartAt_source (I := Q n) b
  have hoi : IsOpen ((Q n).interior M) := (Q n).isOpen_interior (n := (∞ : ℕ∞ω)) (by simp)
  have hca := (chartDiv_continuousOn g X hX a p ha).continuousAt (hoa.mem_nhds ha)
  have hcb := (chartDiv_continuousOn g X hX b p hb).continuousAt (hob.mem_nhds hb)
  have he : ∀ᶠ q in 𝓝 p, q ∈ (coordinates (n := n) a).source ∧
      q ∈ (coordinates (n := n) b).source ∧ (Q n).IsInteriorPoint q ∧
      chartDiv g X a q < chartDiv g X b q := by
    filter_upwards [hoa.mem_nhds ha, hob.mem_nhds hb, hoi.mem_nhds hi,
      hca.eventually_lt hcb hlt] with q hqa hqb hqi hql
    exact ⟨hqa, hqb, hqi, hql⟩
  obtain ⟨V, ⟨hpV, hVo⟩, hVs⟩ := (hasBasis_opens_closure p).mem_iff.mp he
  obtain ⟨h, hsup, hh, hnn⟩ := hVo.exists_contMDiff_support_eq (Q n) (n := (⊤ : ℕ∞))
  let K := closure V
  have hK : IsCompact K := isClosed_closure.isCompact
  have hsub : tsupport h ⊆ K := by simp only [tsupport, hsup, K, subset_rfl]
  have hKa : K ⊆ (coordinates (n := n) a).source := fun _ hq => (hVs hq).1
  have hKb : K ⊆ (coordinates (n := n) b).source := fun _ hq => (hVs hq).2.1
  have hKi : ∀ q ∈ K, (Q n).IsInteriorPoint q := fun _ hq => (hVs hq).2.2.1
  have htest := chart_test_compare g X hX a b h hh hK hsub hKa hKb hKi
  let c := coordinates (n := n) a
  let A := c '' K
  let G : E n → ℝ := fun z =>
    (h (c.symm z) * (chartDiv g X b (c.symm z) - chartDiv g X a (c.symm z))) *
      volumeDensity g a z
  have hA := chart_image_compact a hK hKa
  have hAt := chart_image_subset a hKa
  have hAk : MapsTo c.symm A K := by
    rintro z ⟨q, hq, rfl⟩
    rwa [c.left_inv (hKa hq)]
  have hc : ContinuousOn c.symm A := (continuousOn_extChartAt_symm a).mono hAt
  have hG : ContinuousOn G A :=
    ((hh.continuous.continuousOn.comp hc (fun _ _ => mem_univ _)).mul
      (((chartDiv_continuousOn g X hX b).comp hc (fun _ hz => hKb (hAk hz))).sub
        ((chartDiv_continuousOn g X hX a).comp hc (fun _ hz => hKa (hAk hz))))).mul
        ((volumeDensity_smooth g a).continuousOn.mono hAt)
  have hnonneg : 0 ≤ᵐ[volume.restrict A] G := by
    filter_upwards [ae_restrict_mem hA.isClosed.measurableSet] with z hz
    exact mul_nonneg (mul_nonneg (hnn _) (sub_nonneg.mpr (hVs (hAk hz)).2.2.2.le))
      (volumeDensity_pos g a (hAt hz)).le
  have hpos : 0 < ∫ z in A, G z := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hG.integrableOn_compact hA)).2
    have hN : c '' V ∈ 𝓝 (c p) :=
      extChartAt_image_nhds_mem_nhds_of_mem_interior_range ha (chart_interior_range a ha hi)
        (hVo.mem_nhds hpV)
    refine (Measure.measure_pos_of_mem_nhds volume hN).trans_le (measure_mono ?_)
    rintro z ⟨q, hq, rfl⟩
    have hqK : q ∈ K := subset_closure hq
    refine ⟨?_, mem_image_of_mem c hqK⟩
    have hhq : h q ≠ 0 := Function.mem_support.mp (hsup.symm ▸ hq)
    apply Function.mem_support.mpr
    change (h (c.symm (c q)) * _) * _ ≠ 0
    simp only [c.left_inv (hKa hqK)]
    exact (mul_pos (mul_pos (lt_of_le_of_ne (hnn q) hhq.symm)
      (sub_pos.mpr (hVs hqK).2.2.2)) (volumeDensity_pos g a (c.map_source (hKa hqK)))).ne'
  exact hpos.ne' htest

private theorem chartDiv_covariant_interior (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)))
    (a b : M) {p : M} (ha : p ∈ (coordinates (n := n) a).source)
    (hb : p ∈ (coordinates (n := n) b).source) (hi : (Q n).IsInteriorPoint p) :
    chartDiv g X a p = chartDiv g X b p :=
  le_antisymm (le_of_not_gt (chartDiv_not_lt g X hX b a hb ha hi))
    (le_of_not_gt (chartDiv_not_lt g X hX a b ha hb hi))

end Covariance

section CovarianceExtension

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M]

private theorem manifold_interior_dense : Dense ((Q n).interior M) := by
  intro p
  apply mem_closure_iff_nhds.mpr
  intro V hV
  let c := coordinates (n := n) p
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hW : V ∩ c.source ∈ 𝓝 p :=
    Filter.inter_mem hV ((isOpen_extChartAt_source p).mem_nhds hp)
  have hZ : c '' (V ∩ c.source) ∈ 𝓝[range (Q n)] (c p) := by
    rw [← map_extChartAt_nhds (I := Q n) p]
    change c ⁻¹' (c '' (V ∩ c.source)) ∈ 𝓝 p
    exact Filter.mem_of_superset hW (subset_preimage_image c _)
  obtain ⟨U, hU, hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hZ
  have hcl := extChartAt_target_subset_closure_interior (I := Q n) (c.map_source hp)
  obtain ⟨z, hzU, hzT⟩ := mem_closure_iff_nhds.mp hcl U hU
  obtain ⟨q, hq, hqz⟩ := hSub ⟨hzU, extChartAt_target_subset_range p (interior_subset hzT)⟩
  refine ⟨q, hq.1, ?_⟩
  have h := (Q n).isInteriorPoint_iff_of_mem_atlas (n := (∞ : ℕ∞ω)) (by simp)
    (chart_mem_atlas (EuclideanQuadrant n) p)
    (show q ∈ (chartAt (EuclideanQuadrant n) p).source by
      simpa only [← extChartAt_source (Q n)] using hq.2)
  exact h.mpr (hqz.symm ▸ hzT)

private theorem chartDiv_covariant (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)))
    (a b : M) {p : M} (ha : p ∈ (coordinates (n := n) a).source)
    (hb : p ∈ (coordinates (n := n) b).source) :
    chartDiv g X a p = chartDiv g X b p := by
  have hoa := isOpen_extChartAt_source (I := Q n) a
  have hob := isOpen_extChartAt_source (I := Q n) b
  have hca := (chartDiv_continuousOn g X hX a p ha).continuousAt (hoa.mem_nhds ha)
  have hcb := (chartDiv_continuousOn g X hX b p hb).continuousAt (hob.mem_nhds hb)
  by_contra hn
  have he : ∀ᶠ q in 𝓝 p, q ∈ (coordinates (n := n) a).source ∧
      q ∈ (coordinates (n := n) b).source ∧ chartDiv g X a q ≠ chartDiv g X b q := by
    filter_upwards [hoa.mem_nhds ha, hob.mem_nhds hb, (hca.prodMk hcb).preimage_mem_nhds
      ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds (by exact hn))] with q hqa hqb hqn
    exact ⟨hqa, hqb, hqn⟩
  obtain ⟨q, hq, hqi⟩ := mem_closure_iff_nhds.mp (manifold_interior_dense (n := n) p) _ he
  exact hq.2.2 (chartDiv_covariant_interior g X hX a b hq.1 hq.2.1 hqi)

private theorem divergence_eq_chartDiv (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M)))
    (a : M) {p : M} (ha : p ∈ (coordinates (n := n) a).source) :
    divergence g X p = chartDiv g X a p :=
  chartDiv_covariant g X hX p a (mem_extChartAt_source p) ha

private theorem divergence_continuous (g : MetricField (n := n) (M := M))
    (X : VectorField (n := n) (M := M))
    (hX : ContMDiff (Q n) ((Q n).prod 𝓘(ℝ, E n)) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q n) M))) : Continuous (divergence g X) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp := mem_extChartAt_source (I := Q n) p
  have hN := (isOpen_extChartAt_source (I := Q n) p).mem_nhds hp
  apply ((chartDiv_continuousOn g X hX p p hp).continuousAt hN).congr
  filter_upwards [hN] with q hq
  exact (divergence_eq_chartDiv g X hX p hq).symm

end CovarianceExtension

section FaceChange

private noncomputable def faceReindex {n : ℕ} (i : Fin (n + 1)) :
    E n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (FaceIndices i) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (faceEquiv i)

private theorem faceReindex_symm_apply {n : ℕ} (i : Fin (n + 1))
    (u : EuclideanSpace ℝ (FaceIndices i)) (k : Fin n) :
    (faceReindex i).symm u k = u (faceEquiv i k) := by
  rw [faceReindex, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  simp [Equiv.piCongrLeft']

private theorem faceReindex_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (u : E n) (k : Fin n) :
    faceReindex i u ⟨i.succAbove k, Fin.succAbove_ne _ _⟩ = u k := by
  have h := congrArg (fun e : E n => e k) ((faceReindex i).symm_apply_apply u)
  rw [faceReindex_symm_apply] at h
  exact h

private theorem faceReindex_volume {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (faceReindex i) volume volume := by
  let P := (MeasurableEquiv.piCongrLeft (fun _ : FaceIndices i => ℝ) (faceEquiv i)).symm
  have h : ⇑(faceReindex i).symm =
      (WithLp.toLp 2 : (Fin n → ℝ) → E n) ∘ P ∘ WithLp.ofLp := by
    funext u
    ext k
    rw [faceReindex_symm_apply]
    rfl
  have h' : MeasurePreserving (faceReindex i).symm volume volume := by
    rw [h]
    exact (PiLp.volume_preserving_toLp _).comp
      ((MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft _ (faceEquiv i))).comp
        (PiLp.volume_preserving_ofLp _))
  exact h'.symm (faceReindex i).symm.toHomeomorph.toMeasurableEquiv

private noncomputable def faceInsert {n : ℕ} (i : Fin (n + 1)) : E n →L[ℝ] E (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => insertZero i (faceReindex i u)
      map_add' := fun u v => by
        ext k
        by_cases hk : k = i
        · subst k
          simp only [insertZero_apply_same, WithLp.ofLp_add, Pi.add_apply, add_zero]
        · simp only [insertZero_apply_ne _ _ _ hk, map_add, WithLp.ofLp_add, Pi.add_apply]
      map_smul' := fun r u => by
        ext k
        by_cases hk : k = i
        · subst k
          simp only [insertZero_apply_same, WithLp.ofLp_smul, Pi.smul_apply, smul_zero]
        · simp only [insertZero_apply_ne _ _ _ hk, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
            RingHom.id_apply] }

private noncomputable def faceProject {n : ℕ} (i : Fin (n + 1)) : E (n + 1) →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun k => z (i.succAbove k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem faceProject_insert {n : ℕ} (i : Fin (n + 1)) (u : E n) :
    faceProject i (faceInsert i u) = u := by
  ext k
  change insertZero i (faceReindex i u) (i.succAbove k) = u k
  rw [insertZero_apply_ne i _ _ (Fin.succAbove_ne _ _)]
  exact faceReindex_apply_succAbove i u k

private theorem faceInsert_project {n : ℕ} (i : Fin (n + 1)) {z : E (n + 1)} (hz : z i = 0) :
    faceInsert i (faceProject i z) = z := by
  ext k
  change insertZero i (faceReindex i (faceProject i z)) k = z k
  by_cases hk : k = i
  · subst k
    rw [insertZero_apply_same, hz]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [insertZero_apply_ne i _ _ hk]
    exact faceReindex_apply_succAbove i (faceProject i z) l

private theorem faceInsert_basis {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    faceInsert i (coordinateBasis k) = coordinateBasis (i.succAbove k) := by
  ext j
  change insertZero i (faceReindex i (coordinateBasis k)) j = _
  by_cases hj : j = i
  · subst j
    rw [insertZero_apply_same, basis_coord, if_neg (Fin.succAbove_ne _ _).symm]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [insertZero_apply_ne i _ _ hj]
    rw [faceReindex_apply_succAbove, basis_coord, basis_coord]
    by_cases hkl : l = k
    · simp [hkl]
    · have hin : i.succAbove l ≠ i.succAbove k :=
        fun eq => hkl (Fin.succAbove_right_injective eq)
      simp [hkl, hin]

private theorem det_faceProject_comp {n : ℕ} (A : E (n + 1) →L[ℝ] E (n + 1))
    (i j : Fin (n + 1)) (hzero : ∀ k ≠ i, A (coordinateBasis k) j = 0)
    (hpos : 0 ≤ A (coordinateBasis i) j) :
    |A.det| = A (coordinateBasis i) j * |((faceProject j).comp (A.comp (faceInsert i))).det| := by
  let e (m : ℕ) := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let B := LinearMap.toMatrix (e (n + 1)) (e (n + 1)) A.toLinearMap
  have hB (k l : Fin (n + 1)) : B k l = A (coordinateBasis l) k := by
    simp [B, e, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr, coordinateBasis]
  let D := (faceProject j).comp (A.comp (faceInsert i))
  have hD : LinearMap.toMatrix (e n) (e n) D.toLinearMap =
      B.submatrix j.succAbove i.succAbove := by
    ext k l
    rw [Matrix.submatrix_apply, hB, LinearMap.toMatrix_apply]
    change (e n).repr (faceProject j (A (faceInsert i (coordinateBasis l)))) k = _
    rw [faceInsert_basis]
    rfl
  have ht := abs_det_face_minor B i j (fun k hk => by rw [hB, hzero k hk])
    (by rw [hB]; exact hpos)
  rw [hB, ← hD, LinearMap.det_toMatrix] at ht
  simpa only [B, LinearMap.det_toMatrix] using ht

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant (n + 1)) M]
  [IsManifold (Q (n + 1)) ∞ M]

private noncomputable def faceChange (a b : M) (i j : Fin (n + 1)) (u : E n) : E n :=
  faceProject j (coordinates b ((coordinates a).symm (faceInsert i u)))

private def faceDomain (a : M) (i : Fin (n + 1)) (S : Set M) : Set (E n) :=
  {u | faceInsert i u ∈ (coordinates (n := n + 1) a).target ∧
    (coordinates (n := n + 1) a).symm (faceInsert i u) ∈ S ∧
    ∀ k : Fin n, 0 < u k}

private theorem faceDomain_measurable [MeasurableSpace M] [BorelSpace M]
    (a : M) (i : Fin (n + 1)) {S : Set M} (hS : MeasurableSet S) :
    MeasurableSet (faceDomain a i S) := by
  have hT := measurableSet_chartTarget (n := n + 1) a
  have hFK : MeasurableSet ((coordinates (n := n + 1) a).target ∩
      (coordinates (n := n + 1) a).symm ⁻¹' S) := by
    exact measurableSet_inter_preimage_continuousOn (continuousOn_extChartAt_symm a) hT hS
  have hO : IsOpen (openQuadrant (Fin n)) := by
    rw [← show interior (quadrant (Fin n)) = openQuadrant (Fin n) from interior_euclideanQuadrant n 2 0]
    exact isOpen_interior
  convert (hFK.preimage (faceInsert i).continuous.measurable).inter hO.measurableSet using 1
  ext u
  simp only [faceDomain, mem_setOf_eq, mem_inter_iff, mem_preimage, openQuadrant, and_assoc]

private theorem faceAt_of_mem_domain (a : M) (i : Fin (n + 1)) {S : Set M}
    {u : E n} (hu : u ∈ faceDomain a i S) :
    let p := (coordinates (n := n + 1) a).symm (faceInsert i u)
    p ∈ (coordinates (n := n + 1) a).source ∧ p ∈ S ∧ coordinates a p i = 0 ∧
      ∀ k ≠ i, 0 < coordinates a p k := by
  dsimp only
  have hz := (coordinates (n := n + 1) a).right_inv hu.1
  refine ⟨(coordinates (n := n + 1) a).map_target hu.1, hu.2.1, ?_, ?_⟩
  · rw [hz]
    exact insertZero_apply_same _ _
  · intro k hk
    rw [hz]
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    change 0 < insertZero i (faceReindex i u) (i.succAbove l)
    rw [insertZero_apply_ne i _ _ hk]
    rw [faceReindex_apply_succAbove]
    exact hu.2.2 l

private theorem faceDomain_of_faceAt (a : M) (i : Fin (n + 1)) {S : Set M} {p : M}
    (ha : p ∈ (coordinates (n := n + 1) a).source) (hp : p ∈ S)
    (h0 : coordinates a p i = 0) (hpos : ∀ k ≠ i, 0 < coordinates a p k) :
    faceProject i (coordinates a p) ∈ faceDomain a i S := by
  change faceInsert i (faceProject i (coordinates a p)) ∈ _ ∧ _ ∧ _
  rw [faceInsert_project i h0]
  exact ⟨(coordinates (n := n + 1) a).map_source ha,
    by rwa [(coordinates (n := n + 1) a).left_inv ha],
    fun k => hpos _ (Fin.succAbove_ne _ _)⟩

end FaceChange

section FaceTransfer

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant (n + 1)) M]
  [IsManifold (Q (n + 1)) ∞ M]

private def faceSide (a : M) (i : Fin (n + 1)) : Set M :=
  {p ∈ (coordinates (n := n + 1) a).source |
    coordinates a p i = 0 ∧ ∀ k ≠ i, 0 < coordinates a p k}

private theorem faceSide_measurable [MeasurableSpace M] [BorelSpace M] (a : M) (i : Fin (n + 1)) :
    MeasurableSet (faceSide a i) := by
  let C : Set (E (n + 1)) := {z | z i = 0 ∧ ∀ k ≠ i, 0 < z k}
  have hC : MeasurableSet C := by
    have ho : IsOpen {z : E (n + 1) | ∀ k ≠ i, 0 < z k} := by
      rw [show {z : E (n + 1) | ∀ k ≠ i, 0 < z k} =
        ⋂ k : FaceIndices i, {z | 0 < z k.val} by ext z; simp]
      exact isOpen_iInter_of_finite (fun k => isOpen_lt continuous_const
        (PiLp.continuous_apply 2 _ k.val))
    exact (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const).measurableSet.inter
      ho.measurableSet
  exact measurableSet_inter_preimage_continuousOn (continuousOn_extChartAt (I := Q (n + 1)) a)
    (isOpen_extChartAt_source a).measurableSet hC

private theorem faceDomain_image (a b : M) (i j : Fin (n + 1)) {S : Set M}
    (ha : S ⊆ faceSide a i) (hb : S ⊆ faceSide b j) :
    faceChange a b i j '' faceDomain a i S = faceDomain b j S := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h := faceAt_of_mem_domain a i hu
    exact faceDomain_of_faceAt b j (hb h.2.1).1 h.2.1 (hb h.2.1).2.1 (hb h.2.1).2.2
  · intro hv
    let p := (coordinates (n := n + 1) b).symm (faceInsert j v)
    have h := faceAt_of_mem_domain b j hv
    have hs : p ∈ S := h.2.1
    have hpa := ha hs
    refine ⟨faceProject i (coordinates a p),
      faceDomain_of_faceAt a i hpa.1 hs hpa.2.1 hpa.2.2, ?_⟩
    unfold faceChange
    rw [faceInsert_project i hpa.2.1, (coordinates (n := n + 1) a).left_inv hpa.1,
      (coordinates (n := n + 1) b).right_inv hv.1, faceProject_insert]

private theorem faceChange_inj (a b : M) (i j : Fin (n + 1)) {S : Set M}
    (hb : S ⊆ faceSide b j) : InjOn (faceChange a b i j) (faceDomain a i S) := by
  intro u hu v hv h
  let p := (coordinates (n := n + 1) a).symm (faceInsert i u)
  let q := (coordinates (n := n + 1) a).symm (faceInsert i v)
  have hpb := hb hu.2.1
  have hqb := hb hv.2.1
  have heq : coordinates (n := n + 1) b p = coordinates (n := n + 1) b q := by
    simpa only [faceChange, p, q, faceInsert_project j hpb.2.1, faceInsert_project j hqb.2.1]
      using congrArg (faceInsert j) h
  have hpq := (coordinates (n := n + 1) b).injOn hpb.1 hqb.1 heq
  have h' := congrArg (fun r => faceProject i (coordinates (n := n + 1) a r)) hpq
  simpa only [p, q, (coordinates (n := n + 1) a).right_inv hu.1,
    (coordinates (n := n + 1) a).right_inv hv.1, faceProject_insert] using h'

private theorem faceChange_hasDeriv (a b : M) (i j : Fin (n + 1)) {S : Set M}
    (hb : S ⊆ (coordinates (n := n + 1) b).source) (u : E n) (hu : u ∈ faceDomain a i S) :
    HasFDerivWithinAt (faceChange a b i j)
      ((faceProject j).comp ((transitionDeriv a b ((coordinates a).symm (faceInsert i u))).comp
        (faceInsert i))) (faceDomain a i S) u := by
  let p := (coordinates (n := n + 1) a).symm (faceInsert i u)
  have h := transition_hasFDerivWithinAt a b ((coordinates (n := n + 1) a).map_target hu.1) (hb hu.2.1)
  rw [(coordinates (n := n + 1) a).right_inv hu.1] at h
  have hm : MapsTo (faceInsert i) (faceDomain a i S) (range (Q (n + 1))) :=
    fun _ hv => extChartAt_target_subset_range (I := Q (n + 1)) a hv.1
  have h' := h.comp u (faceInsert i).hasFDerivAt.hasFDerivWithinAt hm
  exact (faceProject j).hasFDerivAt.comp_hasFDerivWithinAt u h'

private noncomputable def faceFluxCoord (g : MetricField (n := n + 1) (M := M))
    (F : M → ℝ) (X : VectorField (n := n + 1) (M := M))
    (a : M) (i : Fin (n + 1)) (u : E n) : ℝ :=
  -(F ((coordinates a).symm (faceInsert i u)) * weightedVector g X a (faceInsert i u) i)

private theorem faceChange_flux (g : MetricField (n := n + 1) (M := M))
    (F : M → ℝ) (X : VectorField (n := n + 1) (M := M))
    (a b : M) (i j : Fin (n + 1)) {u : E n}
    (hu : faceInsert i u ∈ (coordinates (n := n + 1) a).target)
    (hb : (coordinates (n := n + 1) a).symm (faceInsert i u) ∈ faceSide b j)
    (hp : ∀ k : Fin n, 0 < u k) :
    let D := (faceProject j).comp ((transitionDeriv a b ((coordinates a).symm (faceInsert i u))).comp
      (faceInsert i))
    |D.det| * faceFluxCoord g F X b j (faceChange a b i j u) = faceFluxCoord g F X a i u := by
  dsimp only
  let p := (coordinates (n := n + 1) a).symm (faceInsert i u)
  let A := transitionDeriv (n := n + 1) a b p
  let D := (faceProject j).comp (A.comp (faceInsert i))
  have ha : p ∈ (coordinates (n := n + 1) a).source := (coordinates a).map_target hu
  have hza : coordinates (n := n + 1) a p = faceInsert i u := (coordinates a).right_inv hu
  have ht : u ∈ faceDomain a i (univ : Set M) := ⟨hu, mem_univ _, hp⟩
  have hrow := transition_face_row a b ha hb.1 i j (faceAt_of_mem_domain a i ht).2.2.2 hb.2.1
  have hdet := det_faceProject_comp A i j hrow.1 hrow.2
  have hv := congrArg (fun z : E (n + 1) => z j) (transition_vector X a b ha hb.1)
  rw [face_row_eval i j hrow.1] at hv
  change |D.det| * faceFluxCoord g F X b j (faceChange a b i j u) =
    faceFluxCoord g F X a i u
  unfold faceFluxCoord faceChange
  change |D.det| * -(F ((coordinates b).symm (faceInsert j (faceProject j (coordinates b p)))) *
      weightedVector g X b (faceInsert j (faceProject j (coordinates b p))) j) =
    -(F p * weightedVector g X a (faceInsert i u) i)
  rw [faceInsert_project j hb.2.1, (coordinates (n := n + 1) b).left_inv hb.1, ← hza, (coordinates (n := n + 1) a).left_inv ha]
  simp only [weightedVector, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [transition_volumeDensity g a b ha hb.1, ← hv, hdet]
  ring

private theorem face_overlap_transfer [MeasurableSpace M] [BorelSpace M]
    (g : MetricField (n := n + 1) (M := M)) (F : M → ℝ)
    (X : VectorField (n := n + 1) (M := M)) (a b : M) (i j : Fin (n + 1))
    {S : Set M} (hS : MeasurableSet S) (ha : S ⊆ faceSide a i) (hb : S ⊆ faceSide b j) :
    (∫ v in faceDomain b j S, faceFluxCoord g F X b j v) =
      ∫ u in faceDomain a i S, faceFluxCoord g F X a i u := by
  have hm := faceDomain_measurable a i hS
  rw [← faceDomain_image a b i j ha hb, integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (faceChange_hasDeriv a b i j (fun _ hp => (hb hp).1)) (faceChange_inj a b i j hb)]
  exact setIntegral_congr_fun hm (fun u hu => faceChange_flux g F X a b i j hu.1 (hb hu.2.1) hu.2.2)

private theorem face_overlap_integrable [MeasurableSpace M] [BorelSpace M]
    (g : MetricField (n := n + 1) (M := M)) (F : M → ℝ)
    (X : VectorField (n := n + 1) (M := M)) (a b : M) (i j : Fin (n + 1))
    {S : Set M} (hS : MeasurableSet S) (ha : S ⊆ faceSide a i) (hb : S ⊆ faceSide b j) :
    IntegrableOn (faceFluxCoord g F X b j) (faceDomain b j S) ↔
      IntegrableOn (faceFluxCoord g F X a i) (faceDomain a i S) := by
  have hm := faceDomain_measurable a i hS
  rw [← faceDomain_image a b i j ha hb,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
      (faceChange_hasDeriv a b i j (fun _ hp => (hb hp).1)) (faceChange_inj a b i j hb)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hm] with u hu
  exact faceChange_flux g F X a b i j hu.1 (hb hu.2.1) hu.2.2

end FaceTransfer

section Assembly

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanQuadrant n) M] [IsManifold (Q n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private noncomputable abbrev chartList (n : ℕ) (M : Type*) [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (EuclideanQuadrant n) M] :=
  (finiteChartCover (n := n) (M := M)).val.toList

private def assignedSource (cs : List M) (k : Fin cs.length) : Set M :=
  {p ∈ (coordinates (n := n) (cs.get k)).source |
    ∀ l : Fin cs.length, l < k → p ∉ (coordinates (n := n) (cs.get l)).source}

private theorem assignedSource_subset (cs : List M) (k : Fin cs.length) :
    assignedSource (n := n) cs k ⊆ (coordinates (n := n) (cs.get k)).source :=
  fun _ hp => hp.1

private theorem assignedSource_measurable (cs : List M) (k : Fin cs.length) :
    MeasurableSet (assignedSource (n := n) cs k) := by
  classical
  rw [show assignedSource (n := n) cs k = (coordinates (n := n) (cs.get k)).source ∩
    ⋂ l : Fin cs.length, ⋂ (_ : l < k), (coordinates (n := n) (cs.get l)).sourceᶜ by
      ext p
      simp [assignedSource]]
  exact (isOpen_extChartAt_source _).measurableSet.inter <|
    MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      (isOpen_extChartAt_source _).measurableSet.compl

private theorem assignedSource_disjoint (cs : List M) :
    Pairwise (fun i j => Disjoint (assignedSource (n := n) cs i) (assignedSource (n := n) cs j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun p hi hj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

private theorem assignedSource_cover (p : M) :
    ∃ k : Fin (chartList n M).length, p ∈ assignedSource (n := n) (chartList n M) k := by
  classical
  let cs := chartList n M
  have hp := (finiteChartCover (n := n) (M := M)).property (Set.mem_univ p)
  obtain ⟨a, ha, hpa⟩ := Set.mem_iUnion₂.mp hp
  have hal : a ∈ cs := Finset.mem_toList.mpr ha
  obtain ⟨k, hk⟩ := List.get_of_mem hal
  let s : Finset (Fin cs.length) :=
    Finset.univ.filter fun l => p ∈ (coordinates (n := n) (cs.get l)).source
  have hs : s.Nonempty := ⟨k, by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hk.symm ▸ hpa⟩⟩
  have hmin := Finset.min'_mem s hs
  refine ⟨s.min' hs, (Finset.mem_filter.mp hmin).2, ?_⟩
  intro l hl hpl
  exact (not_le_of_gt hl) (s.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpl⟩))

private theorem chart_image_eq (a : M) {S : Set M}
    (hS : S ⊆ (coordinates (n := n) a).source) :
    coordinates (n := n) a '' S = (coordinates (n := n) a).target ∩
      (coordinates (n := n) a).symm ⁻¹' S := by
  let c := coordinates (n := n) a
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨c.map_source (hS hp), by
      change c.symm (c p) ∈ S
      rwa [c.left_inv (hS hp)]⟩
  · rintro ⟨hz, hp⟩
    exact ⟨c.symm z, hp, c.right_inv hz⟩

private theorem chart_image_measurable (a : M) {S : Set M} (hm : MeasurableSet S)
    (hS : S ⊆ (coordinates (n := n) a).source) :
    MeasurableSet (coordinates (n := n) a '' S) := by
  rw [chart_image_eq a hS]
  exact measurableSet_inter_preimage_continuousOn (continuousOn_extChartAt_symm a)
    (measurableSet_chartTarget a) hm

private theorem assignedTarget_eq (cs : List M) (k : Fin cs.length) :
    assignedTarget (n := n) cs k =
      coordinates (n := n) (cs.get k) '' (assignedSource (n := n) cs k) := by
  rw [chart_image_eq _ (assignedSource_subset cs k)]
  ext z
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, (coordinates (n := n) (cs.get k)).map_target hz, h⟩
  · rintro ⟨hz, _, h⟩
    exact ⟨hz, h⟩

private theorem integrableOn_extend_zero {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} {s t : Set A} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (hi : IntegrableOn f s μ) (hz : ∀ x ∈ t \ s, f x = 0) :
    IntegrableOn f t μ := by
  rw [← union_sdiff_cancel hst]
  exact hi.union ((integrableOn_zero (μ := μ)).congr_fun (fun x hx => (hz x hx).symm) (ht.diff hs))

private theorem volume_local (g : MetricField (n := n) (M := M)) (a : M)
    {K : Set M} {F : M → ℝ} (hc : IsCompact K)
    (ha : K ⊆ (coordinates (n := n) a).source)
    (hF : ContinuousOn F (coordinates (n := n) a).source)
    (hz : ∀ p ∉ K, F p = 0) :
    (volumeIntegral g F = ∫ z in (coordinates (n := n) a).target,
      F ((coordinates (n := n) a).symm z) * volumeDensity g a z) ∧
    (∀ k : Fin (chartList n M).length, IntegrableOn
      (fun z => F ((coordinates (n := n) ((chartList n M).get k)).symm z) *
        volumeDensity g ((chartList n M).get k) z) (assignedTarget (chartList n M) k)) := by
  classical
  let cs := chartList n M
  let S : Fin cs.length → Set M := fun k => assignedSource (n := n) cs k ∩ K
  let G := fun b : M => fun z : E n => F ((coordinates (n := n) b).symm z) * volumeDensity g b z
  have hS : ∀ k, MeasurableSet (S k) := fun k =>
    (assignedSource_measurable cs k).inter hc.isClosed.measurableSet
  have hSa : ∀ k, S k ⊆ (coordinates (n := n) a).source := fun k _ hp => ha hp.2
  have hSb : ∀ k, S k ⊆ (coordinates (n := n) (cs.get k)).source := fun k _ hp => hp.1.1
  have hA : ∀ k, MeasurableSet (coordinates (n := n) a '' S k) :=
    fun k => chart_image_measurable a (hS k) (hSa k)
  have hi : IntegrableOn (G a) (coordinates (n := n) a '' K) :=
    ((chart_weighted_continuous g a hF).mono (chart_image_subset a ha)).integrableOn_compact
      (chart_image_compact a hc ha)
  have hik : ∀ k, IntegrableOn (G a) (coordinates (n := n) a '' S k) :=
    fun k => hi.mono_set (Set.image_mono inter_subset_right)
  have hcut : ∀ k, coordinates (n := n) (cs.get k) '' S k ⊆ assignedTarget (n := n) cs k := by
    intro k
    rw [assignedTarget_eq]
    exact Set.image_mono inter_subset_left
  have hzero : ∀ k z, z ∈ assignedTarget (n := n) cs k \
      (coordinates (n := n) (cs.get k) '' S k) → G (cs.get k) z = 0 := by
    intro k z h
    have hp : (coordinates (n := n) (cs.get k)).symm z ∉ K := fun hk =>
      h.2 ⟨(coordinates (n := n) (cs.get k)).symm z,
        ⟨⟨(coordinates (n := n) (cs.get k)).map_target h.1.1, h.1.2⟩, hk⟩,
        (coordinates (n := n) (cs.get k)).right_inv h.1.1⟩
    simp only [G, hz _ hp, zero_mul]
  have hB : ∀ k, MeasurableSet (assignedTarget (n := n) cs k) := by
    intro k
    rw [assignedTarget_eq]
    exact chart_image_measurable _ (assignedSource_measurable cs k) (assignedSource_subset cs k)
  have hchange : ∀ k, ((coordinates (n := n) (cs.get k)) ∘ (coordinates (n := n) a).symm) ''
      (coordinates (n := n) a '' S k) = coordinates (n := n) (cs.get k) '' S k :=
    fun k => chart_change_image a (cs.get k) (hSa k)
  have hov : ∀ k, coordinates (n := n) a '' S k ⊆ overlapTarget a (cs.get k) :=
    fun k => chart_image_overlap a (cs.get k) (hSa k) (hSb k)
  refine ⟨?_, fun k => integrableOn_extend_zero (chart_image_measurable _ (hS k) (hSb k))
    (hB k) (hcut k) ((hchange k ▸ overlap_transfer_integrable g a (cs.get k) (hA k)
      (hov k) F).mpr (hik k)) (fun z hz => hzero k z hz)⟩
  change (∑ k : Fin cs.length, ∫ z in assignedTarget (n := n) cs k, G (cs.get k) z) = _
  calc
    _ = ∑ k : Fin cs.length, ∫ z in coordinates (n := n) a '' S k, G a z := by
      apply Finset.sum_congr rfl
      intro k _
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hB k) (hcut k) (fun z hz => hzero k z hz),
        ← hchange k]
      exact overlap_transfer g a (cs.get k) (hA k) (hov k) F
    _ = ∫ z in coordinates (n := n) a '' K, G a z := by
      rw [← integral_iUnion_fintype hA ?_ hik]
      · suffices (⋃ k : Fin cs.length, coordinates (n := n) a '' S k) =
            coordinates (n := n) a '' K by rw [this]
        ext z
        constructor
        · intro h
          obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.mp h
          exact ⟨p, hp.2, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨k, hk⟩ := assignedSource_cover (n := n) p
          exact mem_iUnion.mpr ⟨k, p, ⟨hk, hp⟩, rfl⟩
      · intro k l hkl
        refine Set.disjoint_left.mpr ?_
        rintro z ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
        have he := (coordinates (n := n) a).injOn (hSa l hq) (hSa k hp) hqp
        exact Set.disjoint_left.mp (assignedSource_disjoint (n := n) cs hkl) hp.1 (he ▸ hq.1)
    _ = ∫ z in (coordinates (n := n) a).target, G a z := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_chartTarget a)
        (chart_image_subset a ha)
      intro z ⟨hzt, hzk⟩
      have hp : (coordinates (n := n) a).symm z ∉ K := fun hk =>
        hzk ⟨_, hk, (coordinates (n := n) a).right_inv hzt⟩
      simp only [G, hz _ hp, zero_mul]

end Assembly

section Boundary

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanQuadrant (n + 1)) M] [IsManifold (Q (n + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private theorem faceSide_disjoint (a : M) :
    Pairwise (fun i j => Disjoint (faceSide (n := n) a i) (faceSide a j)) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun p hi hj => (ne_of_gt (hi.2.2 j hij.symm)) hj.2.1

private theorem faceDomain_mono (a : M) (i : Fin (n + 1)) {S T : Set M} (h : S ⊆ T) :
    faceDomain a i S ⊆ faceDomain a i T :=
  fun _ hu => ⟨hu.1, h hu.2.1, hu.2.2⟩

private theorem faceDomain_partition {ι : Type*} (a : M) (i : Fin (n + 1))
    {S : Set M} {T : ι → Set M}
    (hsub : ∀ j, T j ⊆ S) (hdis : Pairwise (fun j k => Disjoint (T j) (T k)))
    (hcover : ∀ p ∈ S, p ∈ faceSide a i → ∃ j, p ∈ T j) :
    (⋃ j, faceDomain a i (T j)) = faceDomain a i S ∧
      Pairwise (fun j k => Disjoint (faceDomain a i (T j)) (faceDomain a i (T k))) := by
  refine ⟨?_, fun j k hjk => Set.disjoint_left.mpr fun u hu hv => ?_⟩
  · ext u
    constructor
    · intro hu
      obtain ⟨j, hj⟩ := mem_iUnion.mp hu
      exact faceDomain_mono a i (hsub j) hj
    · intro hu
      have h := faceAt_of_mem_domain a i hu
      obtain ⟨j, hj⟩ := hcover _ h.2.1 ⟨h.1, h.2.2⟩
      exact mem_iUnion.mpr ⟨j, hu.1, hj, hu.2.2⟩
  · exact Set.disjoint_left.mp (hdis hjk) hu.2.1 hv.2.1

private theorem faceDomain_integrable_compact (g : MetricField (n := n + 1) (M := M)) (a : M)
    {K : Set M} {F : M → ℝ} (hK : IsCompact K)
    (ha : K ⊆ (coordinates (n := n + 1) a).source)
    (hF : ContinuousOn F (coordinates (n := n + 1) a).source)
    (X : VectorField (n := n + 1) (M := M))
    (hX : ContMDiff (Q (n + 1)) ((Q (n + 1)).prod 𝓘(ℝ, E (n + 1))) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q (n + 1)) M))) (i : Fin (n + 1)) :
    IntegrableOn (faceFluxCoord g F X a i) (faceDomain a i K) := by
  let C := faceProject i '' ((coordinates (n := n + 1) a '' K) ∩ {z | z i = 0})
  have hC : IsCompact C :=
    ((chart_image_compact a hK ha).inter_right
      (isClosed_eq (PiLp.continuous_apply 2 _ i) continuous_const)).image (faceProject i).continuous
  have hCt : C ⊆ faceInsert i ⁻¹' (coordinates (n := n + 1) a).target := by
    rintro u ⟨z, ⟨hz, hi⟩, rfl⟩
    change faceInsert i (faceProject i z) ∈ (coordinates (n := n + 1) a).target
    rw [faceInsert_project i hi]
    exact chart_image_subset a ha hz
  have hsub : faceDomain a i K ⊆ C := by
    intro u hu
    refine ⟨faceInsert i u, ⟨⟨(coordinates (n := n + 1) a).symm (faceInsert i u),
      hu.2.1, (coordinates (n := n + 1) a).right_inv hu.1⟩, insertZero_apply_same _ _⟩,
      faceProject_insert i u⟩
  have hcont : ContinuousOn (faceFluxCoord g F X a i) C := by
    have hI : ContinuousOn (faceInsert i) C := (faceInsert i).continuous.continuousOn
    have hc := (continuousOn_extChartAt_symm (I := Q (n + 1)) a).comp hI hCt
    have hW := ((PiLp.continuous_apply 2 _ i).comp_continuousOn
      (weightedVector_smooth g X hX a).continuousOn).comp hI hCt
    exact ((hF.comp hc fun u hu => (coordinates (n := n + 1) a).map_target (hCt hu)).mul hW).neg
  exact (hcont.integrableOn_compact hC).mono_set hsub

private theorem faceSide_cover (a b : M) (i : Fin (n + 1)) {p : M}
    (ha : p ∈ faceSide a i) (hb : p ∈ (coordinates (n := n + 1) b).source) :
    ∃ j : Fin (n + 1), p ∈ faceSide b j := by
  obtain ⟨j, hj⟩ := transition_unique_face a b ha.1 hb i ha.2.1 ha.2.2
  exact ⟨j, hb, hj⟩

private theorem face_sum_transfer (g : MetricField (n := n + 1) (M := M)) (F : M → ℝ)
    (X : VectorField (n := n + 1) (M := M)) (a b : M) {S : Set M} (hS : MeasurableSet S)
    (ha : S ⊆ (coordinates (n := n + 1) a).source)
    (hb : S ⊆ (coordinates (n := n + 1) b).source)
    (hI : ∀ i, IntegrableOn (faceFluxCoord g F X a i) (faceDomain a i S)) :
    (∀ j, IntegrableOn (faceFluxCoord g F X b j) (faceDomain b j S)) ∧
      (∑ j : Fin (n + 1), ∫ u in faceDomain b j S, faceFluxCoord g F X b j u) =
        (∑ i : Fin (n + 1), ∫ u in faceDomain a i S, faceFluxCoord g F X a i u) := by
  let T := fun i j : Fin (n + 1) => S ∩ faceSide (n := n) a i ∩ faceSide (n := n) b j
  have hm : ∀ i j, MeasurableSet (T i j) := fun i j =>
    (hS.inter (faceSide_measurable a i)).inter (faceSide_measurable b j)
  have hsub : ∀ i j, T i j ⊆ S := fun _ _ _ h => h.1.1
  have hdis₁ j : Pairwise (fun i k => Disjoint (T i j) (T k j)) := by
    intro i k hik
    exact Set.disjoint_left.mpr fun p hp hq =>
      Set.disjoint_left.mp (faceSide_disjoint a hik) hp.1.2 hq.1.2
  have hdis₂ i : Pairwise (fun j k => Disjoint (T i j) (T i k)) := by
    intro j k hjk
    exact Set.disjoint_left.mpr fun p hp hq =>
      Set.disjoint_left.mp (faceSide_disjoint b hjk) hp.2 hq.2
  have hpa i := faceDomain_partition a i (hsub i) (hdis₂ i) (fun p hp hpi => by
    obtain ⟨j, hj⟩ := faceSide_cover a b i hpi (hb hp)
    exact ⟨j, ⟨hp, hpi⟩, hj⟩)
  have hpb j := faceDomain_partition b j (fun i => hsub i j) (hdis₁ j) (fun p hp hpj => by
    obtain ⟨i, hi⟩ := faceSide_cover b a j hpj (ha hp)
    exact ⟨i, ⟨hp, hi⟩, hpj⟩)
  have hia i j := (hI i).mono_set (faceDomain_mono a i (hsub i j))
  have hib i j := (face_overlap_integrable g F X a b i j (hm i j)
    (fun _ h => h.1.2) (fun _ h => h.2)).mpr (hia i j)
  refine ⟨fun j => (hpb j).1 ▸ integrableOn_finite_iUnion.mpr (fun i => hib i j), ?_⟩
  calc
    _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), ∫ u in faceDomain b j (T i j),
        faceFluxCoord g F X b j u := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← (hpb j).1]
      exact integral_iUnion_fintype (fun i => faceDomain_measurable b j (hm i j))
        (hpb j).2 (fun i => hib i j)
    _ = ∑ j : Fin (n + 1), ∑ i : Fin (n + 1), ∫ u in faceDomain a i (T i j),
        faceFluxCoord g F X a i u := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact face_overlap_transfer g F X a b i j (hm i j) (fun _ h => h.1.2) (fun _ h => h.2)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← (hpa i).1]
      exact (integral_iUnion_fintype (fun j => faceDomain_measurable a i (hm i j))
        (hpa i).2 (hia i)).symm

private theorem face_reindex_set (a : M) (i : Fin (n + 1)) (S : Set M) :
    (faceReindex i) ⁻¹' {v | insertZero i v ∈ (coordinates (n := n + 1) a).target ∧
      (coordinates (n := n + 1) a).symm (insertZero i v) ∈ S ∧
        ∀ j : FaceIndices i, 0 < v j} = faceDomain a i S := by
  ext u
  change (_ ∧ _ ∧ ∀ j : FaceIndices i, 0 < faceReindex i u j) ↔ (_ ∧ _ ∧ ∀ k, 0 < u k)
  refine Iff.rfl.and (Iff.rfl.and ?_)
  constructor
  · intro h k
    have hk : 0 < faceReindex i u ⟨i.succAbove k, Fin.succAbove_ne _ _⟩ := h (faceEquiv i k)
    rwa [faceReindex_apply_succAbove] at hk
  · intro h j
    obtain ⟨k, rfl⟩ := (faceEquiv i).surjective j
    change 0 < faceReindex i u ⟨i.succAbove k, Fin.succAbove_ne _ _⟩
    rw [faceReindex_apply_succAbove]
    exact h k

private theorem boundaryFlux_eq (g : MetricField (n := n + 1) (M := M)) (F : M → ℝ)
    (X : VectorField (n := n + 1) (M := M)) :
    boundaryFlux g F X =
      ∑ k : Fin (chartList (n + 1) M).length, ∑ i : Fin (n + 1),
        ∫ u in faceDomain ((chartList (n + 1) M).get k) i (assignedSource (n := n + 1) _ k),
          faceFluxCoord g F X ((chartList (n + 1) M).get k) i u := by
  classical
  unfold boundaryFlux
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  let a := (chartList (n + 1) M).get k
  let S := assignedSource (n := n + 1) (chartList (n + 1) M) k
  let U := {v | insertZero i v ∈ (coordinates (n := n + 1) a).target ∧
    (coordinates (n := n + 1) a).symm (insertZero i v) ∈ S ∧ ∀ j : FaceIndices i, 0 < v j}
  have hU : {v | insertZero i v ∈ assignedTarget (n := n + 1) (chartList (n + 1) M) k ∧
    ∀ j : FaceIndices i, 0 < v j} = U := by
    rw [assignedTarget_eq, chart_image_eq _ (assignedSource_subset _ _)]
    ext v
    simp [U, a, S, and_assoc]
  rw [hU, ← (faceReindex_volume i).setIntegral_preimage_emb
    (faceReindex i).toHomeomorph.toMeasurableEquiv.measurableEmbedding, face_reindex_set]
  apply setIntegral_congr_fun (faceDomain_measurable a i (assignedSource_measurable _ k))
  intro u hu
  change F ((coordinates (n := n + 1) a).symm (faceInsert i u)) *
    normalPairing g a (faceInsert i u) i (vectorInChart X a (faceInsert i u)) *
      faceDensity g a (faceInsert i u) i = faceFluxCoord g F X a i u
  rw [mul_assoc, face_flux_density g a hu.1 i _]
  simp only [faceFluxCoord, weightedVector, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_neg]

private theorem boundary_local (g : MetricField (n := n + 1) (M := M)) (a : M)
    {K : Set M} {F : M → ℝ} (hK : IsCompact K)
    (ha : K ⊆ (coordinates (n := n + 1) a).source)
    (hF : ContinuousOn F (coordinates (n := n + 1) a).source)
    (hz : ∀ p ∉ K, F p = 0) (X : VectorField (n := n + 1) (M := M))
    (hX : ContMDiff (Q (n + 1)) ((Q (n + 1)).prod 𝓘(ℝ, E (n + 1))) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q (n + 1)) M))) :
    (boundaryFlux g F X = ∑ i : Fin (n + 1),
      ∫ u in faceDomain a i K, faceFluxCoord g F X a i u) ∧
    (∀ (k : Fin (chartList (n + 1) M).length) (i : Fin (n + 1)),
      IntegrableOn (faceFluxCoord g F X ((chartList (n + 1) M).get k) i)
        (faceDomain ((chartList (n + 1) M).get k) i (assignedSource (n := n + 1) _ k))) := by
  classical
  let cs := chartList (n + 1) M
  let R := assignedSource (n := n + 1) cs
  let S := fun k => R k ∩ K
  have hm k : MeasurableSet (S k) := (assignedSource_measurable cs k).inter hK.isClosed.measurableSet
  have hi := faceDomain_integrable_compact g a hK ha hF X hX
  have hh k := face_sum_transfer g F X a (cs.get k) (hm k) (fun _ h => ha h.2)
    (fun _ h => h.1.1) (fun i => (hi i).mono_set (faceDomain_mono a i inter_subset_right))
  have hsub (k : Fin cs.length) (i : Fin (n + 1)) : faceDomain (cs.get k) i (S k) ⊆ faceDomain (cs.get k) i (R k) :=
    faceDomain_mono _ _ inter_subset_left
  have hzero (k : Fin cs.length) (i : Fin (n + 1)) : ∀ u ∈ faceDomain (cs.get k) i (R k) \ faceDomain (cs.get k) i (S k),
      faceFluxCoord g F X (cs.get k) i u = 0 := by
    intro u ⟨hu, hut⟩
    have ho : (coordinates (n := n + 1) (cs.get k)).symm (faceInsert i u) ∉ K := fun hk =>
      hut ⟨hu.1, ⟨hu.2.1, hk⟩, hu.2.2⟩
    simp only [faceFluxCoord, hz _ ho, zero_mul, neg_zero]
  have hR (k : Fin cs.length) (i : Fin (n + 1)) := faceDomain_measurable (cs.get k) i (assignedSource_measurable (n := n + 1) cs k)
  refine ⟨?_, fun k i => integrableOn_extend_zero (faceDomain_measurable _ _ (hm k))
    (hR k i) (hsub k i) ((hh k).1 i) (hzero k i)⟩
  rw [boundaryFlux_eq]
  calc
    _ = ∑ k : Fin cs.length, ∑ i : Fin (n + 1), ∫ u in faceDomain (cs.get k) i (S k),
        faceFluxCoord g F X (cs.get k) i u := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hR k i) (hsub k i) (hzero k i)
    _ = ∑ k : Fin cs.length, ∑ i : Fin (n + 1), ∫ u in faceDomain a i (S k),
        faceFluxCoord g F X a i u :=
      Finset.sum_congr rfl (fun k _ => (hh k).2)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have hp := faceDomain_partition a i (T := S) (fun _ => inter_subset_right)
        (fun k l hkl => Set.disjoint_left.mpr fun p hp hq =>
          Set.disjoint_left.mp (assignedSource_disjoint (n := n + 1) cs hkl) hp.1 hq.1)
        (fun p hp _ => by
          obtain ⟨k, hk⟩ := assignedSource_cover (n := n + 1) p
          exact ⟨k, hk, hp⟩)
      rw [← hp.1]
      exact (integral_iUnion_fintype (fun k => faceDomain_measurable a i (hm k)) hp.2
        (fun k => (hi i).mono_set (faceDomain_mono a i inter_subset_right))).symm

end Boundary

section Patching

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanQuadrant (n + 1)) M] [IsManifold (Q (n + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private theorem directional_continuous_source
    (f : M → ℝ) (hf : ContMDiff (Q (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (X : VectorField (n := n + 1) (M := M))
    (hX : ContMDiff (Q (n + 1)) ((Q (n + 1)).prod 𝓘(ℝ, E (n + 1))) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q (n + 1)) M))) (a : M) :
    ContinuousOn (directional f X) (coordinates (n := n + 1) a).source := by
  let c := coordinates (n := n + 1) a
  have hc := (directional_continuousOn f hf X hX a).comp
    (continuousOn_extChartAt (I := Q (n + 1)) a) (fun p hp => c.map_source hp)
  apply hc.congr
  intro p hp
  change directional f X p = directional f X (c.symm (c p))
  rw [c.left_inv hp]

private theorem chart_face_term (g : MetricField (n := n + 1) (M := M)) (a : M)
    (f : M → ℝ) (X : VectorField (n := n + 1) (M := M))
    {K : Set M} (hz : ∀ p ∉ K, f p = 0) (i : Fin (n + 1)) :
    -(∫ v in {v ∈ openQuadrant (FaceIndices i) |
      insertZero i v ∈ (coordinates (n := n + 1) a).target},
      (f ((coordinates (n := n + 1) a).symm (insertZero i v)) •
        weightedVector g X a (insertZero i v)) i) =
      ∫ u in faceDomain a i K, faceFluxCoord g f X a i u := by
  let c := coordinates (n := n + 1) a
  let G := fun v : EuclideanSpace ℝ (FaceIndices i) =>
    -(f (c.symm (insertZero i v)) * weightedVector g X a (insertZero i v) i)
  have he : (fun v => -((f (c.symm (insertZero i v)) •
      weightedVector g X a (insertZero i v)) i)) = G := by
    funext v
    rfl
  have hset : {v ∈ openQuadrant (FaceIndices i) | insertZero i v ∈ c.target} =
    {v | insertZero i v ∈ c.target ∧ c.symm (insertZero i v) ∈ (univ : Set M) ∧
      ∀ j : FaceIndices i, 0 < v j} := by
    ext v
    simp [openQuadrant, and_comm]
  rw [← integral_neg, he, hset, ← (faceReindex_volume i).setIntegral_preimage_emb
    (faceReindex i).toHomeomorph.toMeasurableEquiv.measurableEmbedding G _, face_reindex_set]
  change (∫ u in faceDomain a i (univ : Set M), faceFluxCoord g f X a i u) = _
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (faceDomain_measurable a i MeasurableSet.univ) (faceDomain_mono a i (subset_univ K))
  intro u ⟨hu, huk⟩
  have hp : c.symm (faceInsert i u) ∉ K := fun h => huk ⟨hu.1, h, hu.2.2⟩
  change -(f (c.symm (faceInsert i u)) * weightedVector g X a (faceInsert i u) i) = 0
  rw [hz _ hp, zero_mul, neg_zero]

private theorem ibp_local (g : MetricField (n := n + 1) (M := M)) (a : M)
    (f : M → ℝ) (hf : ContMDiff (Q (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (X : VectorField (n := n + 1) (M := M))
    (hX : ContMDiff (Q (n + 1)) ((Q (n + 1)).prod 𝓘(ℝ, E (n + 1))) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q (n + 1)) M)))
    {K : Set M} (hK : IsCompact K) (hfK : tsupport f ⊆ K)
    (ha : K ⊆ (coordinates (n := n + 1) a).source) :
    (volumeIntegral g (fun p => directional f X p + f p * divergence g X p) =
      boundaryFlux g f X) ∧
    (∀ k : Fin (chartList (n + 1) M).length,
      let b := (chartList (n + 1) M).get k
      IntegrableOn (fun z => (directional f X ((coordinates b).symm z) +
        f ((coordinates b).symm z) * divergence g X ((coordinates b).symm z)) *
          volumeDensity g b z) (assignedTarget (chartList (n + 1) M) k)) ∧
    (∀ (k : Fin (chartList (n + 1) M).length) (i : Fin (n + 1)),
      let b := (chartList (n + 1) M).get k
      IntegrableOn (faceFluxCoord g f X b i)
        (faceDomain b i (assignedSource (n := n + 1) _ k))) := by
  classical
  let c := coordinates (n := n + 1) a
  let W := fun z => f (c.symm z) • weightedVector g X a z
  have hf0 : ∀ p ∉ K, f p = 0 := fun p hp =>
    Function.notMem_support.mp (fun h => hp (hfK (subset_closure h)))
  have hd0 : ∀ p ∉ K, directional f X p = 0 := fun p hp =>
    directional_zero_of_outside f hf X (fun h => hp (hfK h))
  have hv := volume_local g a (F := fun p => directional f X p + f p * divergence g X p) hK ha
    ((directional_continuous_source f hf X hX a).add
      (hf.continuous.mul (divergence_continuous g X hX)).continuousOn)
    (fun p hp => by simp only [hf0 p hp, hd0 p hp, zero_mul, add_zero])
  have hb := boundary_local g a hK ha hf.continuous.continuousOn hf0 X hX
  refine ⟨?_, hv.2, hb.2⟩
  rw [hv.1, hb.1]
  have hW : ContDiffOn ℝ ∞ W c.target :=
    (((hf.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm (I := Q (n + 1)) a)
      (fun _ _ => mem_univ _)).contDiffOn).smul (weightedVector_smooth g X hX a)
  have hw0 : ∀ z ∈ c.target \ (c '' K), W z = 0 := by
    intro z ⟨hzt, hzk⟩
    have h : c.symm z ∉ K := fun hz => hzk ⟨_, hz, c.right_inv hzt⟩
    simp only [W, hf0 _ h, zero_smul]
  have h := chart_quadrant_divergence a W hW (c '' K) (chart_image_compact a hK ha)
    (chart_image_subset a ha) hw0
  calc
    _ = ∫ z in c.target, chartTrace (fderivWithin ℝ W c.target z) := by
      apply setIntegral_congr_fun (measurableSet_chartTarget a)
      intro z hz
      dsimp only [W, c]
      rw [chartTrace_smul_weightedVector g X hX a f hf hz,
        ← chartDiv_mul_density g X a hz,
        ← divergence_eq_chartDiv g X hX a (c.map_target hz)]
      let p := c.symm z
      change (directional f X p + f p * divergence g X p) * volumeDensity g a z =
        volumeDensity g a z * directional f X p + f p * (divergence g X p * volumeDensity g a z)
      ring
    _ = ∑ i : Fin (n + 1), -(∫ v in {v ∈ openQuadrant (FaceIndices i) | insertZero i v ∈ c.target},
        W (insertZero i v) i) := h
    _ = _ := Finset.sum_congr rfl fun i _ => chart_face_term g a f X hf0 i

private theorem volumeIntegral_sum {ι : Type*} [Fintype ι]
    (g : MetricField (n := n + 1) (M := M)) (F : ι → M → ℝ)
    (hF : ∀ (i : ι) (k : Fin (chartList (n + 1) M).length),
      let a := (chartList (n + 1) M).get k
      IntegrableOn (fun z => F i ((coordinates a).symm z) * volumeDensity g a z)
        (assignedTarget (chartList (n + 1) M) k)) :
    volumeIntegral g (fun p => ∑ i, F i p) = ∑ i, volumeIntegral g (F i) := by
  classical
  unfold volumeIntegral
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_mul]
  exact integral_finsetSum Finset.univ (fun i _ => hF i k)

private theorem boundaryFlux_sum {ι : Type*} [Fintype ι]
    (g : MetricField (n := n + 1) (M := M)) (F : ι → M → ℝ)
    (X : VectorField (n := n + 1) (M := M))
    (hF : ∀ (j : ι) (k : Fin (chartList (n + 1) M).length) (i : Fin (n + 1)),
      let a := (chartList (n + 1) M).get k
      IntegrableOn (faceFluxCoord g (F j) X a i)
        (faceDomain a i (assignedSource (n := n + 1) _ k))) :
    boundaryFlux g (fun p => ∑ j, F j p) X = ∑ j, boundaryFlux g (F j) X := by
  classical
  simp only [boundaryFlux_eq]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [faceFluxCoord, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact integral_finsetSum Finset.univ (fun j _ => hF j k i)

private theorem ibp_patched (g : MetricField (n := n + 1) (M := M)) (f : M → ℝ)
    (hf : ContMDiff (Q (n + 1)) 𝓘(ℝ, ℝ) ∞ f) (X : VectorField (n := n + 1) (M := M))
    (hX : ContMDiff (Q (n + 1)) ((Q (n + 1)).prod 𝓘(ℝ, E (n + 1))) ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (Q (n + 1)) M))) :
    volumeIntegral g (directional f X) =
      boundaryFlux g f X - volumeIntegral g (fun p => f p * divergence g X p) := by
  classical
  let cs := chartList (n + 1) M
  let U := fun k : Fin cs.length => (coordinates (n := n + 1) (cs.get k)).source
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (Q (n + 1))
    (isClosed_univ : IsClosed (univ : Set M)) U (fun _ => isOpen_extChartAt_source _)
    (fun p _ => by
      obtain ⟨k, hk⟩ := assignedSource_cover (n := n + 1) p
      exact mem_iUnion.mpr ⟨k, hk.1⟩)
  let fk := fun k p => ρ k p * f p
  let K := fun k => tsupport (ρ k)
  have hK k : IsCompact (K k) := isClosed_closure.isCompact
  have hfk k : ContMDiff (Q (n + 1)) 𝓘(ℝ, ℝ) ∞ (fk k) :=
    (ρ k).contMDiff.mul hf
  have hfkK k : tsupport (fk k) ⊆ K k := by
    apply closure_mono
    intro p hp
    exact fun h => hp (by simp only [fk, h, zero_mul])
  have hsumf : (fun p => ∑ k, fk k p) = f := by
    funext p
    rw [show (∑ k, fk k p) = (∑ k, ρ k p) * f p from (Finset.sum_mul _ _ _).symm]
    rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ p), one_mul]
  have hsumd (p : M) : (∑ k, directional (fk k) X p) = directional f X p := by
    have hd := HasMFDerivAt.sum (t := Finset.univ) (fun k _ =>
      ((hfk k).mdifferentiableAt (by simp) : MDifferentiableAt (Q (n + 1)) 𝓘(ℝ, ℝ)
        (fk k) p).hasMFDerivAt)
    have h := hd.mfderiv
    rw [show (∑ k, fk k) = f by
      funext p
      simpa only [Finset.sum_apply] using congrFun hsumf p] at h
    let D : Fin cs.length → TangentSpace (Q (n + 1)) p →L[ℝ] ℝ :=
      fun k => mfderiv (Q (n + 1)) 𝓘(ℝ, ℝ) (fk k) p
    change mfderiv (Q (n + 1)) 𝓘(ℝ, ℝ) f p = ∑ k, D k at h
    change (∑ k, D k (X p)) = (mfderiv (Q (n + 1)) 𝓘(ℝ, ℝ) f p :
      TangentSpace (Q (n + 1)) p →L[ℝ] ℝ) (X p)
    calc
      (∑ k, D k (X p)) = (∑ k, D k) (X p) := by simp only [sum_apply]
      _ = _ := (congrArg (fun L : TangentSpace (Q (n + 1)) p →L[ℝ] ℝ => L (X p)) h).symm
  let F := fun p => directional f X p + f p * divergence g X p
  let Fk := fun k p => directional (fk k) X p + fk k p * divergence g X p
  have hsumF : (fun p => ∑ k, Fk k p) = F := by
    funext p
    simp only [Fk, F, Finset.sum_add_distrib, ← Finset.sum_mul, hsumd, congrFun hsumf p]
  have hl k := ibp_local g (cs.get k) (fk k) (hfk k) X hX (hK k) (hfkK k) (hρ k)
  have hall : volumeIntegral g F = boundaryFlux g f X := by
    rw [← hsumF, ← hsumf, volumeIntegral_sum g Fk (fun k => (hl k).2.1),
      boundaryFlux_sum g fk X (fun k => (hl k).2.2)]
    exact Finset.sum_congr rfl fun k _ => (hl k).1
  have hdk k := (volume_local g (cs.get k) (hK k) (hρ k)
    (directional_continuous_source (fk k) (hfk k) X hX (cs.get k))
    (fun p hp => directional_zero_of_outside (fk k) (hfk k) X (fun h => hp (hfkK k h)))).2
  have hmk k := (volume_local g (cs.get k) (F := fun p => fk k p * divergence g X p) (hK k) (hρ k)
    (((hfk k).continuous.mul (divergence_continuous g X hX)).continuousOn)
    (fun p hp => by
      have h0 : fk k p = 0 := Function.notMem_support.mp (fun h => hp (hfkK k (subset_closure h)))
      rw [h0, zero_mul])).2
  have hId (k : Fin cs.length) :
      IntegrableOn (fun z => directional f X ((coordinates (cs.get k)).symm z) *
        volumeDensity g (cs.get k) z) (assignedTarget cs k) := by
    simp only [← hsumd, Finset.sum_mul]
    exact integrable_finsetSum _ (fun j _ => hdk j k)
  have hIm (k : Fin cs.length) :
      IntegrableOn (fun z => f ((coordinates (cs.get k)).symm z) *
        divergence g X ((coordinates (cs.get k)).symm z) * volumeDensity g (cs.get k) z)
        (assignedTarget cs k) := by
    rw [← hsumf]
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ (fun j _ => hmk j k)
  have hadd : volumeIntegral g F =
      volumeIntegral g (directional f X) +
        volumeIntegral g (fun p => f p * divergence g X p) := by
    unfold volumeIntegral
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [F, add_mul]
    exact integral_add (hId k) (hIm k)
  linarith [hall, hadd]

end Patching

end Mo331686
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_331686.main := by
  intro n M _ _ _ _ _ _ g f hf X hX
  cases n with
  | zero =>
    have hx0 (p : M) : X p = 0 := by
      have hv : (X p : E 0) = (0 : E 0) := by
        apply WithLp.ofLp_injective
        funext i
        exact i.elim0
      exact hv
    have hdf (p : M) : (mfderiv (Q 0) 𝓘(ℝ, ℝ) f p (X p) : ℝ) = (0 : ℝ) := by
      rw [hx0]
      exact map_zero _
    simp only [hdf, volumeIntegral, boundaryFlux, divergence, Finset.univ_eq_empty,
      Finset.sum_empty, zero_div, mul_zero, zero_mul, integral_zero, Finset.sum_const_zero, sub_zero]
  | succ n =>
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    exact OMA.Mo331686.ibp_patched g f hf X hX
