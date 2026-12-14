import OMAReductions.R_mo_100554_R1

/-!
# Exact supports of tilings from bounded patches

The common parameter for all positive edges comes from compactness of pointwise
placements. In the converse direction the witness may lie on the boundary of
its parameter box. We intersect a rational neighborhood of this witness with
the old box so that all mesh and area bounds survive, even for singleton intervals.

The geometric and compactness lemmas below are from the merged parent proof.
-/

open Set
open scoped BigOperators ENNReal
open OMA.S_mo_100554

namespace MeshSupport

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/mo-100554.lean#L15-L21 (via LTS Wiki)
theorem tiles_mono {n : ℕ} {P : Fin n → Set Plane} {S U : Finset (Fin n)}
    (hSU : S ⊆ U) (hS : Tiles P S) : Tiles P U := by
  obtain ⟨T, cover, disjoint, kinds⟩ := hS
  refine ⟨T, cover, disjoint, ?_⟩
  intro Q hQ
  obtain ⟨i, hi, hcong⟩ := kinds Q hQ
  exact ⟨i, hSU hi, hcong⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/mo-100554.lean#L45-L64 (via LTS Wiki)
theorem maximal_forbidden_superset {n : ℕ} {edges : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : IsForbidden edges S) :
    ∃ U, S ⊆ U ∧ IsMaximalForbidden edges U := by
  classical
  have aux (k : ℕ) (S : Finset (Fin n)) (hcard : n - S.card = k)
      (hS : IsForbidden edges S) : ∃ U, S ⊆ U ∧ IsMaximalForbidden edges U := by
    induction k using Nat.strong_induction_on generalizing S with
    | h k ih =>
      by_cases hmax : IsMaximalForbidden edges S
      · exact ⟨S, Finset.Subset.rfl, hmax⟩
      · have hbig : ∃ U, S ⊆ U ∧ IsForbidden edges U ∧ U ≠ S := by
          simpa [IsMaximalForbidden, hS] using hmax
        obtain ⟨U, hSU, hU, hne⟩ := hbig
        have hlt : S.card < U.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSU, Ne.symm hne⟩)
        have hle : U.card ≤ n := by
          simpa using Finset.card_le_univ U
        obtain ⟨V, hUV, hV⟩ := ih (n - U.card) (by omega) U rfl hU
        exact ⟨V, hSU.trans hUV, hV⟩
  exact aux _ S rfl hS

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/mo-100554.lean#L103-L913 (via LTS Wiki)
theorem isCompact_box {n : ℕ} (code : PatchCode n) :
    IsCompact {p : Parameters code | InBox code p} := by
  unfold InBox
  exact isCompact_pi_infinite fun v => isCompact_pi_infinite fun i =>
    isCompact_pi_infinite fun k => isCompact_Icc

theorem compact_assignment {ι X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    (K : Set X) (F : ι → Set D) (R : ι → ι → Set (X × D × D))
    (hK : IsCompact K) (hF : ∀ i, IsCompact (F i))
    (hFn : ∀ i, (F i).Nonempty) (hR : ∀ i j, IsClosed (R i j))
    (hfinite : ∀ I : Finset ι, ∃ p ∈ K, ∃ d : ι → D,
      (∀ i ∈ I, d i ∈ F i) ∧ ∀ i ∈ I, ∀ j ∈ I, (p, d i, d j) ∈ R i j) :
    ∃ p ∈ K, ∃ d : ι → D, (∀ i, d i ∈ F i) ∧ ∀ i j, (p, d i, d j) ∈ R i j := by
  classical
  let ambient : Set (X × (ι → D)) := K ×ˢ {d | ∀ i, d i ∈ F i}
  let V : ι × ι → Set (X × (ι → D)) := fun ij =>
    (fun z => (z.1, z.2 ij.1, z.2 ij.2)) ⁻¹' R ij.1 ij.2
  have hc : IsCompact ambient := hK.prod (isCompact_pi_infinite hF)
  have hv (ij : ι × ι) : IsClosed (V ij) :=
    (hR ij.1 ij.2).preimage (continuous_fst.prodMk
      (((continuous_apply ij.1).comp continuous_snd).prodMk
        ((continuous_apply ij.2).comp continuous_snd)))
  have hf (J : Finset (ι × ι)) : (ambient ∩ ⋂ ij ∈ J, V ij).Nonempty := by
    let I := J.image Prod.fst ∪ J.image Prod.snd
    obtain ⟨p, hp, d, hd, hrel⟩ := hfinite I
    let e : ι → D := fun i => if i ∈ I then d i else (hFn i).choose
    have he (i : ι) : e i ∈ F i := by
      by_cases hi : i ∈ I
      · simpa [e, hi] using hd i hi
      · simpa [e, hi] using (hFn i).choose_spec
    refine ⟨(p, e), ⟨hp, he⟩, ?_⟩
    simp only [mem_iInter]
    intro ij hij
    have h1 : ij.1 ∈ I := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hij))
    have h2 : ij.2 ∈ I := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hij))
    exact show (p, e ij.1, e ij.2) ∈ R ij.1 ij.2 by
      simpa [e, h1, h2] using hrel ij.1 h1 ij.2 h2
  obtain ⟨⟨p, d⟩, ⟨hp, hd⟩, hr⟩ := hc.inter_iInter_nonempty V hv hf
  exact ⟨p, hp, d, hd, fun i j => mem_iInter.mp hr (i, j)⟩

theorem isClosed_mem_faceHull {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) (face : Finset (Fin m)) :
    IsClosed {z : X | x z ∈ FaceHull (p z) face} := by
  let C := stdSimplex ℝ (Fin m)
  let W : Set (X × C) := {w | (∀ i, i ∉ face → w.2.val i = 0) ∧
    ∀ k, x w.1 k = ∑ i, w.2.val i * p w.1 i k}
  have hw (i : Fin m) : Continuous (fun w : X × C => w.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hW : IsClosed W := by
    have eqW : W = ((⋂ i, ⋂ _ : i ∉ face, {w : X × C | w.2.val i = 0}) ∩
      ⋂ k, {w : X × C | x w.1 k = ∑ i, w.2.val i * p w.1 i k}) := by
      ext w
      simp [W]
    rw [eqW]
    refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (hw i) continuous_const).inter (isClosed_iInter fun k => ?_)
    exact isClosed_eq ((continuous_apply k).comp (hx.comp continuous_fst))
      (continuous_finsetSum _ fun i _ => (hw i).mul
        ((continuous_apply k).comp ((continuous_apply i).comp (hp.comp continuous_fst))))
  convert isClosedMap_fst_of_compactSpace W hW using 1
  ext z
  constructor
  · rintro ⟨t, hnonneg, hzero, hsum, heq⟩
    exact ⟨(z, ⟨t, hnonneg, hsum⟩), ⟨hzero, heq⟩, rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨hzero, heq⟩, rfl⟩
    exact ⟨t.val, t.property.1, hzero, t.property.2, heq⟩

theorem isClosed_mem_meshRegion {X : Type*} [TopologicalSpace X] {mesh : Mesh}
    (p : X → Fin mesh.vertexCount → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) :
    IsClosed {z : X | x z ∈ MeshRegion mesh (p z)} := by
  have h : {z : X | x z ∈ MeshRegion mesh (p z)} =
      ⋃ f ∈ mesh.faces, {z : X | x z ∈ FaceHull (p z) f} := by
    ext z
    simp [MeshRegion]
  rw [h]
  exact isClosed_biUnion_finset fun f _ => isClosed_mem_faceHull p x hp hx f

theorem image_faceHull {m : ℕ} (p : Fin m → Coordinates) (face : Finset (Fin m))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates) :
    AffineCopy A t (FaceHull p face) =
      FaceHull (fun i k => (∑ j, A k j * p i j) + t k) face := by
  have commute (w : Fin m → ℝ) (hw : ∑ i, w i = 1) (k : Fin 2) :
      ∑ i, w i * ((∑ j, A k j * p i j) + t k) =
        (∑ j, A k j * (∑ i, w i * p i j)) + t k := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  ext x
  constructor
  · rintro ⟨y, ⟨w, hn, hz, hs, hy⟩, rfl⟩
    exact ⟨w, hn, hz, hs, fun k => by rw [commute w hs k]; simp_rw [hy]⟩
  · rintro ⟨w, hn, hz, hs, hx⟩
    refine ⟨fun k => ∑ i, w i * p i k, ⟨w, hn, hz, hs, fun _ => rfl⟩, ?_⟩
    funext k
    exact (commute w hs k).symm.trans (hx k).symm

theorem image_meshRegion {mesh : Mesh} (p : Fin mesh.vertexCount → Coordinates)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates) :
    AffineCopy A t (MeshRegion mesh p) =
      MeshRegion mesh (fun i k => (∑ j, A k j * p i j) + t k) := by
  simp only [MeshRegion, AffineCopy, image_iUnion]
  congr 1
  funext f
  congr 1
  funext hf
  exact image_faceHull p f A t

noncomputable def planeCoordinates : Plane ≃ₜ Coordinates :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph

theorem planeCoordinates_apply (x : Plane) (i : Fin 2) : planeCoordinates x i = x i := rfl

theorem sqdist_coordinates (x y : Plane) :
    SquaredDistance (planeCoordinates x) (planeCoordinates y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [SquaredDistance, planeCoordinates_apply, Real.dist_eq, sq_abs]

theorem coordinateInterior_eq (P : Set Coordinates) : CoordinateInterior P = interior P := by
  ext x
  let y := planeCoordinates.symm x
  have hy : planeCoordinates y = x := planeCoordinates.apply_symm_apply x
  rw [← hy]
  change planeCoordinates y ∈ CoordinateInterior P ↔
    y ∈ planeCoordinates ⁻¹' interior P
  rw [planeCoordinates.preimage_interior]
  constructor
  · rintro ⟨ε, hε, hεP⟩
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, ?_⟩
    intro z hz
    refine hεP (planeCoordinates z) ?_
    rw [sqdist_coordinates, dist_comm]
    have hz' : dist z y < ε := hz
    nlinarith [dist_nonneg (x := z) (y := y)]
  · intro h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    refine ⟨ε, hε, fun z hz => ?_⟩
    obtain ⟨u, rfl⟩ := planeCoordinates.surjective z
    apply hball
    change dist u y < ε
    rw [sqdist_coordinates, dist_comm] at hz
    nlinarith [dist_nonneg (x := u) (y := y)]

theorem orthogonal_transpose_mul (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) : A.transpose * A = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using hA i j

theorem orthogonal_entry_bound (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (i j : Fin 2) : |A i j| ≤ 1 := by
  have h := hA j j
  have h' : (A i j) ^ 2 ≤ ∑ k, A k j * A k j := by
    simpa [pow_two] using (Finset.single_le_sum (f := fun k => A k j * A k j)
      (fun k _ => mul_self_nonneg (A k j)) (Finset.mem_univ i))
  rw [h, if_pos rfl] at h'
  nlinarith [abs_nonneg (A i j), sq_abs (A i j)]

theorem affine_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (x : Coordinates) :
    ∑ i, (∑ j, A i j * x j) ^ 2 = ∑ j, (x j) ^ 2 := by
  have h0 := hA 0 0
  have h1 := hA 1 1
  have h01 := hA 0 1
  simp [Fin.sum_univ_two] at h0 h1 h01 ⊢
  linear_combination (x 0)^2 * h0 + (x 1)^2 * h1 + 2 * x 0 * x 1 * h01

noncomputable def motionOfMatrix (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) : Plane ≃ᵢ Plane := by
  let f : Plane →ₗ[ℝ] Plane := Matrix.toEuclideanLin A
  let g : Plane →ₗ[ℝ] Plane := Matrix.toEuclideanLin A.transpose
  have hgf : g.comp f = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLpLin_mul_same, orthogonal_transpose_mul A hA, Matrix.toLpLin_one]
  have hfg : f.comp g = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLpLin_mul_same,
      mul_eq_one_comm.mp (orthogonal_transpose_mul A hA), Matrix.toLpLin_one]
  have hnorm (x : Plane) : ‖f x‖ = ‖x‖ := by
    have H : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact affine_norm_sq A hA (planeCoordinates x)
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let e : Plane ≃ₗᵢ[ℝ] Plane :=
    { toLinearEquiv := LinearEquiv.ofLinearMap f g hfg hgf
      norm_map' := hnorm }
  exact e.toIsometryEquiv.trans (IsometryEquiv.addRight (planeCoordinates.symm t))

theorem motionOfMatrix_coordinates (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) (x : Plane) (k : Fin 2) :
    planeCoordinates (motionOfMatrix A hA t x) k = (∑ j, A k j * planeCoordinates x j) + t k :=
  rfl

theorem polygonCongruent_of_affineCongruent {P Q : Set Coordinates}
    (h : AffineCongruent P Q) :
    PolygonCongruent (planeCoordinates ⁻¹' P) (planeCoordinates ⁻¹' Q) := by
  obtain ⟨A, t, hA, rfl⟩ := h
  refine ⟨motionOfMatrix A hA t, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨planeCoordinates x, hx, ?_⟩
    funext k
    exact (motionOfMatrix_coordinates A hA t x k).symm
  · rintro ⟨z, hz, heq⟩
    refine ⟨planeCoordinates.symm z, by simpa using hz, planeCoordinates.injective ?_⟩
    funext k
    simpa [motionOfMatrix_coordinates] using congrFun heq k

theorem motion_matrix (motion : Plane ≃ᵢ Plane) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates),
      IsOrthogonalMatrix A ∧ ∀ x k, planeCoordinates (motion x) k =
        (∑ j, A k j * planeCoordinates x j) + t k := by
  let e := motion.toRealAffineIsometryEquiv
  let f := e.linearIsometryEquiv
  let A := Matrix.toEuclideanLin.symm f.toLinearEquiv.toLinearMap
  have hAx (x : Plane) (k : Fin 2) :
      f x k = ∑ j, A k j * x j := by
    change (f.toLinearEquiv.toLinearMap x) k = _
    rw [← Matrix.toEuclideanLin.apply_symm_apply f.toLinearEquiv.toLinearMap]
    rfl
  have hsingle (i k : Fin 2) : f (EuclideanSpace.single i 1) k = A k i := by
    rw [hAx]
    simp [mul_ite]
  refine ⟨A, planeCoordinates (motion 0), ?_, ?_⟩
  · intro i j
    have h := f.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_single_left] at h
    simp [dotProduct, hsingle, Fin.sum_univ_two] at h ⊢
    linear_combination h
  · intro x k
    have h := e.map_vadd (0 : Plane) x
    change e (x + 0) = f x + e 0 at h
    rw [add_zero] at h
    change e x k = _ + e 0 k
    rw [h]
    exact congrArg (fun z : ℝ => z + e 0 k) (hAx x k)

theorem affineCongruent_of_polygonCongruent {P Q : Set Coordinates}
    (h : PolygonCongruent (planeCoordinates ⁻¹' P) (planeCoordinates ⁻¹' Q)) :
    AffineCongruent P Q := by
  obtain ⟨motion, hmotion⟩ := h
  obtain ⟨A, t, hA, ht⟩ := motion_matrix motion
  refine ⟨A, t, hA, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h₁ : planeCoordinates.symm x ∈ planeCoordinates ⁻¹' P := by simpa using hx
    have h₂ : motion (planeCoordinates.symm x) ∈ planeCoordinates ⁻¹' Q := by
      rw [← hmotion]
      exact mem_image_of_mem motion h₁
    have heq : planeCoordinates (motion (planeCoordinates.symm x)) =
        fun k => (∑ j, A k j * x j) + t k := by
      funext k
      simpa only [Homeomorph.apply_symm_apply] using ht (planeCoordinates.symm x) k
    change planeCoordinates (motion (planeCoordinates.symm x)) ∈ Q at h₂
    simpa only [heq] using h₂
  · intro hy
    have h₁ : planeCoordinates.symm y ∈ planeCoordinates ⁻¹' Q := by simpa using hy
    rw [← hmotion] at h₁
    obtain ⟨x, hx, heq⟩ := h₁
    refine ⟨planeCoordinates x, hx, ?_⟩
    funext k
    change (∑ j, A k j * planeCoordinates x j) + t k = y k
    rw [← ht x k, heq, Homeomorph.apply_symm_apply]

def triangleUV : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

def triangleMap (a b c : Coordinates) (z : ℝ × ℝ) : Coordinates :=
  fun k => a k + (b k - a k) * z.1 + (c k - a k) * z.2

noncomputable def triangleInverse (a b c x : Coordinates) : ℝ × ℝ :=
  (doubledSignedArea a x c / doubledSignedArea a b c,
    doubledSignedArea a b x / doubledSignedArea a b c)

theorem triangleMap_continuous (a b c : Coordinates) : Continuous (triangleMap a b c) := by
  apply continuous_pi
  intro k
  unfold triangleMap
  fun_prop

theorem doubledSignedArea_continuous {X : Type*} [TopologicalSpace X]
    (a b c : X → Coordinates) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous (fun x => doubledSignedArea (a x) (b x) (c x)) := by
  unfold doubledSignedArea
  fun_prop

theorem triangleInverse_continuous {X : Type*} [TopologicalSpace X]
    (a b c x : X → Coordinates) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hx : Continuous x)
    (hd : ∀ z, doubledSignedArea (a z) (b z) (c z) ≠ 0) :
    Continuous (fun z => triangleInverse (a z) (b z) (c z) (x z)) := by
  exact ((doubledSignedArea_continuous a x c ha hx hc).div
    (doubledSignedArea_continuous a b c ha hb hc) hd).prodMk
    ((doubledSignedArea_continuous a b x ha hb hx).div
      (doubledSignedArea_continuous a b c ha hb hc) hd)

noncomputable def triangleHomeomorph (a b c : Coordinates)
    (hd : doubledSignedArea a b c ≠ 0) : (ℝ × ℝ) ≃ₜ Coordinates where
  toFun := triangleMap a b c
  invFun := triangleInverse a b c
  left_inv := by
    intro z
    apply Prod.ext
    all_goals
      dsimp [triangleInverse, triangleMap]
      field_simp [hd]
      simp only [doubledSignedArea, triangleMap]
      ring
  right_inv := by
    intro x
    funext k
    fin_cases k <;> dsimp [triangleMap, triangleInverse]
    all_goals
      field_simp [hd]
      simp only [doubledSignedArea]
      ring
  continuous_toFun := triangleMap_continuous a b c
  continuous_invFun := triangleInverse_continuous _ _ _ _
    continuous_const continuous_const continuous_const continuous_id (fun _ => hd)

theorem interior_triangleUV :
    interior triangleUV = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1} := by
  let sumChart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z => (z.1 + z.2, z.2)
      invFun := fun z => (z.1 - z.2, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right z.1 z.2) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel z.1 z.2) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hopen : IsOpenMap (fun z : ℝ × ℝ => z.1 + z.2) :=
    isOpenMap_fst.comp sumChart.isOpenMap
  have hUV : triangleUV = ((Prod.fst ⁻¹' Ici 0 ∩ Prod.snd ⁻¹' Ici 0) ∩
      (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iic 1) := by
    ext z
    simp [triangleUV, and_assoc]
  rw [hUV, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← hopen.preimage_interior_eq_interior_preimage (by fun_prop),
    interior_Ici, interior_Iic]
  ext z
  simp [and_assoc]

theorem faceHull_eq_triangle {m : ℕ} (p : Fin m → Coordinates)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    FaceHull p {i, j, k} = triangleMap (p i) (p j) (p k) '' triangleUV := by
  classical
  have sum3 (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0) :
      ∑ l, w l = w i + w j + w k := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => hw l hl)]
    simp [hij, hik, hjk, add_assoc]
  have sum3mul (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0)
      (u : Fin 2) :
      ∑ l, w l * p l u = w i * p i u + w j * p j u + w k * p k u :=
    sum3 _ (fun l hl => by simp [hw l hl])
  ext x
  constructor
  · rintro ⟨w, hn, hz, hs, he⟩
    rw [sum3 w hz] at hs
    refine ⟨(w j, w k), ⟨hn j, hn k, by linarith [hn i]⟩, ?_⟩
    funext u
    rw [he u, sum3mul w hz u]
    have hi : w i = 1 - w j - w k := by linarith
    rw [hi]
    dsimp [triangleMap]
    ring
  · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    let w : Fin m → ℝ := fun l => if l = i then 1 - u - v else if l = j then u else
      if l = k then v else 0
    have hw (l : Fin m) (hl : l ∉ ({i, j, k} : Finset (Fin m))) : w l = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [w, hl.1, hl.2.1, hl.2.2]
    have hi : w i = 1 - u - v := by simp [w]
    have hj : w j = u := by simp [w, Ne.symm hij]
    have hk : w k = v := by simp [w, Ne.symm hik, Ne.symm hjk]
    refine ⟨w, ?_, hw, ?_, ?_⟩
    · intro l
      dsimp [w]
      split_ifs
      · change u + v ≤ 1 at huv
        linarith
      · exact hu
      · exact hv
      · rfl
    · rw [sum3 w hw, hi, hj, hk]
      ring
    · intro l
      rw [sum3mul w hw l, hi, hj, hk]
      dsimp [triangleMap]
      ring

theorem isOpen_mem_interior_triangle {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) {i j k : Fin m}
    (hd : ∀ z, doubledSignedArea (p z i) (p z j) (p z k) ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsOpen {z : X | x z ∈ interior (FaceHull (p z) {i, j, k})} := by
  have hpost (z : X) :
      x z ∈ interior (FaceHull (p z) {i, j, k}) ↔
      triangleInverse (p z i) (p z j) (p z k) (x z) ∈ interior triangleUV := by
    rw [faceHull_eq_triangle _ hij hik hjk]
    let e := triangleHomeomorph (p z i) (p z j) (p z k) (hd z)
    change x z ∈ interior (e '' triangleUV) ↔ e.symm (x z) ∈ interior triangleUV
    rw [← e.image_interior, ← Homeomorph.preimage_symm]
    rfl
  have heq : {z : X | x z ∈ interior (FaceHull (p z) {i, j, k})} =
      (fun z => triangleInverse (p z i) (p z j) (p z k) (x z)) ⁻¹' interior triangleUV := by
    ext z
    exact hpost z
  rw [heq]
  exact isOpen_interior.preimage (triangleInverse_continuous _ _ _ _
    ((continuous_apply i).comp hp) ((continuous_apply j).comp hp)
    ((continuous_apply k).comp hp) hx hd)

theorem isOpen_mem_interior_triangle_local {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsOpen {z : X | doubledSignedArea (p z i) (p z j) (p z k) ≠ 0 ∧
      x z ∈ interior (FaceHull (p z) {i, j, k})} := by
  let V : Set X := {z | doubledSignedArea (p z i) (p z j) (p z k) ≠ 0}
  have hV : IsOpen V := (isClosed_eq (doubledSignedArea_continuous _ _ _
    ((continuous_apply i).comp hp) ((continuous_apply j).comp hp) ((continuous_apply k).comp hp))
    continuous_const).isOpen_compl
  have ho := isOpen_mem_interior_triangle (p ∘ (Subtype.val : V → X)) (x ∘ Subtype.val)
    (hp.comp continuous_subtype_val) (hx.comp continuous_subtype_val)
    (fun z => z.property) hij hik hjk
  convert hV.isOpenMap_subtype_val _ ho using 1
  ext z
  constructor
  · rintro ⟨hd, hm⟩
    exact ⟨⟨z, hd⟩, hm, rfl⟩
  · rintro ⟨⟨z, hd⟩, hm, rfl⟩
    exact ⟨hd, hm⟩

theorem isClosed_faceHull {m : ℕ} (p : Fin m → Coordinates) (f : Finset (Fin m)) :
    IsClosed (FaceHull p f) :=
  isClosed_mem_faceHull (fun _ => p) id continuous_const continuous_id f

theorem exists_in_face_interiors {mesh mesh' : Mesh}
    (p : Fin mesh.vertexCount → Coordinates) (q : Fin mesh'.vertexCount → Coordinates)
    (h : ¬ Disjoint (interior (MeshRegion mesh p)) (interior (MeshRegion mesh' q))) :
    ∃ f ∈ mesh.faces, ∃ g ∈ mesh'.faces, ∃ x : Coordinates,
      x ∈ interior (FaceHull p f) ∧ x ∈ interior (FaceHull q g) := by
  have hd (m : Mesh) (v : Fin m.vertexCount → Coordinates) :
      Dense (⋂ f ∈ m.faces, (frontier (FaceHull v f))ᶜ) := by
    exact dense_biInter_of_isOpen (S := (↑m.faces : Set (Finset (Fin m.vertexCount))))
      (fun _ _ => isClosed_frontier.isOpen_compl) m.faces.finite_toSet.countable
      (fun f _ => interior_eq_empty_iff_dense_compl.mp (interior_frontier (isClosed_faceHull v f)))
  let O := interior (MeshRegion mesh p) ∩ interior (MeshRegion mesh' q)
  have hopen : IsOpen O := isOpen_interior.inter isOpen_interior
  have hnonempty : O.Nonempty := not_disjoint_iff_nonempty_inter.mp h
  have hd' := (hd mesh p).inter_of_isOpen_left (hd mesh' q)
    (isOpen_biInter_finset fun _ _ => isClosed_frontier.isOpen_compl)
  obtain ⟨x, ⟨hxp, hxq⟩, ⟨hp', hq'⟩⟩ := hd'.inter_open_nonempty O hopen hnonempty
  have hxpi := interior_subset hxp
  have hxqi := interior_subset hxq
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxpi
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hxqi
  refine ⟨f, hf, g, hg, x, ?_, ?_⟩
  · have hn := mem_iInter₂.mp hp' f hf
    exact (by
      by_contra hn'
      exact hn ⟨subset_closure hxf, hn'⟩)
  · have hn := mem_iInter₂.mp hq' g hg
    exact (by
      by_contra hn'
      exact hn ⟨subset_closure hxg, hn'⟩)

theorem isClosed_disjoint_meshRegion {X : Type*} [TopologicalSpace X] {mesh mesh' : Mesh}
    (p : X → Fin mesh.vertexCount → Coordinates) (q : X → Fin mesh'.vertexCount → Coordinates)
    (hp : Continuous p) (hq : Continuous q)
    (hmesh : ∀ z, ∀ f ∈ mesh.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (p z i) (p z j) (p z k) ≠ 0)
    (hmesh' : ∀ z, ∀ f ∈ mesh'.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (q z i) (q z j) (q z k) ≠ 0) :
    IsClosed {z : X | Disjoint (interior (MeshRegion mesh (p z)))
      (interior (MeshRegion mesh' (q z)))} := by
  classical
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨f, hf, g, hg, x, hxf, hxg⟩ := exists_in_face_interiors (p z) (q z) hz
  obtain ⟨i, j, k, rfl, hdet⟩ := hmesh z f hf
  obtain ⟨i', j', k', rfl, hdet'⟩ := hmesh' z g hg
  have distinct {a b c : Coordinates} (hd : doubledSignedArea a b c ≠ 0) :
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨fun h => hd ?_, fun h => hd ?_, fun h => hd ?_⟩
    all_goals
      subst_vars
      simp [doubledSignedArea] <;> ring
  obtain ⟨hij, hik, hjk⟩ := distinct hdet
  obtain ⟨hij', hik', hjk'⟩ := distinct hdet'
  have O₁ := isOpen_mem_interior_triangle_local p (fun _ => x) hp continuous_const
    (fun h => hij (congrArg (p z) h)) (fun h => hik (congrArg (p z) h))
    (fun h => hjk (congrArg (p z) h))
  have O₂ := isOpen_mem_interior_triangle_local q (fun _ => x) hq continuous_const
    (fun h => hij' (congrArg (q z) h)) (fun h => hik' (congrArg (q z) h))
    (fun h => hjk' (congrArg (q z) h))
  refine Filter.mem_of_superset ((O₁.inter O₂).mem_nhds ⟨⟨hdet, hxf⟩, ⟨hdet', hxg⟩⟩) ?_
  rintro w ⟨⟨_, hw⟩, ⟨_, hw'⟩⟩
  apply not_disjoint_iff_nonempty_inter.mpr
  have hsub : FaceHull (p w) {i, j, k} ⊆ MeshRegion mesh (p w) :=
    fun a ha => mem_iUnion₂.mpr ⟨_, hf, ha⟩
  have hsub' : FaceHull (q w) {i', j', k'} ⊆ MeshRegion mesh' (q w) :=
    fun a ha => mem_iUnion₂.mpr ⟨_, hg, ha⟩
  exact ⟨x, interior_mono hsub hw, interior_mono hsub' hw'⟩

theorem orthogonal_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsOrthogonalMatrix A) :
    A.det ≠ 0 := by
  have h := congrArg Matrix.det (orthogonal_transpose_mul A hA)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  intro hz
  simp [hz] at h

def placePoint (A : Matrix (Fin 2) (Fin 2) ℝ) (t x : Coordinates) : Coordinates :=
  fun k => (∑ j, A k j * x j) + t k

theorem placePoint_continuous {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin 2) (Fin 2) ℝ) (t x : X → Coordinates)
    (hA : Continuous A) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun z => placePoint (A z) (t z) (x z)) := by
  apply continuous_pi
  intro k
  exact (continuous_finsetSum _ fun j _ =>
    ((continuous_apply_apply k j).comp hA).mul ((continuous_apply j).comp hx)).add
    ((continuous_apply k).comp ht)

theorem doubledSignedArea_placePoint (A : Matrix (Fin 2) (Fin 2) ℝ)
    (t a b c : Coordinates) :
    doubledSignedArea (placePoint A t a) (placePoint A t b) (placePoint A t c) =
      A.det * doubledSignedArea a b c := by
  simp [doubledSignedArea, placePoint, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem placed_mesh_faces {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (h : MeshEmbedding mesh p) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) :
    ∀ f ∈ mesh.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (placePoint A t (p i)) (placePoint A t (p j))
        (placePoint A t (p k)) ≠ 0 := by
  intro f hf
  obtain ⟨i, j, k, hijk, hd⟩ := h.2.1 f hf
  refine ⟨i, j, k, hijk, ?_⟩
  rw [doubledSignedArea_placePoint]
  exact mul_ne_zero (orthogonal_det_ne_zero A hA) hd

theorem translation_close {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    {B : ℝ} (hB : 0 ≤ B) (hverts : ∀ i, SquaredDistance (p i) 0 ≤ B ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsOrthogonalMatrix A) {t x : Coordinates}
    (h : x ∈ AffineCopy A t (MeshRegion mesh p)) (k : Fin 2) : |x k - t k| ≤ B := by
  rw [image_meshRegion] at h
  obtain ⟨f, _, hxf⟩ := mem_iUnion₂.mp h
  obtain ⟨w, hn, _, hs, hx⟩ := hxf
  have hvertex (i : Fin mesh.vertexCount) : |∑ j, A k j * p i j| ≤ B := by
    have hu := Finset.single_le_sum (f := fun l => (∑ j, A l j * p i j) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    rw [affine_norm_sq A hA] at hu
    have hv := hverts i
    simp only [SquaredDistance, Pi.zero_apply, sub_zero] at hv
    have habs : 0 ≤ |∑ j, A k j * p i j| := abs_nonneg _
    have hsquare := sq_abs (∑ j, A k j * p i j)
    nlinarith
  have heq : x k - t k = ∑ i, w i * ∑ j, A k j * p i j := by
    rw [hx k]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, add_sub_cancel_right]
  rw [heq]
  calc
    _ ≤ ∑ i, |w i * ∑ j, A k j * p i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (hvertex i) (hn i)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

abbrev Orthogonal2 := {A : Matrix (Fin 2) (Fin 2) ℝ // IsOrthogonalMatrix A}

abbrev Placement (n : ℕ) := Fin n × (Orthogonal2 × Coordinates)

theorem isCompact_orthogonal :
    IsCompact {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} := by
  let B : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {A | ∀ i j, A i j ∈ Icc (-1 : ℝ) 1}
  have hc : IsCompact B := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
    isCompact_Icc
  apply hc.of_isClosed_subset
  · have eqO : {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} =
        ⋂ i, ⋂ j, {A | (∑ k, A k i * A k j) = if i = j then 1 else 0} := by
      ext A
      simp [IsOrthogonalMatrix]
    rw [eqO]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun k _ =>
        (continuous_apply_apply k i).mul (continuous_apply_apply k j)) continuous_const
  · intro A hA i j
    exact abs_le.mp (orthogonal_entry_bound A hA i j)

instance : CompactSpace Orthogonal2 := isCompact_iff_compactSpace.mp isCompact_orthogonal

def placementRegion {n : ℕ} {code : PatchCode n} (p : Parameters code)
    (d : Placement n) : Set Coordinates :=
  AffineCopy d.2.1.val d.2.2 (MeshRegion (code.mesh d.1) (p d.1))

theorem isClosed_by_finite_label {X L : Type*} [TopologicalSpace X] [TopologicalSpace L]
    [T1Space L] [Finite L] (label : X → L) (hl : Continuous label)
    (U : L → Set X) (hU : ∀ l, IsClosed (U l)) :
    IsClosed {z : X | z ∈ U (label z)} := by
  have heq : {z : X | z ∈ U (label z)} = ⋃ l, ({z | label z = l} ∩ U l) := by
    ext z
    simp
  rw [heq]
  exact isClosed_iUnion_of_finite fun l => (isClosed_eq hl continuous_const).inter (hU l)

theorem isClosed_placement_cover {n : ℕ} {code : PatchCode n}
    (x : Coordinates) :
    IsClosed {z : Parameters code × Placement n | x ∈ placementRegion z.1 z.2} := by
  let U (v : Fin n) : Set (Parameters code × Placement n) := {z |
    x ∈ AffineCopy z.2.2.1.val z.2.2.2 (MeshRegion (code.mesh v) (z.1 v))}
  apply isClosed_by_finite_label (fun z => z.2.1) continuous_snd.fst U
  intro v
  have heq : U v = {z | x ∈ MeshRegion (code.mesh v)
      (fun i => placePoint z.2.2.1.val z.2.2.2 (z.1 v i))} := by
    ext z
    change x ∈ AffineCopy _ _ _ ↔ _
    rw [image_meshRegion]
    rfl
  rw [heq]
  refine isClosed_mem_meshRegion _ _ (continuous_pi fun i => ?_) continuous_const
  exact placePoint_continuous _ _ _ (continuous_subtype_val.comp continuous_snd.snd.fst)
    continuous_snd.snd.snd ((continuous_apply i).comp ((continuous_apply v).comp continuous_fst))

theorem isClosed_placement_disjoint {n : ℕ} {code : PatchCode n} {X : Type*}
    [TopologicalSpace X] (p : X → Parameters code) (hp : Continuous p)
    (hmesh : ∀ z v, MeshEmbedding (code.mesh v) (p z v))
    (d e : X → Placement n) (hd : Continuous d) (he : Continuous e) :
    IsClosed {z | Disjoint (interior (placementRegion (p z) (d z)))
      (interior (placementRegion (p z) (e z)))} := by
  let U (v w : Fin n) : Set X := {z | Disjoint
    (interior (AffineCopy (d z).2.1.val (d z).2.2 (MeshRegion (code.mesh v) (p z v))))
    (interior (AffineCopy (e z).2.1.val (e z).2.2 (MeshRegion (code.mesh w) (p z w))))}
  apply isClosed_by_finite_label (fun z => ((d z).1, (e z).1)) (hd.fst.prodMk he.fst)
    (fun vw => U vw.1 vw.2)
  rintro ⟨v, w⟩
  have heq : U v w = {z | Disjoint
      (interior (MeshRegion (code.mesh v) (fun i => placePoint (d z).2.1.val (d z).2.2 (p z v i))))
      (interior (MeshRegion (code.mesh w) (fun i => placePoint (e z).2.1.val (e z).2.2 (p z w i))))} := by
    ext z
    change Disjoint
      (interior (AffineCopy (d z).2.1.val (d z).2.2 (MeshRegion (code.mesh v) (p z v))))
      (interior (AffineCopy (e z).2.1.val (e z).2.2 (MeshRegion (code.mesh w) (p z w)))) ↔ _
    rw [image_meshRegion, image_meshRegion]
    rfl
  rw [heq]
  refine isClosed_disjoint_meshRegion _ _ (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    (fun z => placed_mesh_faces (hmesh z v) _ (d z).2.1.property _) (fun z =>
      placed_mesh_faces (hmesh z w) _ (e z).2.1.property _)
  · exact placePoint_continuous _ _ _ (continuous_subtype_val.comp hd.snd.fst)
      hd.snd.snd ((continuous_apply i).comp ((continuous_apply v).comp hp))
  · exact placePoint_continuous _ _ _ (continuous_subtype_val.comp he.snd.fst)
      he.snd.snd ((continuous_apply i).comp ((continuous_apply w).comp hp))

theorem patch_select {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} {r : ℕ} (h : HasPatch code p S r) :
    ∃ d : {x : Coordinates // ∀ k, |x k| ≤ (r : ℝ)} → Placement n,
      (∀ x, (d x).1 ∈ S ∧ x.val ∈ placementRegion p (d x)) ∧
      ∀ x y, d x = d y ∨
        Disjoint (interior (placementRegion p (d x))) (interior (placementRegion p (d y))) := by
  classical
  obtain ⟨m, kind, A, t, _, hkind, hd, hc⟩ := h
  let pick (x : {x : Coordinates // ∀ k, |x k| ≤ (r : ℝ)}) := (hc x.val x.property).choose
  let d x : Placement n := (kind (pick x), ⟨A (pick x), (hkind (pick x)).2.1⟩, t (pick x))
  refine ⟨d, fun x => ⟨(hkind (pick x)).1, (hc x.val x.property).choose_spec⟩, ?_⟩
  intro x y
  by_cases hxy : pick x = pick y
  · left
    simp only [d, hxy]
  · right
    simpa only [coordinateInterior_eq, d, placementRegion] using hd (pick x) (pick y) hxy

theorem tiles_of_placements {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (d : Coordinates → Placement n)
    (hs : ∀ x, (d x).1 ∈ S) (hx : ∀ x, x ∈ placementRegion p (d x))
    (hd : ∀ x y, d x = d y ∨
      Disjoint (interior (placementRegion p (d x))) (interior (placementRegion p (d y)))) :
    Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S := by
  let Q (x : Coordinates) : Set Plane := planeCoordinates ⁻¹' placementRegion p (d x)
  refine ⟨range Q, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion₂.mpr ⟨Q (planeCoordinates x), mem_range_self _, hx (planeCoordinates x)⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rcases hd x y with heq | hd'
    · exact False.elim (hxy (congrArg (fun a => planeCoordinates ⁻¹' placementRegion p a) heq))
    · dsimp [Q]
      rw [← planeCoordinates.preimage_interior, ← planeCoordinates.preimage_interior]
      exact hd'.preimage planeCoordinates
  · rintro _ ⟨x, rfl⟩
    refine ⟨(d x).1, hs x, polygonCongruent_of_affineCongruent ?_⟩
    exact ⟨(d x).2.1.val, (d x).2.2, (d x).2.1.property, rfl⟩

theorem simultaneous_tilings {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (K : Set (Parameters code))
    (hK : IsCompact K) (hmesh : ∀ p ∈ K, ∀ v, MeshEmbedding (code.mesh v) (p v))
    (hverts : ∀ p ∈ K, ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (hpatch : ∀ r : ℕ, 0 < r → ∃ p ∈ K, ∀ E ∈ edges, HasPatch code p E r) :
    ∃ p ∈ K, ∀ E ∈ edges,
      Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) E := by
  classical
  let I := {E : Finset (Fin n) // E ∈ edges} × Coordinates
  let B : ℝ := code.radiusBound
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let F (i : I) : Set (Placement n) := {v | v ∈ i.1.val} ×ˢ
    (univ ×ˢ {t | ∀ k, t k ∈ Icc (i.2 k - B) (i.2 k + B)})
  have hF (i : I) : IsCompact (F i) :=
    (Set.toFinite _).isCompact.prod (isCompact_univ.prod
      (isCompact_pi_infinite fun _ => isCompact_Icc))
  have hFn (i : I) : (F i).Nonempty := by
    obtain ⟨p, _, hp⟩ := hpatch 1 (by decide)
    obtain ⟨d, hd, _⟩ := patch_select (hp i.1.val i.1.property)
    let zero : {x : Coordinates // ∀ k, |x k| ≤ ((1 : ℕ) : ℝ)} :=
      ⟨0, by simp⟩
    refine ⟨((d zero).1, (d zero).2.1, i.2), (hd zero).1, mem_univ _, ?_⟩
    intro k
    exact ⟨sub_le_self _ hB, le_add_of_nonneg_right hB⟩
  let R (i j : I) : Set (K × Placement n × Placement n) := {z |
    i.2 ∈ placementRegion z.1.val z.2.1 ∧ j.2 ∈ placementRegion z.1.val z.2.2 ∧
    (i.1 = j.1 → z.2.1 = z.2.2 ∨
      Disjoint (interior (placementRegion z.1.val z.2.1))
        (interior (placementRegion z.1.val z.2.2)))}
  have hR (i j : I) : IsClosed (R i j) := by
    let T := K × Placement n × Placement n
    have hc₁ : IsClosed {z : T | i.2 ∈ placementRegion z.1.val z.2.1} :=
      (isClosed_placement_cover (code := code) i.2).preimage
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
    have hc₂ : IsClosed {z : T | j.2 ∈ placementRegion z.1.val z.2.2} :=
      (isClosed_placement_cover (code := code) j.2).preimage
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
    have hcomp : IsClosed {z : T | z.2.1 = z.2.2 ∨
        Disjoint (interior (placementRegion z.1.val z.2.1))
          (interior (placementRegion z.1.val z.2.2))} :=
      (isClosed_eq continuous_snd.fst continuous_snd.snd).union
        (isClosed_placement_disjoint (fun z : T => z.1.val)
          (continuous_subtype_val.comp continuous_fst)
          (fun z v => hmesh z.1.val z.1.property v)
          (fun z => z.2.1) (fun z => z.2.2) continuous_snd.fst continuous_snd.snd)
    by_cases h : i.1 = j.1
    · convert hc₁.inter (hc₂.inter hcomp) using 1
      ext z
      simp only [R, Set.mem_inter_iff]
      dsimp
      simp [h]
      rfl
    · convert hc₁.inter hc₂ using 1
      ext z
      simp only [R, Set.mem_inter_iff]
      dsimp
      simp [h]
      rfl
  have hfin (J : Finset I) : ∃ p ∈ (univ : Set K), ∃ d : I → Placement n,
      (∀ i ∈ J, d i ∈ F i) ∧ ∀ i ∈ J, ∀ j ∈ J, (p, d i, d j) ∈ R i j := by
    let b (i : I) := max ⌈|i.2 0|⌉₊ ⌈|i.2 1|⌉₊
    let r := J.sup b + 1
    have hpoint (i : I) (hi : i ∈ J) (k : Fin 2) : |i.2 k| ≤ (r : ℝ) := by
      have hb : b i ≤ r := (Finset.le_sup (f := b) hi).trans (Nat.le_succ _)
      have hk : ⌈|i.2 k|⌉₊ ≤ b i := by
        fin_cases k
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hk.trans hb))
    obtain ⟨p, hp, hall⟩ := hpatch r (Nat.succ_pos _)
    have chooseOn (E : {E : Finset (Fin n) // E ∈ edges}) :=
      patch_select (hall E.val E.property)
    choose d hcov hpairs using chooseOn
    let e (i : I) : Placement n :=
      if hi : i ∈ J then d i.1 ⟨i.2, hpoint i hi⟩ else (hFn i).choose
    have he (i : I) (hi : i ∈ J) : e i = d i.1 ⟨i.2, hpoint i hi⟩ := dif_pos hi
    have hcov' (i : I) (hi : i ∈ J) : (e i).1 ∈ i.1.val ∧ i.2 ∈ placementRegion p (e i) := by
      rw [he i hi]
      exact hcov i.1 ⟨i.2, hpoint i hi⟩
    refine ⟨⟨p, hp⟩, mem_univ _, e, ?_, ?_⟩
    · intro i hi
      have hv := hcov' i hi
      refine ⟨hv.1, mem_univ _, fun k => ?_⟩
      have ht := translation_close hB (hverts p hp (e i).1) (e i).2.1.property hv.2 k
      exact ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp ht).1]⟩
    · intro i hi j hj
      refine ⟨(hcov' i hi).2, (hcov' j hj).2, ?_⟩
      intro hij
      rw [he i hi, he j hj]
      exact hij ▸ hpairs i.1 ⟨i.2, hpoint i hi⟩ ⟨j.2, hpoint j hj⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨p, _, d, hm, hr⟩ := compact_assignment (univ : Set K) F R
    isCompact_univ hF hFn hR hfin
  refine ⟨p.val, p.property, fun E hE => ?_⟩
  let e : {E : Finset (Fin n) // E ∈ edges} := ⟨E, hE⟩
  exact tiles_of_placements (fun x => d (e, x))
    (fun x => (hm (e, x)).1) (fun x => (hr (e, x) (e, x)).1)
    (fun x y => (hr (e, x) (e, y)).2.2 rfl)

theorem goodCode_has_common_tilings {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code)
    (hpatch : ∀ r : ℕ, 0 < r → ∃ p, InBox code p ∧ ∀ E ∈ edges, HasPatch code p E r) :
    ∃ p, InBox code p ∧ ∀ E ∈ edges,
      Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) E := by
  obtain ⟨_, _, _, _, _, hp⟩ := hg
  exact simultaneous_tilings code edges _ (isCompact_box code)
    (fun p hb => (hp p hb).1) (fun p hb => (hp p hb).2.1) hpatch

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/mo-100554.lean#L956-L1196 (via LTS Wiki)
theorem isClosed_hasPatch {n : ℕ} (code : PatchCode n) {X : Type*} [TopologicalSpace X]
    (p : X → Parameters code) (hp : Continuous p)
    (hmesh : ∀ z v, MeshEmbedding (code.mesh v) (p z v))
    (harea : 0 < (code.minArea : ℝ)) (S : Finset (Fin n)) (r : ℕ) :
    IsClosed {z | HasPatch code (p z) S r} := by
  classical
  let L : ℝ := (r : ℝ) + (code.radiusBound : ℝ)
  let C : ℝ := 4 * ((r : ℝ) + 2 * (code.radiusBound : ℝ)) ^ 2
  let D : Set (Placement n) := {v | v ∈ S} ×ˢ
    (univ ×ˢ {t | ∀ k, t k ∈ Icc (-L) L})
  have hD : IsCompact D := (Set.toFinite _).isCompact.prod (isCompact_univ.prod
    (isCompact_pi_infinite fun _ => isCompact_Icc))
  let mMax := ⌈C / (code.minArea : ℝ)⌉₊
  let W (m : ℕ) : Set (X × (Fin m → D)) := {z |
    (∀ i j, i ≠ j → Disjoint (interior (placementRegion (p z.1) (z.2 i).val))
      (interior (placementRegion (p z.1) (z.2 j).val))) ∧
    ∀ x : Coordinates, (∀ k, |x k| ≤ (r : ℝ)) → ∃ i, x ∈ placementRegion (p z.1) (z.2 i).val}
  have hw (m : ℕ) : IsClosed (W m) := by
    let T := X × (Fin m → D)
    let d (i : Fin m) (z : T) : Placement n := (z.2 i).val
    have hd (i : Fin m) : Continuous (d i) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    let P (i j : Fin m) : Set T := {z | Disjoint (interior (placementRegion (p z.1) (d i z)))
      (interior (placementRegion (p z.1) (d j z)))}
    let Q (x : Coordinates) (i : Fin m) : Set T := {z | x ∈ placementRegion (p z.1) (d i z)}
    have hP (i j : Fin m) : IsClosed (P i j) :=
      isClosed_placement_disjoint (p ∘ Prod.fst) (hp.comp continuous_fst)
        (fun z v => hmesh z.1 v) (d i) (d j) (hd i) (hd j)
    have hQ (x : Coordinates) (i : Fin m) : IsClosed (Q x i) :=
      (isClosed_placement_cover (code := code) x).preimage ((hp.comp continuous_fst).prodMk (hd i))
    have hW : W m =
        (⋂ i, ⋂ j, ⋂ _ : i ≠ j, P i j) ∩ ⋂ x, ⋂ _ : ∀ k, |x k| ≤ (r : ℝ), ⋃ i, Q x i := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      rfl
    rw [hW]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => hP i j).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i => hQ x i)
  let Allowed := {m : Fin (mMax + 1) // (m.val : ℝ) * (code.minArea : ℝ) ≤ C}
  let U (m : Allowed) : Set X := Prod.fst '' W m.val.val
  have hU (m : Allowed) : IsClosed (U m) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp hD
    exact isClosedMap_fst_of_compactSpace _ (hw m.val.val)
  have heq : {z | HasPatch code (p z) S r} = ⋃ m, U m := by
    ext z
    constructor
    · rintro ⟨m, kind, A, t, hcount, hkind, hdis, hcov⟩
      have hm : m ≤ mMax := Nat.cast_le.mp
        (((le_div_iff₀ harea).mpr hcount).trans (Nat.le_ceil _))
      let a : Allowed := ⟨⟨m, by omega⟩, hcount⟩
      let d (i : Fin m) : D :=
        ⟨(kind i, ⟨A i, (hkind i).2.1⟩, t i), (hkind i).1, mem_univ _,
          fun k => abs_le.mp ((hkind i).2.2 k)⟩
      refine mem_iUnion.mpr ⟨a, (z, d), ⟨?_, ?_⟩, rfl⟩
      · intro i j hij
        simpa only [placementRegion, d, coordinateInterior_eq] using hdis i j hij
      · exact hcov
    · intro hz
      obtain ⟨m, ⟨y, d⟩, ⟨hdis, hcov⟩, rfl⟩ := mem_iUnion.mp hz
      refine ⟨m.val.val, (fun i => (d i).val.1), (fun i => (d i).val.2.1.val),
        (fun i => (d i).val.2.2), m.property, ?_, ?_, hcov⟩
      · intro i
        exact ⟨(d i).property.1, (d i).val.2.1.property,
          fun k => abs_le.mpr ((d i).property.2.2 k)⟩
      · simpa only [coordinateInterior_eq, placementRegion] using hdis
  rw [heq]
  exact isClosed_iUnion_of_finite hU

open MeasureTheory

theorem volume_square (R : ℝ) (hR : 0 ≤ R) :
    volume {x : Coordinates | ∀ k, |x k| ≤ R} = ENNReal.ofReal (4 * R ^ 2) := by
  have heq : {x : Coordinates | ∀ k, |x k| ≤ R} = Icc (fun _ => -R) (fun _ => R) := by
    ext x
    exact ⟨fun h => ⟨fun k => (abs_le.mp (h k)).1, fun k => (abs_le.mp (h k)).2⟩,
      fun h k => abs_le.mpr ⟨h.1 k, h.2 k⟩⟩
  rw [heq, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem packing_bound {T : Set (Set Coordinates)} (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (harea : ∀ Q ∈ T, ENNReal.ofReal a ≤ volume (interior Q))
    (hsub : ∀ Q ∈ T, Q ⊆ {x : Coordinates | ∀ k, |x k| ≤ R})
    (hdis : T.Pairwise fun Q P => Disjoint (interior Q) (interior P)) :
    ∃ hT : T.Finite, (hT.toFinset.card : ℝ) * a ≤ 4 * R ^ 2 := by
  classical
  have hcard (s : Finset (Set Coordinates)) (hs : (s : Set (Set Coordinates)) ⊆ T) :
      (s.card : ℝ) * a ≤ 4 * R ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    calc
      ENNReal.ofReal ((s.card : ℝ) * a) = ∑ Q ∈ s, ENNReal.ofReal a := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Finset.sum_const,
          nsmul_eq_mul]
      _ ≤ ∑ Q ∈ s, volume (interior Q) := Finset.sum_le_sum fun Q hQ => harea Q (hs hQ)
      _ = volume (⋃ Q ∈ s, interior Q) := (measure_biUnion_finset
        (fun _ hQ _ hP hne => hdis (hs hQ) (hs hP) hne)
        (fun _ _ => isOpen_interior.measurableSet)).symm
      _ ≤ volume {x : Coordinates | ∀ k, |x k| ≤ R} := measure_mono (by
        intro x hx
        obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp hx
        exact hsub Q (hs hQ) (interior_subset hxQ))
      _ = _ := volume_square R hR
  have hT : T.Finite := by
    by_contra ht
    let N := ⌈4 * R ^ 2 / a⌉₊
    obtain ⟨s, hs, hcardS⟩ := (show T.Infinite from ht).exists_subset_card_eq (N + 1)
    have h := (le_div_iff₀ ha).mpr (hcard s hs)
    rw [hcardS] at h
    have hc := Nat.le_ceil (4 * R ^ 2 / a)
    push_cast at h
    linarith
  exact ⟨hT, hcard hT.toFinset (by simp)⟩

theorem patch_of_cover {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (r : ℕ)
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (T : Set (Set Coordinates))
    (hcover : ∀ x : Coordinates, (∀ k, |x k| ≤ (r : ℝ)) → ∃ Q ∈ T, x ∈ Q)
    (hdis : T.Pairwise fun Q P => Disjoint (interior Q) (interior P))
    (hcopy : ∀ Q ∈ T, ∃ d : Placement n, d.1 ∈ S ∧ placementRegion p d = Q) :
    HasPatch code p S r := by
  classical
  let B : ℝ := code.radiusBound
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let U := {Q ∈ T | ∃ x ∈ Q, ∀ k, |x k| ≤ (r : ℝ)}
  have hcopies (Q : Set Coordinates) (hQ : Q ∈ U) :
      ∃ d : Placement n, d.1 ∈ S ∧ placementRegion p d = Q ∧
        ∀ k, |d.2.2 k| ≤ (r : ℝ) + B := by
    obtain ⟨hQT, x, hxQ, hx⟩ := hQ
    obtain ⟨d, hd, heq⟩ := hcopy Q hQT
    refine ⟨d, hd, heq, fun k => ?_⟩
    rw [← heq] at hxQ
    have hclose := translation_close hB (hverts d.1) d.2.1.property hxQ k
    have hab := abs_add_le (d.2.2 k - x k) (x k)
    rw [sub_add_cancel, abs_sub_comm] at hab
    linarith [hx k]
  have hUarea (Q : Set Coordinates) (hQ : Q ∈ U) :
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior Q) := by
    obtain ⟨d, _, heq, _⟩ := hcopies Q hQ
    rw [← heq]
    exact harea d
  have hUbound (Q : Set Coordinates) (hQ : Q ∈ U) :
      Q ⊆ {x : Coordinates | ∀ k, |x k| ≤ (r : ℝ) + 2 * B} := by
    obtain ⟨d, _, heq, ht⟩ := hcopies Q hQ
    intro x hx k
    rw [← heq] at hx
    have hclose := translation_close hB (hverts d.1) d.2.1.property hx k
    have hab := abs_add_le (x k - d.2.2 k) (d.2.2 k)
    rw [sub_add_cancel] at hab
    linarith [ht k]
  have hUdis : U.Pairwise fun Q P => Disjoint (interior Q) (interior P) :=
    fun _ hQ _ hP hne => hdis hQ.1 hP.1 hne
  obtain ⟨hUfin, hbound⟩ := packing_bound _ _ hpositive
    (by positivity : 0 ≤ (r : ℝ) + 2 * B) hUarea hUbound hUdis
  let s := hUfin.toFinset
  let e := s.equivFin.symm
  have hu (i : Fin s.card) : (e i).val ∈ U := hUfin.mem_toFinset.mp (e i).property
  choose d hd heq ht using (fun i => hcopies (e i).val (hu i))
  refine ⟨s.card, (fun i => (d i).1), (fun i => (d i).2.1.val), (fun i => (d i).2.2),
    hbound, (fun i => ⟨hd i, (d i).2.1.property, ht i⟩), ?_, ?_⟩
  · intro i j hij
    change Disjoint (CoordinateInterior (placementRegion p (d i)))
      (CoordinateInterior (placementRegion p (d j)))
    rw [coordinateInterior_eq, coordinateInterior_eq, heq i, heq j]
    exact hUdis (hu i) (hu j) (fun h => hij (e.injective (Subtype.ext h)))
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hcover x hx
    let q : s := ⟨Q, hUfin.mem_toFinset.mpr ⟨hQ, x, hxQ, hx⟩⟩
    refine ⟨e.symm q, ?_⟩
    change x ∈ placementRegion p (d (e.symm q))
    rw [heq, Equiv.apply_symm_apply]
    exact hxQ

theorem patch_of_tiling {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (r : ℕ)
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (h : Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S) :
    HasPatch code p S r := by
  obtain ⟨T, hcov, hdis, hkind⟩ := h
  let f (Q : Set Plane) : Set Coordinates := planeCoordinates.symm ⁻¹' Q
  apply patch_of_cover r hpositive hverts harea (f '' T)
  · intro x _
    have hx : planeCoordinates.symm x ∈ ⋃ Q ∈ T, Q := by rw [hcov]; trivial
    obtain ⟨Q, hQ, hmem⟩ := mem_iUnion₂.mp hx
    exact ⟨f Q, mem_image_of_mem f hQ, hmem⟩
  · rintro _ ⟨Q, hQ, rfl⟩ _ ⟨P, hP, rfl⟩ hne
    have h' := hdis hQ hP (fun heq => hne (congrArg f heq))
    simpa only [f, ← planeCoordinates.symm.preimage_interior] using h'.preimage planeCoordinates.symm
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨i, hi, hcong⟩ := hkind Q hQ
    have hQeq : planeCoordinates ⁻¹' f Q = Q := by
      ext x
      simp [f]
    rw [← hQeq] at hcong
    obtain ⟨A, t, hA, ht⟩ := affineCongruent_of_polygonCongruent hcong
    exact ⟨(i, ⟨A, hA⟩, t), hi, ht⟩

theorem patch_mono_radius {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} {r R : ℕ}
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (hr : r ≤ R) (h : HasPatch code p S R) : HasPatch code p S r := by
  obtain ⟨m, kind, A, t, _, hk, hd, hc⟩ := h
  let d (i : Fin m) : Placement n := (kind i, ⟨A i, (hk i).2.1⟩, t i)
  let f (i : Fin m) := placementRegion p (d i)
  apply patch_of_cover r hpositive hverts harea (range f)
  · intro x hx
    obtain ⟨i, hi⟩ := hc x (fun k => (hx k).trans (Nat.cast_le.mpr hr))
    exact ⟨f i, mem_range_self i, hi⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    simpa only [placementRegion, d, f, coordinateInterior_eq] using
      hd i j (fun h => hne (congrArg f h))
  · rintro _ ⟨i, rfl⟩
    exact ⟨d i, (hk i).1, rfl⟩

theorem finite_obstruction {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (hmesh : ∀ v, MeshEmbedding (code.mesh v) (p v))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (h : ¬ Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S) :
    ∃ r : ℕ, 0 < r ∧ ¬ HasPatch code p S r := by
  classical
  by_contra! hpatch
  have hex (r : ℕ) (hr : 0 < r) : ∃ q ∈ ({p} : Set (Parameters code)),
      ∀ E ∈ ({S} : Finset (Finset (Fin n))), HasPatch code q E r := by
    refine ⟨p, mem_singleton p, ?_⟩
    intro E hE
    rw [Finset.mem_singleton.mp hE]
    exact hpatch r hr
  obtain ⟨q, hq, ht⟩ := simultaneous_tilings code {S} {p} isCompact_singleton
    (by rintro _ rfl; exact hmesh) (by rintro _ rfl; exact hverts) hex
  have htS := ht S (Finset.mem_singleton_self S)
  rw [mem_singleton_iff.mp hq] at htS
  exact h htS

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e835e266fc82ada5bcbdbb93bc94d1196a792aba/proofs/mo-100554.lean#L1218-L1408 (via LTS Wiki)
theorem standard_triangle_area_lower :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ volume (interior triangleUV) := by
  let U := interior triangleUV
  let D : Set (ℝ × ℝ) := {z | z.1 + z.2 = 1}
  let f (z : ℝ × ℝ) := (1, 1) + -z
  let S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have hf : MeasurePreserving f := (measurePreserving_add_left volume (1, 1)).comp
    (Measure.measurePreserving_neg volume)
  have hD : volume D = 0 := by
    rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null
    · exact (isClosed_eq (by fun_prop) continuous_const : IsClosed D).measurableSet
    · filter_upwards with x
      have hsub : Prod.mk x ⁻¹' D ⊆ {1 - x} := by
        intro y hy
        change x + y = 1 at hy
        exact mem_singleton_iff.mpr (by linarith)
      exact measure_mono_null hsub (measure_singleton _)
  have hS : volume S = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num
  have hcov : S ⊆ (U ∪ f ⁻¹' U) ∪ D := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change 0 < x ∧ x < 1 at hx
    change 0 < y ∧ y < 1 at hy
    rcases lt_trichotomy (x + y) 1 with h | h | h
    · left; left
      simp only [U, interior_triangleUV, mem_ofPred_eq]
      exact ⟨hx.1, hy.1, h⟩
    · right
      exact h
    · left; right
      simp only [mem_preimage, U, interior_triangleUV, mem_ofPred_eq, f, Prod.fst_add,
        Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      exact ⟨by linarith [hx.2], by linarith [hy.2], by linarith⟩
  have hm : (1 : ℝ≥0∞) ≤ volume U + volume U := by
    calc
      1 = volume S := hS.symm
      _ ≤ volume ((U ∪ f ⁻¹' U) ∪ D) := measure_mono hcov
      _ ≤ volume (U ∪ f ⁻¹' U) + volume D := measure_union_le _ _
      _ ≤ volume U + volume U := by
        rw [hD, add_zero]
        exact (measure_union_le _ _).trans_eq (congrArg (volume U + ·)
          (hf.measure_preimage (isOpen_interior : IsOpen (interior triangleUV)).measurableSet.nullMeasurableSet))
  by_cases htop : volume U = ∞
  · simp [htop, U]
  · have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop, htop⟩) hm
    rw [ENNReal.toReal_add htop htop, ENNReal.toReal_one] at H
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem triangle_area_lower (a b c : Coordinates) (hd : doubledSignedArea a b c ≠ 0) :
    ENNReal.ofReal (|doubledSignedArea a b c| / 2) ≤
      volume (triangleMap a b c '' interior triangleUV) := by
  let E : Coordinates ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let U : Set Coordinates := E ⁻¹' interior triangleUV
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  let f (z : Coordinates) := Matrix.toLin' M z + a
  let V := triangleMap a b c '' interior triangleUV
  have hdet : M.det = doubledSignedArea a b c := by
    simp [M, Matrix.det_fin_two, doubledSignedArea, mul_comm]
  have hM : M.det ≠ 0 := hdet ▸ hd
  have hf (z : Coordinates) : f z = triangleMap a b c (E z) := by
    funext k
    fin_cases k <;>
      simp [f, E, M, triangleMap, Matrix.toLin'_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_two] <;> ring
  have hpre : f ⁻¹' V = U := by
    ext z
    have hi := (triangleHomeomorph a b c hd).injective
    change Function.Injective (triangleMap a b c) at hi
    simp only [mem_preimage, V, U, hf, hi.mem_set_image]
  have hmap : Measure.map f volume = ENNReal.ofReal |M.det⁻¹| • (volume : Measure Coordinates) := by
    have hf' : f = (· + a) ∘ Matrix.toLin' M := rfl
    have hlin : Measurable (Matrix.toLin' M) := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
    rw [hf', ← Measure.map_map (by fun_prop) hlin, Real.map_matrix_volume_pi_eq_smul_volume_pi hM,
      Measure.map_smul, map_add_right_eq_self]
  have hvol : ENNReal.ofReal |M.det⁻¹| * volume V = volume U := by
    change (ENNReal.ofReal |M.det⁻¹| • (volume : Measure Coordinates)) V = volume U
    rw [← hmap, Measure.map_apply, hpre]
    · exact ((Matrix.toLin' M).continuous_of_finiteDimensional.add continuous_const).measurable
    · exact ((triangleHomeomorph a b c hd).isOpenMap _ isOpen_interior).measurableSet
  have hunit : ENNReal.ofReal |M.det| * ENNReal.ofReal |M.det⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hM]
    norm_num
  have hV : volume V = ENNReal.ofReal |M.det| * volume U := by
    rw [← hvol, ← mul_assoc, hunit, one_mul]
  have hU : volume U = volume (interior triangleUV) :=
    (volume_preserving_finTwoArrow ℝ).measure_preimage (isOpen_interior : IsOpen (interior triangleUV)).measurableSet.nullMeasurableSet
  rw [show |doubledSignedArea a b c| / 2 = |M.det| * (1 / 2) by rw [hdet]; ring,
    ENNReal.ofReal_mul (abs_nonneg _)]
  rw [hV, hU]
  gcongr
  exact standard_triangle_area_lower

theorem goodCode_area {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (hg : GoodCode code) (hp : InBox code p) (d : Placement n) :
    ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)) := by
  obtain ⟨i, j, k, hf, ha⟩ := (hg.2.2.2.2.2 p hp).2.2.1 d.1
  let q (l : Fin (code.mesh d.1).vertexCount) := placePoint d.2.1.val d.2.2 (p d.1 l)
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  have hA := congrArg Matrix.det (orthogonal_transpose_mul d.2.1.val d.2.1.property)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hA
  have hdet : |d.2.1.val.det| = 1 := by
    nlinarith [sq_abs d.2.1.val.det, abs_nonneg d.2.1.val.det]
  have harea : 2 * (code.minArea : ℝ) ≤ |doubledSignedArea (q i) (q j) (q k)| := by
    dsimp [q]
    rw [doubledSignedArea_placePoint, abs_mul, hdet, one_mul]
    exact ha
  have hd : doubledSignedArea (q i) (q j) (q k) ≠ 0 := by
    intro hz
    simp [hz] at harea
    linarith
  have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
  have hsub : FaceHull q {i, j, k} ⊆ MeshRegion (code.mesh d.1) q :=
    fun x hx => mem_iUnion₂.mpr ⟨_, hf, hx⟩
  unfold placementRegion
  rw [image_meshRegion]
  change _ ≤ volume (interior (MeshRegion (code.mesh d.1) q))
  refine le_trans ?_ (measure_mono (interior_mono hsub))
  rw [faceHull_eq_triangle q hij hik hjk]
  have HH := (triangleHomeomorph (q i) (q j) (q k) hd).image_interior triangleUV
  change triangleMap (q i) (q j) (q k) '' interior triangleUV =
    interior (triangleMap (q i) (q j) (q k) '' triangleUV) at HH
  rw [← HH]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (triangle_area_lower _ _ _ hd)

theorem common_obstruction_radius {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code) (hp : InBox code p)
    (hforbidden : ∀ F, IsMaximalForbidden edges F →
      ¬ Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) F) :
    ∃ r : ℕ, 0 < r ∧ ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code p F r := by
  classical
  have H := hg.2.2.2.2.2 p hp
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  have Hf (F : {F // IsMaximalForbidden edges F}) :=
    finite_obstruction H.1 H.2.1 (hforbidden F.val F.property)
  choose rF _ hn using Hf
  let r := Finset.univ.sup rF + 1
  refine ⟨r, Nat.succ_pos _, ?_⟩
  intro F hF ht
  let f : {F // IsMaximalForbidden edges F} := ⟨F, hF⟩
  have hle : rF f ≤ r :=
    (Finset.le_sup (f := rF) (Finset.mem_univ f)).trans (Nat.le_succ _)
  exact hn f (patch_mono_radius hpos H.2.1 (goodCode_area code p hg hp) hle ht)

theorem open_obstruction_region {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code) (r : ℕ) :
    IsOpen {p : {p : Parameters code // InBox code p} |
      ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code p.val F r} := by
  classical
  let K := {p : Parameters code // InBox code p}
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  let U (F : {F // IsMaximalForbidden edges F}) : Set K :=
    {p : K | HasPatch code p.val F.val r}ᶜ
  have hU (F : {F // IsMaximalForbidden edges F}) : IsOpen (U F) :=
    (isClosed_hasPatch code Subtype.val continuous_subtype_val
      (fun p v => (hg.2.2.2.2.2 p.val p.property).1 v) hpos F.val r).isOpen_compl
  convert isOpen_iInter_of_finite hU using 1
  ext p
  simp [U, K, Set.mem_ofPred_eq]

open Filter Topology

theorem product_neighborhood {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    (p : ∀ i, A i) (U : Set (∀ i, A i)) (hp : U ∈ 𝓝 p) :
    ∃ V : ∀ i, Set (A i), (∀ i, V i ∈ 𝓝 (p i)) ∧
      ∀ q : ∀ i, A i, (∀ i, q i ∈ V i) → q ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hp
  obtain ⟨I, V, hV, hsub⟩ := hp
  exact ⟨V, hV, fun q hq => hsub (fun i _ => hq i)⟩

theorem rational_box_in_neighborhood {n : ℕ} (code : PatchCode n)
    (p : Parameters code) (U : Set (Parameters code)) (hp : U ∈ 𝓝 p) :
    ∃ (lo hi : (v : Fin n) → Fin (code.mesh v).vertexCount → Fin 2 → ℚ),
      (∀ v i k, (lo v i k : ℝ) < p v i k ∧ p v i k < (hi v i k : ℝ)) ∧
      ∀ q : Parameters code, InBox { code with lo := lo, hi := hi } q → q ∈ U := by
  obtain ⟨V, hV, hsub⟩ := product_neighborhood p U hp
  choose W hW hw using (fun v => product_neighborhood (p v) (V v) (hV v))
  choose Z hZ hz using (fun v i => product_neighborhood (p v i) (W v i) (hW v i))
  have small (v : Fin n) (i : Fin (code.mesh v).vertexCount) (k : Fin 2) :
      ∃ lo hi : ℚ, (lo : ℝ) < p v i k ∧ p v i k < (hi : ℝ) ∧
        Icc (lo : ℝ) (hi : ℝ) ⊆ Z v i k := by
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := (nhds_basis_Ioo (p v i k)).mem_iff.mp (hZ v i k)
    obtain ⟨l, hl, hl'⟩ := exists_rat_btwn ha
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn hb
    exact ⟨l, u, hl', hu, fun y hy => hab ⟨hl.trans_le hy.1, hy.2.trans_lt hu'⟩⟩
  choose lo hi hlow hhigh hsm using small
  exact ⟨lo, hi, fun v i k => ⟨hlow v i k, hhigh v i k⟩,
    fun q hq => hsub q (fun v => hw v (q v) (fun i => hz v i (q v i) (fun k => hsm v i k (hq v i k))))⟩

/-- The project uses both descriptions of a mesh in the Euclidean plane. -/
theorem plane_region (P : Set Coordinates) :
    WithLp.toLp 2 '' P = planeCoordinates ⁻¹' P := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨planeCoordinates x, hx, rfl⟩

theorem tiling_patch {n : ℕ} {code : PatchCode n} {p : Parameters code}
    (hg : GoodCode code) (hp : InBox code p) {S : Finset (Fin n)}
    (ht : Tiles (fun i => planeCoordinates ⁻¹' MeshRegion (code.mesh i) (p i)) S)
    (r : ℕ) : HasPatch code p S r :=
  patch_of_tiling r (by exact_mod_cast hg.2.1) (hg.2.2.2.2.2 p hp).2.1
    (goodCode_area code p hg hp) ht

/-- A relative neighborhood inside the original box contains a smaller
rational closed box through the given parameter. Keep the same mesh,
radius bound and minimum area, changing only the box and obstruction radius. -/
theorem restrict_box {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (hg : GoodCode code) (hp : InBox code p) (r : ℕ) (hr : 0 < r)
    (G : Set (Parameters code)) (hG : G ∈ 𝓝 p) :
    ∃ c : PatchCode n, GoodCode c ∧ c.forbiddenRadius = r ∧
      ∃ (q : Parameters c), InBox c q ∧
        (∀ S R, HasPatch code p S R → HasPatch c q S R) ∧
        ∀ x, InBox c x → ∃ y, InBox code y ∧ y ∈ G ∧
          ∀ S R, HasPatch c x S R → HasPatch code y S R := by
  obtain ⟨lo, hi, hmid, hsmall⟩ := rational_box_in_neighborhood code p G hG
  let c := { code with
    lo := fun v i k => max (code.lo v i k) (lo v i k)
    hi := fun v i k => min (code.hi v i k) (hi v i k)
    forbiddenRadius := r }
  have box (x : Parameters code) : InBox c x ↔
      InBox code x ∧ InBox { code with lo := lo, hi := hi } x := by
    simp only [InBox, c, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
    constructor
    · intro h
      exact ⟨fun v i k => ⟨(h v i k).1.1, (h v i k).2.1⟩,
        fun v i k => ⟨(h v i k).1.2, (h v i k).2.2⟩⟩
    · rintro ⟨ha, hb⟩ v i k
      exact ⟨⟨(ha v i k).1, (hb v i k).1⟩, (ha v i k).2, (hb v i k).2⟩
  have hp' : InBox c p := (box p).2
    ⟨hp, fun v i k => ⟨(hmid v i k).1.le, (hmid v i k).2.le⟩⟩
  have hc : GoodCode c :=
    ⟨hg.1, hg.2.1, hr, hg.2.2.2.1, ⟨p, hp'⟩,
      fun x hx => hg.2.2.2.2.2 x ((box x).1 hx).1⟩
  refine ⟨c, hc, rfl, p, hp', fun _ _ h => h, ?_⟩
  intro x hx
  obtain ⟨ha, hb⟩ := (box x).1 hx
  exact ⟨x, ha, hsmall x hb, fun _ _ h => h⟩

end MeshSupport

open MeshSupport

theorem OMA.solution : OMA.R_mo_100554_R1.H3 := by
  intro n edges
  simp only [plane_region]
  constructor
  · rintro ⟨hcl, code, hg, hno, hpatch⟩
    obtain ⟨p, hp, hall⟩ := goodCode_has_common_tilings code edges hg hpatch
    refine ⟨hcl, code, p, hg, hp, fun S => ?_⟩
    constructor
    · intro ht
      by_contra hf
      obtain ⟨F, hSF, hF⟩ := maximal_forbidden_superset (edges := edges) (S := S) hf
      exact hno p hp F hF (tiling_patch hg hp (tiles_mono hSF ht) _)
    · rintro ⟨E, hE, hES⟩
      exact tiles_mono hES (hall E hE)
  · rintro ⟨hcl, code, p, hg, hp, hs⟩
    obtain ⟨r, hr, hR⟩ := common_obstruction_radius code p edges hg hp
      (fun F hF ht => hF.1 ((hs F).mp ht))
    let D : Set (Parameters code) := {q | InBox code q}
    let O : Set D := {q | ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code q.val F r}
    have hO : IsOpen O := open_obstruction_region code edges hg r
    obtain ⟨G, hG, heq⟩ := isOpen_induced_iff.mp hO
    have hpG : p ∈ G := by
      have h : (⟨p, hp⟩ : D) ∈ O := hR
      rw [← heq] at h
      exact h
    obtain ⟨c, hc, hcr, q, hq, keep, back⟩ :=
      restrict_box code p hg hp r hr G (hG.mem_nhds hpG)
    refine ⟨hcl, c, hc, ?_, ?_⟩
    · intro x hx F hF hpatch
      rw [hcr] at hpatch
      obtain ⟨y, hy, hyG, transfer⟩ := back x hx
      have hyO : (⟨y, hy⟩ : D) ∈ O := by
        rw [← heq]
        exact hyG
      exact hyO F hF (transfer F r hpatch)
    · intro R _
      refine ⟨q, hq, fun E hE => keep E R ?_⟩
      exact tiling_patch hg hp ((hs E).mpr ⟨E, hE, Finset.Subset.rfl⟩) R
