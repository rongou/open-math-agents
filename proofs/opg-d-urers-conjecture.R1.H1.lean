import OMAReductions.R_opg_d_urers_conjecture_R1

-- Step H1 of reduction opg-d-urers-conjecture.R1
-- Proves that every convexly irreducible 3-polytope in R^3 with 4 or 5 vertices
-- (tetrahedron, quadrilateral pyramid, or triangular bipyramid) admits a
-- non-overlapping edge unfolding.

section Proof

open Set
open scoped RealInnerProductSpace
open OMA.S_opg_d_urers_conjecture

/-! ### Part 1: Orthonormal frames and rigid-motion invariance of edge unfoldings -/

private structure OrthoFrame where
  p₀ : E3
  e₁ : E3
  e₂ : E3
  e₃ : E3
  he₁ : ‖e₁‖ = 1
  he₂ : ‖e₂‖ = 1
  he₃ : ‖e₃‖ = 1
  h12 : ⟪e₁, e₂⟫ = 0
  h13 : ⟪e₁, e₃⟫ = 0
  h23 : ⟪e₂, e₃⟫ = 0

private noncomputable def OrthoFrame.linFwd (F : OrthoFrame) : E3 →ₗ[ℝ] E3 where
  toFun x := !₂[⟪x, F.e₁⟫, ⟪x, F.e₂⟫, ⟪x, F.e₃⟫]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [inner_add_left]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [inner_smul_left]

private noncomputable def OrthoFrame.linInv (F : OrthoFrame) : E3 →ₗ[ℝ] E3 where
  toFun y := y 0 • F.e₁ + y 1 • F.e₂ + y 2 • F.e₃
  map_add' y z := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r y := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add]

private lemma OrthoFrame.linFwd_linInv (F : OrthoFrame) (y : E3) :
    F.linFwd (F.linInv y) = y := by
  have h21 : ⟪F.e₂, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h12]
  have h31 : ⟪F.e₃, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h13]
  have h32 : ⟪F.e₃, F.e₂⟫ = 0 := by rw [real_inner_comm, F.h23]
  ext i
  fin_cases i
  · simp [OrthoFrame.linFwd, OrthoFrame.linInv, inner_add_left, inner_smul_left, F.he₁, h21, h31]
  · simp [OrthoFrame.linFwd, OrthoFrame.linInv, inner_add_left, inner_smul_left, F.h12, F.he₂, h32]
  · simp [OrthoFrame.linFwd, OrthoFrame.linInv, inner_add_left, inner_smul_left, F.h13, F.h23, F.he₃]

private lemma OrthoFrame.norm_linInv (F : OrthoFrame) (y : E3) :
    ‖F.linInv y‖ = ‖y‖ := by
  have h11 : ⟪F.e₁, F.e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₁, one_pow]
  have h22 : ⟪F.e₂, F.e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₂, one_pow]
  have h33 : ⟪F.e₃, F.e₃⟫ = 1 := by rw [real_inner_self_eq_norm_sq, F.he₃, one_pow]
  have h21 : ⟪F.e₂, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h12]
  have h31 : ⟪F.e₃, F.e₁⟫ = 0 := by rw [real_inner_comm, F.h13]
  have h32 : ⟪F.e₃, F.e₂⟫ = 0 := by rw [real_inner_comm, F.h23]
  have hsq : ‖F.linInv y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change ⟪y 0 • F.e₁ + y 1 • F.e₂ + y 2 • F.e₃, y 0 • F.e₁ + y 1 • F.e₂ + y 2 • F.e₃⟫ =
      (y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, h11, h22, h33, F.h12, F.h13, F.h23, h21, h31, h32]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma OrthoFrame.linInv_linFwd (F : OrthoFrame) (x : E3) :
    F.linInv (F.linFwd x) = x := by
  have hinj : Function.Injective F.linInv :=
    Function.LeftInverse.injective F.linFwd_linInv
  have hsurj : Function.Surjective F.linInv :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨y, rfl⟩ := hsurj x
  rw [F.linFwd_linInv]

private lemma OrthoFrame.norm_linFwd (F : OrthoFrame) (x : E3) :
    ‖F.linFwd x‖ = ‖x‖ := by
  rw [← F.norm_linInv (F.linFwd x), F.linInv_linFwd]

private noncomputable def OrthoFrame.linEquiv (F : OrthoFrame) : E3 ≃ₗ[ℝ] E3 :=
  LinearEquiv.ofLinearMap F.linFwd F.linInv
    (LinearMap.ext F.linFwd_linInv) (LinearMap.ext F.linInv_linFwd)

private noncomputable def OrthoFrame.fwd (F : OrthoFrame) (x : E3) : E3 :=
  F.linFwd (x - F.p₀)

private noncomputable def OrthoFrame.bwd (F : OrthoFrame) (y : E3) : E3 :=
  F.p₀ + F.linInv y

private lemma OrthoFrame.bwd_fwd (F : OrthoFrame) (x : E3) : F.bwd (F.fwd x) = x := by
  dsimp only [OrthoFrame.bwd, OrthoFrame.fwd]
  rw [F.linInv_linFwd]
  abel

private lemma OrthoFrame.fwd_bwd (F : OrthoFrame) (y : E3) : F.fwd (F.bwd y) = y := by
  dsimp only [OrthoFrame.bwd, OrthoFrame.fwd]
  have h : F.p₀ + F.linInv y - F.p₀ = F.linInv y := by abel
  rw [h, F.linFwd_linInv]

private lemma OrthoFrame.fwd_injective (F : OrthoFrame) : Function.Injective F.fwd :=
  Function.LeftInverse.injective F.bwd_fwd

private lemma OrthoFrame.bwd_injective (F : OrthoFrame) : Function.Injective F.bwd :=
  Function.LeftInverse.injective F.fwd_bwd

private lemma OrthoFrame.fwd_sub (F : OrthoFrame) (x y : E3) :
    F.fwd x - F.fwd y = F.linFwd (x - y) := by
  dsimp only [OrthoFrame.fwd]
  rw [← map_sub]
  congr 1
  abel

private lemma OrthoFrame.bwd_sub (F : OrthoFrame) (x y : E3) :
    F.bwd x - F.bwd y = F.linInv (x - y) := by
  dsimp only [OrthoFrame.bwd]
  rw [map_sub]
  abel

private lemma OrthoFrame.dist_fwd (F : OrthoFrame) (x y : E3) :
    dist (F.fwd x) (F.fwd y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, F.fwd_sub, F.norm_linFwd]

private lemma OrthoFrame.dist_bwd (F : OrthoFrame) (x y : E3) :
    dist (F.bwd x) (F.bwd y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, F.bwd_sub, F.norm_linInv]

private noncomputable def OrthoFrame.fwdAffine (F : OrthoFrame) : E3 →ᵃ[ℝ] E3 where
  toFun := F.fwd
  linear := F.linFwd
  map_vadd' p v := by
    change F.linFwd ((v + p) - F.p₀) = F.linFwd v + F.linFwd (p - F.p₀)
    rw [← map_add]
    congr 1
    abel

private noncomputable def OrthoFrame.bwdAffine (F : OrthoFrame) : E3 →ᵃ[ℝ] E3 where
  toFun := F.bwd
  linear := F.linInv
  map_vadd' p v := by
    change F.p₀ + F.linInv (v + p) = F.linInv v + (F.p₀ + F.linInv p)
    rw [map_add]
    abel

private noncomputable def OrthoFrame.homeo (F : OrthoFrame) : E3 ≃ₜ E3 where
  toFun := F.fwd
  invFun := F.bwd
  left_inv := F.bwd_fwd
  right_inv := F.fwd_bwd
  continuous_toFun := (Isometry.of_dist_eq F.dist_fwd).continuous
  continuous_invFun := (Isometry.of_dist_eq F.dist_bwd).continuous

private lemma OrthoFrame.bwd_image_fwd_image (F : OrthoFrame) (A : Set E3) :
    F.bwd '' (F.fwd '' A) = A := by
  rw [Set.image_image]
  simp [F.bwd_fwd]

private lemma OrthoFrame.fwd_image_bwd_image (F : OrthoFrame) (A : Set E3) :
    F.fwd '' (F.bwd '' A) = A := by
  rw [Set.image_image]
  simp [F.fwd_bwd]

private lemma OrthoFrame.image_convexHull (F : OrthoFrame) (A : Set E3) :
    F.fwd '' convexHull ℝ A = convexHull ℝ (F.fwd '' A) :=
  AffineMap.image_convexHull F.fwdAffine A

private lemma OrthoFrame.image_interior (F : OrthoFrame) (A : Set E3) :
    F.fwd '' interior A = interior (F.fwd '' A) :=
  F.homeo.image_interior A

private lemma OrthoFrame.isExposed_image_iff (F : OrthoFrame) (P A : Set E3) :
    IsExposed ℝ (F.fwd '' P) (F.fwd '' A) ↔ IsExposed ℝ P A := by
  constructor
  · intro hexp hA
    obtain ⟨l', hl'⟩ := hexp (hA.image F.fwd)
    let l : StrongDual ℝ E3 := l'.comp F.linFwd.toContinuousLinearMap
    refine ⟨l, ?_⟩
    have hl_diff : ∀ x y : E3, l x - l y = l' (F.fwd x) - l' (F.fwd y) := by
      intro x y
      change l' (F.linFwd x) - l' (F.linFwd y) = l' (F.fwd x) - l' (F.fwd y)
      rw [← l'.map_sub, ← F.linFwd.map_sub, ← F.fwd_sub, l'.map_sub]
    ext x
    constructor
    · intro hxA
      have hfx : F.fwd x ∈ F.fwd '' A := ⟨x, hxA, rfl⟩
      rw [hl'] at hfx
      refine ⟨(F.fwd_injective.mem_set_image).mp hfx.1, fun y hyP => ?_⟩
      have hle := hfx.2 (F.fwd y) ⟨y, hyP, rfl⟩
      have hd := hl_diff x y
      linarith
    · rintro ⟨hxP, hmax⟩
      have hmem : F.fwd x ∈ {z | z ∈ F.fwd '' P ∧ ∀ w ∈ F.fwd '' P, l' w ≤ l' z} := by
        refine ⟨⟨x, hxP, rfl⟩, ?_⟩
        rintro _ ⟨y, hyP, rfl⟩
        have hle := hmax y hyP
        have hd := hl_diff x y
        linarith
      rw [← hl'] at hmem
      exact (F.fwd_injective.mem_set_image).mp hmem
  · intro hexp hA'
    have hA : A.Nonempty := by
      obtain ⟨_, x, hx, rfl⟩ := hA'
      exact ⟨x, hx⟩
    obtain ⟨l, hl⟩ := hexp hA
    let l' : StrongDual ℝ E3 := l.comp F.linInv.toContinuousLinearMap
    refine ⟨l', ?_⟩
    have hl'_diff : ∀ x y : E3, l' (F.fwd x) - l' (F.fwd y) = l x - l y := by
      intro x y
      change l (F.linInv (F.fwd x)) - l (F.linInv (F.fwd y)) = l x - l y
      rw [← l.map_sub, ← F.linInv.map_sub, F.fwd_sub, F.linInv_linFwd, l.map_sub]
    ext z
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [hl] at hxA
      refine ⟨⟨x, hxA.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hyP, rfl⟩
      have hle := hxA.2 y hyP
      have hd := hl'_diff x y
      linarith
    · rintro ⟨⟨x, hxP, rfl⟩, hmax⟩
      refine ⟨x, ?_, rfl⟩
      rw [hl]
      refine ⟨hxP, fun y hyP => ?_⟩
      have hle := hmax (F.fwd y) ⟨y, hyP, rfl⟩
      have hd := hl'_diff x y
      linarith

private lemma OrthoFrame.vectorSpan_image (F : OrthoFrame) (A : Set E3) :
    vectorSpan ℝ (F.fwd '' A) = Submodule.map F.linFwd (vectorSpan ℝ A) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, (F.fwd_sub x y).symm⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨F.fwd x, ⟨x, hx, rfl⟩, F.fwd y, ⟨y, hy, rfl⟩, F.fwd_sub x y⟩

private lemma OrthoFrame.finrank_vectorSpan_image (F : OrthoFrame) (A : Set E3) :
    Module.finrank ℝ (vectorSpan ℝ (F.fwd '' A)) = Module.finrank ℝ (vectorSpan ℝ A) := by
  rw [F.vectorSpan_image]
  exact F.linEquiv.finrank_map_eq (vectorSpan ℝ A)

private lemma OrthoFrame.mem_faces_image_iff (F : OrthoFrame) (P A : Set E3) (k : ℕ) :
    F.fwd '' A ∈ faces (F.fwd '' P) k ↔ A ∈ faces P k := by
  dsimp only [faces]
  change (IsExposed ℝ (F.fwd '' P) (F.fwd '' A) ∧ (F.fwd '' A).Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ (F.fwd '' A)) = k) ↔
    (IsExposed ℝ P A ∧ A.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ A) = k)
  rw [F.isExposed_image_iff, F.finrank_vectorSpan_image, Set.image_nonempty]

private lemma OrthoFrame.affineSpan_mem_iff (F : OrthoFrame) (A : Set E3) (x : E3) :
    F.fwd x ∈ affineSpan ℝ (F.fwd '' A) ↔ x ∈ affineSpan ℝ A := by
  have h1 : (F.fwd '' (affineSpan ℝ A : Set E3)) = (affineSpan ℝ (F.fwd '' A) : Set E3) := by
    simpa [OrthoFrame.fwdAffine] using
      congrArg (fun S : AffineSubspace ℝ E3 => (S : Set E3)) (AffineSubspace.map_span F.fwdAffine A)
  change F.fwd x ∈ (affineSpan ℝ (F.fwd '' A) : Set E3) ↔ x ∈ (affineSpan ℝ A : Set E3)
  rw [← h1]
  exact F.fwd_injective.mem_set_image

private lemma OrthoFrame.image_intrinsicInterior (F : OrthoFrame) (A : Set E3) :
    F.fwd '' intrinsicInterior ℝ A = intrinsicInterior ℝ (F.fwd '' A) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
    have hfy_span : F.fwd (y : E3) ∈ affineSpan ℝ (F.fwd '' A) :=
      (F.affineSpan_mem_iff A (y : E3)).mpr y.2
    refine mem_intrinsicInterior.mpr ⟨⟨F.fwd (y : E3), hfy_span⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r, hr, fun w hw => ?_⟩
    have hbw_span : F.bwd (w : E3) ∈ affineSpan ℝ A := by
      rw [← F.affineSpan_mem_iff A (F.bwd (w : E3)), F.fwd_bwd]
      exact w.2
    have hdist : dist (⟨F.bwd (w : E3), hbw_span⟩ : affineSpan ℝ A) y < r := by
      change dist (F.bwd (w : E3)) (y : E3) < r
      rw [← F.dist_fwd, F.fwd_bwd]
      exact Metric.mem_ball.mp hw
    have hmemA : F.bwd (w : E3) ∈ A := hball (Metric.mem_ball.mpr hdist)
    change (w : E3) ∈ F.fwd '' A
    exact ⟨F.bwd (w : E3), hmemA, F.fwd_bwd (w : E3)⟩
  · intro hz
    obtain ⟨y', hy'_int, rfl⟩ := mem_intrinsicInterior.mp hz
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy'_int)
    have hby_span : F.bwd (y' : E3) ∈ affineSpan ℝ A := by
      rw [← F.affineSpan_mem_iff A (F.bwd (y' : E3)), F.fwd_bwd]
      exact y'.2
    refine ⟨F.bwd (y' : E3), ?_, F.fwd_bwd (y' : E3)⟩
    refine mem_intrinsicInterior.mpr ⟨⟨F.bwd (y' : E3), hby_span⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨r, hr, fun w hw => ?_⟩
    have hfw_span : F.fwd (w : E3) ∈ affineSpan ℝ (F.fwd '' A) :=
      (F.affineSpan_mem_iff A (w : E3)).mpr w.2
    have hdist : dist (⟨F.fwd (w : E3), hfw_span⟩ : affineSpan ℝ (F.fwd '' A)) y' < r := by
      change dist (F.fwd (w : E3)) (y' : E3) < r
      rw [← F.dist_bwd, F.bwd_fwd]
      exact Metric.mem_ball.mp hw
    have hmemFA : F.fwd (w : E3) ∈ F.fwd '' A := hball (Metric.mem_ball.mpr hdist)
    exact (F.fwd_injective.mem_set_image).mp hmemFA

private lemma OrthoFrame.hasUnfolding_of_image (F : OrthoFrame) (P : Set E3)
    (hP' : HasNonOverlappingEdgeUnfolding (F.fwd '' P)) :
    HasNonOverlappingEdgeUnfolding P := by
  obtain ⟨U', φ', hU'_sub, htree', hisom', hglue', hdisj'⟩ := hP'
  let U : Set (Set E3) := (fun E' => F.bwd '' E') '' U'
  let φ : Set E3 → E3 → E2 := fun G x => φ' (F.fwd '' G) (F.fwd x)
  have hmemU : ∀ E : Set E3, E ∈ U ↔ F.fwd '' E ∈ U' := by
    intro E
    constructor
    · rintro ⟨E', hE', rfl⟩
      rwa [F.fwd_image_bwd_image]
    · intro hFE
      exact ⟨F.fwd '' E, hFE, F.bwd_image_fwd_image E⟩
  refine ⟨U, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    rw [← F.mem_faces_image_iff P E 1]
    exact hU'_sub ((hmemU E).mp hE)
  · let eFacets : faces P 2 ≃ faces (F.fwd '' P) 2 :=
      { toFun := fun G => ⟨F.fwd '' G.1, (F.mem_faces_image_iff P G.1 2).mpr G.2⟩
        invFun := fun G' =>
          ⟨F.bwd '' G'.1, by
            rw [← F.mem_faces_image_iff P (F.bwd '' G'.1) 2, F.fwd_image_bwd_image]
            exact G'.2⟩
        left_inv := fun G => Subtype.ext (F.bwd_image_fwd_image G.1)
        right_inv := fun G' => Subtype.ext (F.fwd_image_bwd_image G'.1) }
    let iso :
        SimpleGraph.fromRel (fun G₁ G₂ : faces P 2 => (G₁ : Set E3) ∩ G₂ ∈ U) ≃g
        SimpleGraph.fromRel (fun G₁' G₂' : faces (F.fwd '' P) 2 => (G₁' : Set E3) ∩ G₂' ∈ U') :=
      { toEquiv := eFacets
        map_rel_iff' := by
          intro G₁ G₂
          rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, eFacets.injective.ne_iff]
          have hinter1 : ((eFacets G₁ : Set E3) ∩ (eFacets G₂ : Set E3)) = F.fwd '' (G₁.1 ∩ G₂.1) :=
            (Set.image_inter F.fwd_injective).symm
          have hinter2 : ((eFacets G₂ : Set E3) ∩ (eFacets G₁ : Set E3)) = F.fwd '' (G₂.1 ∩ G₁.1) :=
            (Set.image_inter F.fwd_injective).symm
          rw [hinter1, hinter2, ← hmemU, ← hmemU] }
    exact iso.isTree_iff.mpr htree'
  · intro G hG x hx y hy
    dsimp only [φ]
    rw [hisom' (F.fwd '' G) ((F.mem_faces_image_iff P G 2).mpr hG)
      (F.fwd x) ⟨x, hx, rfl⟩ (F.fwd y) ⟨y, hy, rfl⟩, F.dist_fwd]
  · intro G₁ hG₁ G₂ hG₂ hU12 x hx
    dsimp only [φ]
    have hFG_inter : (F.fwd '' G₁) ∩ (F.fwd '' G₂) = F.fwd '' (G₁ ∩ G₂) :=
      (Set.image_inter F.fwd_injective).symm
    refine hglue' (F.fwd '' G₁) ((F.mem_faces_image_iff P G₁ 2).mpr hG₁)
      (F.fwd '' G₂) ((F.mem_faces_image_iff P G₂ 2).mpr hG₂) ?_ (F.fwd x) ?_
    · rw [hFG_inter]
      exact (hmemU (G₁ ∩ G₂)).mp hU12
    · rw [hFG_inter]
      exact ⟨x, hx, rfl⟩
  · intro G₁ hG₁ G₂ hG₂ hne
    have hne' : F.fwd '' G₁ ≠ F.fwd '' G₂ := by
      intro heq
      apply hne
      rw [← F.bwd_image_fwd_image G₁, heq, F.bwd_image_fwd_image G₂]
    have himg : ∀ G : Set E3, φ G '' intrinsicInterior ℝ G =
        φ' (F.fwd '' G) '' intrinsicInterior ℝ (F.fwd '' G) := by
      intro G
      dsimp only [φ]
      rw [← Set.image_image, F.image_intrinsicInterior]
    rw [himg G₁, himg G₂]
    exact hdisj' (F.fwd '' G₁) ((F.mem_faces_image_iff P G₁ 2).mpr hG₁)
      (F.fwd '' G₂) ((F.mem_faces_image_iff P G₂ 2).mpr hG₂) hne'

private noncomputable def stdFrame (p₀ : E3) : OrthoFrame where
  p₀ := p₀
  e₁ := !₂[1, 0, 0]
  e₂ := !₂[0, 1, 0]
  e₃ := !₂[0, 0, 1]
  he₁ := by
    have h : ‖(!₂[(1 : ℝ), 0, 0] : E3)‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h
  he₂ := by
    have h : ‖(!₂[(0 : ℝ), 1, 0] : E3)‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h
  he₃ := by
    have h : ‖(!₂[(0 : ℝ), 0, 1] : E3)‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp h
  h12 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
  h13 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp
  h23 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp

private lemma gram_schmidt_three (p₀ : E3) {u v w : E3}
    (hlin : LinearIndependent ℝ ![u, v, w]) :
    ∃ (F : OrthoFrame) (L x₂ y₂ x₃ y₃ z₃ : ℝ),
      F.p₀ = p₀ ∧ 0 < L ∧ 0 < y₂ ∧ 0 < z₃ ∧
      F.fwd p₀ = !₂[0, 0, 0] ∧
      F.fwd (p₀ + u) = !₂[L, 0, 0] ∧
      F.fwd (p₀ + v) = !₂[x₂, y₂, 0] ∧
      F.fwd (p₀ + w) = !₂[x₃, y₃, z₃] := by
  have hu_ne : u ≠ 0 := fun h => hlin.ne_zero (0 : Fin 3) (by simpa using h)
  let L : ℝ := ‖u‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hu_ne
  let e₁ : E3 := L⁻¹ • u
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL_pos)),
        inv_mul_cancel₀ (ne_of_gt hL_pos)]
  have he₁_self : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  let x₂ : ℝ := ⟪v, e₁⟫
  let v' : E3 := v - x₂ • e₁
  have hv'_ne : v' ≠ 0 := by
    intro h0
    have hcomb : ∑ i : Fin 3, (![-x₂ * L⁻¹, (1 : ℝ), 0] i) • (![u, v, w] i) = 0 := by
      rw [Fin.sum_univ_three]
      change (-x₂ * L⁻¹) • u + (1 : ℝ) • v + (0 : ℝ) • w = 0
      rw [one_smul, zero_smul, add_zero, mul_smul, neg_smul]
      change -(x₂ • e₁) + v = 0
      have : -(x₂ • e₁) + v = v' := by dsimp only [v']; abel
      rw [this, h0]
    have h10 : (1 : ℝ) = 0 := by
      simpa using (Fintype.linearIndependent_iff.mp hlin) ![-x₂ * L⁻¹, 1, 0] hcomb 1
    norm_num at h10
  let y₂ : ℝ := ‖v'‖
  have hy₂_pos : 0 < y₂ := norm_pos_iff.mpr hv'_ne
  let e₂ : E3 := y₂⁻¹ • v'
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hy₂_pos)),
        inv_mul_cancel₀ (ne_of_gt hy₂_pos)]
  have he₂_self : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂_norm, one_pow]
  have h12 : ⟪e₁, e₂⟫ = 0 := by
    rw [real_inner_comm]
    dsimp only [e₂, v']
    rw [inner_smul_left, inner_sub_left, inner_smul_left, he₁_self]
    simp only [conj_trivial, mul_one, x₂, sub_self, mul_zero]
  let x₃ : ℝ := ⟪w, e₁⟫
  let y₃ : ℝ := ⟪w, e₂⟫
  let w' : E3 := w - x₃ • e₁ - y₃ • e₂
  have hw'_ne : w' ≠ 0 := by
    intro h0
    let c₀ : ℝ := (-x₃ + y₃ * y₂⁻¹ * x₂) * L⁻¹
    let c₁ : ℝ := -y₃ * y₂⁻¹
    have hcomb : ∑ i : Fin 3, (![c₀, c₁, (1 : ℝ)] i) • (![u, v, w] i) = 0 := by
      rw [Fin.sum_univ_three]
      change c₀ • u + c₁ • v + (1 : ℝ) • w = 0
      have hu_eq : c₀ • u = (-x₃ + y₃ * y₂⁻¹ * x₂) • e₁ := by
        dsimp only [c₀, e₁]
        rw [mul_smul]
      have hv_eq : v = v' + x₂ • e₁ := by dsimp only [v']; abel
      have hv'_eq : v' = y₂ • e₂ := by
        dsimp only [e₂]
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hy₂_pos), one_smul]
      rw [hu_eq, hv_eq, hv'_eq, one_smul]
      dsimp only [c₁]
      simp only [smul_add, smul_smul, add_smul, neg_smul]
      have hy_cancel : -y₃ * y₂⁻¹ * y₂ = -y₃ := by
        rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hy₂_pos), mul_one]
      have hx_cancel : -y₃ * y₂⁻¹ * x₂ = -(y₃ * y₂⁻¹ * x₂) := by ring
      rw [hy_cancel, hx_cancel, neg_smul, neg_smul]
      have hweq : (-(x₃ • e₁) + (y₃ * y₂⁻¹ * x₂) • e₁) + (-(y₃ • e₂) + -((y₃ * y₂⁻¹ * x₂) • e₁)) + w = w' := by
        dsimp only [w']
        abel
      rw [hweq, h0]
    have h20 : (1 : ℝ) = 0 := by
      simpa using (Fintype.linearIndependent_iff.mp hlin) ![c₀, c₁, 1] hcomb 2
    norm_num at h20
  let z₃ : ℝ := ‖w'‖
  have hz₃_pos : 0 < z₃ := norm_pos_iff.mpr hw'_ne
  let e₃ : E3 := z₃⁻¹ • w'
  have he₃_norm : ‖e₃‖ = 1 := by
    dsimp only [e₃]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hz₃_pos)),
        inv_mul_cancel₀ (ne_of_gt hz₃_pos)]
  have hw'_1 : ⟪w', e₁⟫ = 0 := by
    dsimp only [w']
    rw [inner_sub_left, inner_sub_left, inner_smul_left e₁ e₁ x₃, inner_smul_left e₂ e₁ y₃,
        he₁_self, real_inner_comm e₁ e₂, h12]
    dsimp only [x₃]; simp
  have h13 : ⟪e₁, e₃⟫ = 0 := by
    rw [real_inner_comm]; dsimp only [e₃]; rw [inner_smul_left, hw'_1, mul_zero]
  have hw'_2 : ⟪w', e₂⟫ = 0 := by
    dsimp only [w']
    rw [inner_sub_left, inner_sub_left, inner_smul_left e₁ e₂ x₃, inner_smul_left e₂ e₂ y₃,
        h12, he₂_self]
    dsimp only [y₃]; simp
  have h23 : ⟪e₂, e₃⟫ = 0 := by
    rw [real_inner_comm]; dsimp only [e₃]; rw [inner_smul_left, hw'_2, mul_zero]
  let F : OrthoFrame := ⟨p₀, e₁, e₂, e₃, he₁_norm, he₂_norm, he₃_norm, h12, h13, h23⟩
  have hu_decomp : u = L • e₁ := by
    change u = L • (L⁻¹ • u)
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hL_pos), one_smul]
  have hv_decomp : v = x₂ • e₁ + y₂ • e₂ := by
    have h1 : y₂ • e₂ = v' := by
      change y₂ • (y₂⁻¹ • v') = v'
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hy₂_pos), one_smul]
    rw [h1]
    dsimp only [v']
    abel
  have hw_decomp : w = x₃ • e₁ + y₃ • e₂ + z₃ • e₃ := by
    have h1 : z₃ • e₃ = w' := by
      change z₃ • (z₃⁻¹ • w') = w'
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hz₃_pos), one_smul]
    rw [h1]
    dsimp only [w']
    abel
  refine ⟨F, L, x₂, y₂, x₃, y₃, z₃, rfl, hL_pos, hy₂_pos, hz₃_pos, ?_, ?_, ?_, ?_⟩
  · dsimp only [OrthoFrame.fwd, F]
    rw [sub_self]
    ext i
    fin_cases i <;> simp [OrthoFrame.linFwd]
  · dsimp only [OrthoFrame.fwd, F]
    rw [add_sub_cancel_left, hu_decomp]
    have : L • e₁ = F.linInv !₂[L, 0, 0] := by
      dsimp only [OrthoFrame.linInv, F]
      simp
    rw [this, F.linFwd_linInv]
  · dsimp only [OrthoFrame.fwd, F]
    rw [add_sub_cancel_left, hv_decomp]
    have : x₂ • e₁ + y₂ • e₂ = F.linInv !₂[x₂, y₂, 0] := by
      dsimp only [OrthoFrame.linInv, F]
      simp
    rw [this, F.linFwd_linInv]
  · dsimp only [OrthoFrame.fwd, F]
    rw [add_sub_cancel_left, hw_decomp]
    have : x₃ • e₁ + y₃ • e₂ + z₃ • e₃ = F.linInv !₂[x₃, y₃, z₃] := by
      dsimp only [OrthoFrame.linInv, F]
      simp
    rw [this, F.linFwd_linInv]

/-! ### Part 2: 3-simplex barycentric structure, 2D placement, and tetrahedron unfolding -/

private lemma affineMap_apply_sub (f : E3 →ᵃ[ℝ] ℝ) (x y : E3) :
    f.linear (x - y) = f x - f y := by
  have h : (x -ᵥ y) +ᵥ y = x := vsub_vadd x y
  have hf := f.map_vadd y (x -ᵥ y)
  rw [h] at hf
  have hv : x -ᵥ y = x - y := rfl
  have hva : ∀ a b : ℝ, a +ᵥ b = a + b := fun _ _ => rfl
  rw [hv, hva] at hf
  linarith

private lemma affineMap_convex_comb (f : E3 →ᵃ[ℝ] ℝ) (x y : E3) (a d : ℝ) (had : a + d = 1) :
    f (a • x + d • y) = a * f x + d * f y := by
  have heq : a • x + d • y = (a • (x - y)) +ᵥ y := by
    change a • x + d • y = a • (x - y) + y
    have hd : d = 1 - a := by linarith
    rw [hd, smul_sub, sub_smul, one_smul]
    abel
  rw [heq, f.map_vadd, LinearMap.map_smul, affineMap_apply_sub]
  change a * (f x - f y) + f y = a * f x + d * f y
  have hd : d = 1 - a := by linarith
  rw [hd]
  ring

private lemma mk_tetraBasis {v₀ v₁ v₂ v₃ : E3}
    (hlin : LinearIndependent ℝ ![v₁ - v₀, v₂ - v₀, v₃ - v₀]) :
    ∃ b : AffineBasis (Fin 4) ℝ E3, b 0 = v₀ ∧ b 1 = v₁ ∧ b 2 = v₂ ∧ b 3 = v₃ := by
  let p : Fin 4 → E3 := ![v₀, v₁, v₂, v₃]
  let fam : {j : Fin 4 // j ≠ 0} → E3 := fun j => p j.1 - p 0
  let eIdx : {j : Fin 4 // j ≠ 0} ≃ Fin 3 :=
    { toFun := fun j =>
        if j.1 = 1 then 0 else if j.1 = 2 then 1 else 2
      invFun := fun k =>
        if k = 0 then ⟨1, by decide⟩ else if k = 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩
      left_inv := fun ⟨j, hj⟩ => by
        fin_cases j
        · exact False.elim (hj rfl)
        · rfl
        · rfl
        · rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  have hfam_eq : fam = ![v₁ - v₀, v₂ - v₀, v₃ - v₀] ∘ eIdx := by
    funext ⟨j, hj⟩
    fin_cases j
    · exact False.elim (hj rfl)
    · rfl
    · rfl
    · rfl
  have hlin_fam : LinearIndependent ℝ fam := by
    rw [hfam_eq]
    exact hlin.comp eIdx eIdx.injective
  have hind : AffineIndependent ℝ p :=
    (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mpr hlin_fam
  have hW_top : Submodule.span ℝ (Set.range fam) = ⊤ := by
    have : Nonempty {j : Fin 4 // j ≠ 0} := ⟨⟨1, by decide⟩⟩
    refine LinearIndependent.span_eq_top_of_card_eq_finrank hlin_fam ?_
    have h1 : Fintype.card {j : Fin 4 // j ≠ 0} = 3 := by decide
    have h2 : Module.finrank ℝ E3 = 3 := by simp [E3]
    omega
  have htot : affineSpan ℝ (Set.range p) = ⊤ := by
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    have hW_le : Submodule.span ℝ (Set.range fam) ≤ (affineSpan ℝ (Set.range p)).direction := by
      rw [direction_affineSpan]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact vsub_mem_vectorSpan ℝ (Set.mem_range_self j.1) (Set.mem_range_self 0)
    have hdir : x -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction :=
      hW_le (by rw [hW_top]; trivial)
    have hp0 : p 0 ∈ affineSpan ℝ (Set.range p) :=
      subset_affineSpan ℝ _ (Set.mem_range_self 0)
    rw [← vsub_vadd x (p 0)]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir hp0
  exact ⟨⟨p, hind, htot⟩, rfl, rfl, rfl, rfl⟩

private lemma exists_tetraBasis (S : Finset E3) (hcard : S.card = 4)
    (hzero : (0 : E3) ∈ interior (convexHull ℝ (S : Set E3))) :
    ∃ b : AffineBasis (Fin 4) ℝ E3, Set.range b = (S : Set E3) := by
  have hcard_coe : Fintype.card S = 4 := by simpa using hcard
  let eS : Fin 4 ≃ S := (Fintype.equivFinOfCardEq hcard_coe).symm
  let p : Fin 4 → E3 := fun i => (eS i).1
  have hrange : Set.range p = (S : Set E3) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (eS i).2
    · intro hx; exact ⟨eS.symm ⟨x, hx⟩, by simp [p]⟩
  let v : {j : Fin 4 // j ≠ 0} → E3 := fun j => p j.1 - p 0
  let W : Submodule ℝ E3 := Submodule.span ℝ (Set.range v)
  have hverts : (S : Set E3) ⊆ {x : E3 | x - p 0 ∈ W} := by
    rw [← hrange]
    rintro _ ⟨i, rfl⟩
    change p i - p 0 ∈ W
    by_cases hi : i = 0
    · rw [hi, sub_self]; exact W.zero_mem
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hconv : Convex ℝ {x : E3 | x - p 0 ∈ W} := by
    intro x hx y hy a d _ _ had
    change (a • x + d • y) - p 0 ∈ W
    have heq : (a • x + d • y) - p 0 = a • (x - p 0) + d • (y - p 0) := by
      calc (a • x + d • y) - p 0 = (a • x + d • y) - (a + d) • p 0 := by rw [had, one_smul]
        _ = a • (x - p 0) + d • (y - p 0) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [heq]
    exact W.add_mem (W.smul_mem a hx) (W.smul_mem d hy)
  have hhull_sub : convexHull ℝ (S : Set E3) ⊆ {x : E3 | x - p 0 ∈ W} :=
    convexHull_min hverts hconv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
  have h0_mem : (0 : E3) - p 0 ∈ W := hhull_sub (hball (Metric.mem_ball_self hr))
  have hW_top : W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro u
    let t : ℝ := r / (2 * (‖u‖ + 1))
    have hden : 0 < 2 * (‖u‖ + 1) := by positivity
    have ht_pos : 0 < t := div_pos hr hden
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hdist : dist (t • u) 0 < r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith
    have htu_mem : t • u - p 0 ∈ W := hhull_sub (hball (Metric.mem_ball.mpr hdist))
    have htu_W : t • u ∈ W := by
      have hdiff : (t • u - p 0) - ((0 : E3) - p 0) = t • u := by abel
      rw [← hdiff]
      exact W.sub_mem htu_mem h0_mem
    have hu_eq : t⁻¹ • (t • u) = u := inv_smul_smul₀ ht_ne u
    rw [← hu_eq]
    exact W.smul_mem t⁻¹ htu_W
  have hcard_idx : Fintype.card {j : Fin 4 // j ≠ 0} = Module.finrank ℝ E3 := by
    have h1 : Fintype.card {j : Fin 4 // j ≠ 0} = 3 := by decide
    have h2 : Module.finrank ℝ E3 = 3 := by simp [E3]
    omega
  have hlin : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hW_top.symm) hcard_idx
  let idx : Fin 3 ≃ {j : Fin 4 // j ≠ 0} :=
    { toFun := fun k =>
        if k = 0 then ⟨1, by decide⟩ else if k = 1 then ⟨2, by decide⟩ else ⟨3, by decide⟩
      invFun := fun j => if j.1 = 1 then 0 else if j.1 = 2 then 1 else 2
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun ⟨j, hj⟩ => by
        fin_cases j
        · exact False.elim (hj rfl)
        · rfl
        · rfl
        · rfl }
  have hlin3 : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0, p 3 - p 0] := by
    have heq : ![p 1 - p 0, p 2 - p 0, p 3 - p 0] = v ∘ idx := by
      funext k; fin_cases k <;> rfl
    rw [heq]
    exact hlin.comp idx idx.injective
  obtain ⟨b, hb0, hb1, hb2, hb3⟩ := mk_tetraBasis hlin3
  refine ⟨b, ?_⟩
  rw [← hrange]
  ext x
  simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ => ⟨i, ?_⟩, fun ⟨i, hi⟩ => ⟨i, ?_⟩⟩
  · fin_cases i <;> simp_all
  · fin_cases i <;> simp_all

private def faceSet (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) : Set E3 :=
  convexHull ℝ (⇑b '' (I : Set (Fin 4)))

private lemma mem_faceSet_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) (x : E3) :
    x ∈ faceSet b I ↔ (∀ i : Fin 4, 0 ≤ b.coord i x) ∧ (∀ i : Fin 4, i ∉ I → b.coord i x = 0) := by
  constructor
  · intro hx
    have hsub : ⇑b '' (I : Set (Fin 4)) ⊆
        {y : E3 | (∀ i : Fin 4, 0 ≤ b.coord i y) ∧ (∀ i : Fin 4, i ∉ I → b.coord i y = 0)} := by
      rintro _ ⟨j, hjI, rfl⟩
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · classical
        rw [b.coord_apply]
        split_ifs <;> norm_num
      · exact b.coord_apply_ne (fun h => hi (h ▸ Finset.mem_coe.mp hjI))
    have hconv : Convex ℝ
        {y : E3 | (∀ i : Fin 4, 0 ≤ b.coord i y) ∧ (∀ i : Fin 4, i ∉ I → b.coord i y = 0)} := by
      intro y hy z hz a d ha hd had
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rw [affineMap_convex_comb (b.coord i) y z a d had]
        nlinarith [hy.1 i, hz.1 i]
      · rw [affineMap_convex_comb (b.coord i) y z a d had, hy.2 i hi, hz.2 i hi]
        ring
    exact convexHull_min hsub hconv hx
  · rintro ⟨hnonneg, hzero⟩
    have hsum1 : ∑ i ∈ I, b.coord i x = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hzero i hi),
          b.sum_coord_apply_eq_one]
    have hcomb : ∑ i ∈ I, b.coord i x • b i = x := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hzero i hi, zero_smul]),
          b.linear_combination_coord_eq_self]
    rw [← hcomb]
    exact (convex_convexHull ℝ (⇑b '' (I : Set (Fin 4)))).sum_mem
      (fun i _ => hnonneg i) hsum1
      (fun i hi => subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

private lemma faceSet_univ_eq (b : AffineBasis (Fin 4) ℝ E3) :
    faceSet b Finset.univ = convexHull ℝ (Set.range b) := by
  dsimp only [faceSet]
  rw [Finset.coe_univ, Set.image_univ]

private lemma faceSet_inter (b : AffineBasis (Fin 4) ℝ E3) (I J : Finset (Fin 4)) :
    faceSet b I ∩ faceSet b J = faceSet b (I ∩ J) := by
  ext x
  simp only [Set.mem_inter_iff, mem_faceSet_iff, Finset.mem_inter]
  constructor
  · rintro ⟨⟨h1, hI⟩, ⟨_, hJ⟩⟩
    refine ⟨h1, fun i hi => ?_⟩
    by_cases hiI : i ∈ I
    · exact hJ i (fun hiJ => hi ⟨hiI, hiJ⟩)
    · exact hI i hiI
  · rintro ⟨h1, hIJ⟩
    exact ⟨⟨h1, fun i hiI => hIJ i (fun h => hiI h.1)⟩,
           ⟨h1, fun i hiJ => hIJ i (fun h => hiJ h.2)⟩⟩

private lemma vertex_mem_faceSet_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4))
    (j : Fin 4) : b j ∈ faceSet b I ↔ j ∈ I := by
  rw [mem_faceSet_iff]
  constructor
  · rintro ⟨_, hzero⟩
    by_contra hj
    have h0 := hzero j hj
    rw [b.coord_apply_eq] at h0
    norm_num at h0
  · intro hj
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · classical
      rw [b.coord_apply]
      split_ifs <;> norm_num
    · exact b.coord_apply_ne (fun h => hi (h ▸ hj))

private lemma faceSet_inj (b : AffineBasis (Fin 4) ℝ E3) {I J : Finset (Fin 4)}
    (h : faceSet b I = faceSet b J) : I = J := by
  ext j
  rw [← vertex_mem_faceSet_iff b I j, ← vertex_mem_faceSet_iff b J j, h]

private lemma faceSet_eq_iff (b : AffineBasis (Fin 4) ℝ E3) (I J : Finset (Fin 4)) :
    faceSet b I = faceSet b J ↔ I = J :=
  ⟨faceSet_inj b, fun h => h ▸ rfl⟩

private lemma faceSet_nonempty_iff (b : AffineBasis (Fin 4) ℝ E3) (I : Finset (Fin 4)) :
    (faceSet b I).Nonempty ↔ I.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_faceSet_iff] at hx
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := b.sum_coord_apply_eq_one x
    have hall0 : ∀ i : Fin 4, b.coord i x = 0 := fun i => hx.2 i (by simp [hemp])
    simp [hall0] at hsum
  · rintro ⟨j, hj⟩
    exact ⟨b j, (vertex_mem_faceSet_iff b I j).mpr hj⟩

private lemma finrank_vectorSpan_faceSet (b : AffineBasis (Fin 4) ℝ E3) {I : Finset (Fin 4)}
    (hI : I.Nonempty) : Module.finrank ℝ (vectorSpan ℝ (faceSet b I)) = I.card - 1 := by
  have hvspan : vectorSpan ℝ (faceSet b I) = vectorSpan ℝ (⇑b '' (I : Set (Fin 4))) := by
    dsimp only [faceSet]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  rw [hvspan]
  obtain ⟨i₀, hi₀⟩ := hI
  rw [vectorSpan_image_eq_span_vsub_set_right_ne ℝ b (Finset.mem_coe.mpr hi₀)]
  let emb : {j : Fin 4 // j ∈ I ∧ j ≠ i₀} ↪ {j : Fin 4 // j ≠ i₀} :=
    ⟨fun j => ⟨j.1, j.2.2⟩,
     fun j₁ j₂ h => Subtype.ext (congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h)⟩
  let fam : {j : Fin 4 // j ∈ I ∧ j ≠ i₀} → E3 := fun j => b j.1 -ᵥ b i₀
  have hrange_eq : (fun x => x -ᵥ b i₀) '' (⇑b '' ((I : Set (Fin 4)) \ {i₀})) =
      Set.range fam := by
    ext v
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe,
      Set.mem_range, fam]
    constructor
    · rintro ⟨_, ⟨j, ⟨hjI, hjne⟩, rfl⟩, rfl⟩
      exact ⟨⟨j, hjI, hjne⟩, rfl⟩
    · rintro ⟨⟨j, hjI, hjne⟩, rfl⟩
      exact ⟨b j, ⟨j, ⟨hjI, hjne⟩, rfl⟩, rfl⟩
  rw [hrange_eq]
  have hfam_eq : fam = (b.basisOf i₀) ∘ emb := by
    funext j
    change b j.1 -ᵥ b i₀ = (b.basisOf i₀) ⟨j.1, j.2.2⟩
    rw [b.basisOf_apply]
  have hlin : LinearIndependent ℝ fam := by
    rw [hfam_eq]
    exact (b.basisOf i₀).linearIndependent.comp emb emb.injective
  rw [finrank_span_eq_card hlin]
  have hcard_sub : Fintype.card {j : Fin 4 // j ∈ I ∧ j ≠ i₀} = (I.erase i₀).card := by
    rw [← Fintype.card_coe (I.erase i₀)]
    refine Fintype.card_congr
      { toFun := fun j => ⟨j.1, Finset.mem_erase.mpr ⟨j.2.2, j.2.1⟩⟩
        invFun := fun j => ⟨j.1, (Finset.mem_erase.mp j.2).2, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard_sub, Finset.card_erase_of_mem hi₀]

private lemma isExposed_iff_exists_faceSet (b : AffineBasis (Fin 4) ℝ E3) {F : Set E3}
    (hF : F.Nonempty) :
    IsExposed ℝ (faceSet b Finset.univ) F ↔
      ∃ I : Finset (Fin 4), I.Nonempty ∧ F = faceSet b I := by
  let P := faceSet b Finset.univ
  constructor
  · intro hexp
    obtain ⟨l, rfl⟩ := hexp hF
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 4 => l (b i))
    let I : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => l (b i) = M)
    have hM_ge : ∀ i : Fin 4, l (b i) ≤ M :=
      fun i => Finset.le_sup' (fun j : Fin 4 => l (b j)) (Finset.mem_univ i)
    obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 4 => l (b i))
    have hI_ne : I.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.symm⟩⟩
    have hl_formula : ∀ y : E3, l y = ∑ i : Fin 4, b.coord i y * l (b i) := by
      intro y
      conv_lhs => rw [← b.linear_combination_coord_eq_self y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [l.map_smul, smul_eq_mul]
    have hl_le : ∀ y ∈ P, l y ≤ M := by
      intro y hy
      rw [mem_faceSet_iff] at hy
      rw [hl_formula y]
      calc ∑ i : Fin 4, b.coord i y * l (b i)
          ≤ ∑ i : Fin 4, b.coord i y * M :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM_ge i) (hy.1 i)
        _ = (∑ i : Fin 4, b.coord i y) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [b.sum_coord_apply_eq_one, one_mul]
    refine ⟨I, hI_ne, ?_⟩
    ext x
    change (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x) ↔ x ∈ faceSet b I
    rw [mem_faceSet_iff b I x]
    constructor
    · rintro ⟨hxP, hmax⟩
      have hxP' := (mem_faceSet_iff b Finset.univ x).mp hxP
      refine ⟨hxP'.1, fun i hiI => ?_⟩
      have hbi_mem : b i_max ∈ P :=
        (vertex_mem_faceSet_iff b Finset.univ i_max).mpr (Finset.mem_univ _)
      have hM_le_lx : M ≤ l x := by
        have := hmax (b i_max) hbi_mem
        linarith [hi_max]
      have hlx_eq : l x = M := le_antisymm (hl_le x hxP) hM_le_lx
      have hdiff0 : ∑ j : Fin 4, b.coord j x * (M - l (b j)) = 0 := by
        have h1 : ∑ j : Fin 4, b.coord j x * (M - l (b j)) =
            (∑ j : Fin 4, b.coord j x) * M - ∑ j : Fin 4, b.coord j x * l (b j) := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [h1, b.sum_coord_apply_eq_one, one_mul, ← hl_formula x, hlx_eq, sub_self]
      have hterm_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
          0 ≤ b.coord j x * (M - l (b j)) :=
        fun j _ => mul_nonneg (hxP'.1 j) (sub_nonneg.mpr (hM_ge j))
      have hterm0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff0 i (Finset.mem_univ i)
      have hneM : M - l (b i) ≠ 0 := fun h0 =>
        hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (sub_eq_zero.mp h0).symm⟩)
      exact (mul_eq_zero.mp hterm0).resolve_right hneM
    · rintro ⟨hnonneg, hzero⟩
      have hxP : x ∈ P := (mem_faceSet_iff b Finset.univ x).mpr
        ⟨hnonneg, fun _ h => False.elim (h (Finset.mem_univ _))⟩
      refine ⟨hxP, fun y hyP => ?_⟩
      have hlx : l x = M := by
        rw [hl_formula x]
        have hpt : ∀ j : Fin 4, b.coord j x * l (b j) = b.coord j x * M := by
          intro j
          by_cases hj : j ∈ I
          · rw [(Finset.mem_filter.mp hj).2]
          · rw [hzero j hj, zero_mul, zero_mul]
        simp_rw [hpt]
        rw [← Finset.sum_mul, b.sum_coord_apply_eq_one, one_mul]
      rw [hlx]
      exact hl_le y hyP
  · rintro ⟨I, hI_ne, rfl⟩ _
    let L_lin : E3 →ₗ[ℝ] ℝ := ∑ i ∈ I, (b.coord i).linear
    let l : StrongDual ℝ E3 := L_lin.toContinuousLinearMap
    have hl_diff : ∀ x y : E3, l x - l y = (∑ i ∈ I, b.coord i x) - (∑ i ∈ I, b.coord i y) := by
      intro x y
      have h1 : l x - l y = L_lin (x - y) := by
        change L_lin x - L_lin y = L_lin (x - y); rw [map_sub]
      rw [h1]
      dsimp only [L_lin]
      rw [LinearMap.sum_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => affineMap_apply_sub (b.coord i) x y
    obtain ⟨i₀, hi₀⟩ := hI_ne
    have hbi₀_P : b i₀ ∈ P := (vertex_mem_faceSet_iff b Finset.univ i₀).mpr (Finset.mem_univ i₀)
    have hsum_i₀ : ∑ i ∈ I, b.coord i (b i₀) = 1 := by
      rw [Finset.sum_eq_single i₀]
      · exact b.coord_apply_eq i₀
      · exact fun i _ hne => b.coord_apply_ne hne
      · exact fun hnot => False.elim (hnot hi₀)
    refine ⟨l, ?_⟩
    ext x
    change x ∈ faceSet b I ↔ (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x)
    rw [mem_faceSet_iff b I x]
    constructor
    · rintro ⟨hxI1, hxI2⟩
      have hxP : x ∈ P := (mem_faceSet_iff b Finset.univ x).mpr
        ⟨hxI1, fun _ h => False.elim (h (Finset.mem_univ _))⟩
      refine ⟨hxP, fun y hyP => ?_⟩
      have hyP' := (mem_faceSet_iff b Finset.univ y).mp hyP
      have hsum_x : ∑ i ∈ I, b.coord i x = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hxI2 i hi),
            b.sum_coord_apply_eq_one]
      have hsum_y : ∑ i ∈ I, b.coord i y ≤ 1 := by
        calc ∑ i ∈ I, b.coord i y
            ≤ ∑ i : Fin 4, b.coord i y := Finset.sum_le_univ_sum_of_nonneg (fun i => hyP'.1 i)
          _ = 1 := b.sum_coord_apply_eq_one y
      have hd := hl_diff x y
      linarith
    · rintro ⟨hxP, hmax⟩
      have hxP' := (mem_faceSet_iff b Finset.univ x).mp hxP
      refine ⟨hxP'.1, fun j hjI => ?_⟩
      have hge := hmax (b i₀) hbi₀_P
      have hd := hl_diff x (b i₀)
      have hsplit : (∑ i ∈ I, b.coord i x) + (∑ i ∈ Iᶜ, b.coord i x) = 1 := by
        rw [Finset.sum_add_sum_compl, b.sum_coord_apply_eq_one]
      have hcompl_nonneg : ∀ i ∈ Iᶜ, 0 ≤ b.coord i x := fun i _ => hxP'.1 i
      have hcompl_sum_nonneg : 0 ≤ ∑ i ∈ Iᶜ, b.coord i x := Finset.sum_nonneg hcompl_nonneg
      have hcompl_zero : ∑ i ∈ Iᶜ, b.coord i x = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg hcompl_nonneg).mp hcompl_zero j
        (Finset.mem_compl.mpr hjI)

private lemma mem_faces_iff (b : AffineBasis (Fin 4) ℝ E3) (k : ℕ) (hk : k ≤ 3) (F : Set E3) :
    F ∈ faces (faceSet b Finset.univ) k ↔
      ∃ I : Finset (Fin 4), I.card = k + 1 ∧ F = faceSet b I := by
  dsimp only [faces]
  constructor
  · rintro ⟨hexp, hne, hdim⟩
    obtain ⟨I, hI_ne, rfl⟩ := (isExposed_iff_exists_faceSet b hne).mp hexp
    rw [finrank_vectorSpan_faceSet b hI_ne] at hdim
    have hpos : 1 ≤ I.card := Finset.Nonempty.card_pos hI_ne
    exact ⟨I, by omega, rfl⟩
  · rintro ⟨I, hcard, rfl⟩
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hF_ne : (faceSet b I).Nonempty := (faceSet_nonempty_iff b I).mpr hI_ne
    refine ⟨(isExposed_iff_exists_faceSet b hF_ne).mpr ⟨I, hI_ne, rfl⟩, hF_ne, ?_⟩
    rw [finrank_vectorSpan_faceSet b hI_ne]
    omega

private def facet (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) : Set E3 :=
  faceSet b (Finset.univ.erase i)

private lemma facet_inj (b : AffineBasis (Fin 4) ℝ E3) {i j : Fin 4}
    (h : facet b i = facet b j) : i = j := by
  have hset : Finset.univ.erase i = Finset.univ.erase j := faceSet_inj b h
  by_contra hij
  have hmem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [← hset] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

private lemma mem_faces_two_iff (b : AffineBasis (Fin 4) ℝ E3) (F : Set E3) :
    F ∈ faces (faceSet b Finset.univ) 2 ↔ ∃ i : Fin 4, F = facet b i := by
  rw [mem_faces_iff b 2 (by omega)]
  constructor
  · rintro ⟨I, hcard, rfl⟩
    have hc_card : Iᶜ.card = 1 := by
      have htot : I.card + Iᶜ.card = Fintype.card (Fin 4) := Finset.card_add_card_compl I
      have hf : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc_card
    refine ⟨i, congrArg (faceSet b) ?_⟩
    ext j
    have hjc : j ∈ Iᶜ ↔ j = i := by rw [hi, Finset.mem_singleton]
    rw [Finset.mem_compl] at hjc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  · rintro ⟨i, rfl⟩
    refine ⟨Finset.univ.erase i, ?_, rfl⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma intrinsicInterior_facet_subset (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) :
    intrinsicInterior ℝ (facet b i) ⊆
      {x : E3 | b.coord i x = 0 ∧ ∀ j : Fin 4, j ≠ i → 0 < b.coord j x} := by
  intro x hx
  have hx_mem : x ∈ facet b i := intrinsicInterior_subset hx
  have hx_bary := (mem_faceSet_iff b (Finset.univ.erase i) x).mp hx_mem
  have hci : b.coord i x = 0 := hx_bary.2 i (Finset.notMem_erase i Finset.univ)
  refine ⟨hci, fun j hji => ?_⟩
  apply lt_of_le_of_ne (hx_bary.1 j)
  intro hcj0
  have hcj : b.coord j x = 0 := hcj0.symm
  obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp hx
  have hex_k : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨0, by decide, by decide⟩
            | exact ⟨1, by decide, by decide⟩
            | exact ⟨2, by decide, by decide⟩
  obtain ⟨k, hki, hkj⟩ := hex_k
  have hbk_mem : b k ∈ facet b i :=
    (vertex_mem_faceSet_iff b (Finset.univ.erase i) k).mpr
      (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩)
  have hbj_mem : b j ∈ facet b i :=
    (vertex_mem_faceSet_iff b (Finset.univ.erase i) j).mpr
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  let v : E3 := b k -ᵥ b j
  have hv_dir : v ∈ (affineSpan ℝ (facet b i)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hbk_mem hbj_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have ht_pos : 0 < t := div_pos hr hden
  let y' : affineSpan ℝ (facet b i) :=
    ⟨(t • v) +ᵥ (y : E3),
      AffineSubspace.vadd_mem_of_mem_direction
        ((affineSpan ℝ (facet b i)).direction.smul_mem t hv_dir) y.2⟩
  have hdist : dist y' y < r := by
    change dist ((t • v) + (y : E3)) (y : E3) < r
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith
  have hy'_mem : (y' : E3) ∈ facet b i := hball (Metric.mem_ball.mpr hdist)
  have hnonneg := ((mem_faceSet_iff b (Finset.univ.erase i) (y' : E3)).mp hy'_mem).1 j
  have hval : b.coord j (y' : E3) = -t := by
    change b.coord j ((t • (b k -ᵥ b j)) +ᵥ (y : E3)) = -t
    rw [(b.coord j).map_vadd, LinearMap.map_smul]
    change t * (b.coord j).linear (b k - b j) + b.coord j (y : E3) = -t
    rw [affineMap_apply_sub, b.coord_apply_ne hkj.symm, b.coord_apply_eq, hcj]
    ring
  linarith

/-! ### Part 3: 2D geometry, Gram determinant, hinge expansion, degree-4 unfolding, Voronoi -/

private def det2 (a b : E2) : ℝ := a 0 * b 1 - a 1 * b 0

private lemma det2_cyclic_one (A₀ A₁ A₂ : E2) :
    det2 (A₂ - A₁) (A₀ - A₁) = det2 (A₁ - A₀) (A₂ - A₀) := by
  simp only [det2, PiLp.sub_apply]; ring

private lemma det2_cyclic_two (A₀ A₁ A₂ : E2) :
    det2 (A₀ - A₂) (A₁ - A₂) = det2 (A₁ - A₀) (A₂ - A₀) := by
  simp only [det2, PiLp.sub_apply]; ring

private lemma det2_antisymm (a b : E2) : det2 b a = -det2 a b := by
  simp only [det2]; ring

private lemma det2_lin_right (e : E2) (α β : ℝ) (a b : E2) :
    det2 e (α • a + β • b) = α * det2 e a + β * det2 e b := by
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma e2_norm_sq (z : E2) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma e2_inner (a b : E2) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private noncomputable def placePt (q₁ q₂ q₃ : E3) (P₁ P₂ : E2) (σ : ℝ) : E2 :=
  let L : ℝ := ‖q₂ - q₁‖
  let e₁ : E2 := L⁻¹ • (P₂ - P₁)
  let n : E2 := !₂[-(e₁ 1), e₁ 0]
  let a : ℝ := L⁻¹ * ⟪q₃ - q₁, q₂ - q₁⟫
  let h : ℝ := √(‖q₃ - q₁‖ ^ 2 - a ^ 2)
  P₁ + a • e₁ + (σ * h) • n

private lemma cauchy_strict_of_linIndep {u v : E3}
    (hlin : LinearIndependent ℝ ![u, v]) :
    0 < ‖u‖ ∧ 0 < ‖v‖ ∧ ⟪v, u⟫ ^ 2 < ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  have hu_ne : u ≠ 0 := fun h0 => hlin.ne_zero (0 : Fin 2) (by simpa using h0)
  have hv_ne : v ≠ 0 := fun h0 => hlin.ne_zero (1 : Fin 2) (by simpa using h0)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let z : E3 := (‖u‖ ^ 2) • v - ⟪v, u⟫ • u
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hcomb : (-⟪v, u⟫) • (![u, v] 0) + (‖u‖ ^ 2) • (![u, v] 1) = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [z] at hz0
      rw [neg_smul, add_comm, ← sub_eq_add_neg]
      exact hz0
    have hf := (Fintype.linearIndependent_iff.mp hlin) ![-⟪v, u⟫, ‖u‖ ^ 2]
      (by simpa [Fin.sum_univ_two] using hcomb) 1
    simp at hf
    exact hu_ne hf
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  have hz_expand : ‖z‖ ^ 2 = ‖u‖ ^ 2 * (‖v‖ ^ 2 * ‖u‖ ^ 2 - ⟪v, u⟫ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq z]
    dsimp only [z]
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm u v,
      real_inner_self_eq_norm_sq]
    ring
  rw [hz_expand] at hz_pos
  exact ⟨hu_pos, hv_pos, by nlinarith⟩

private lemma placePt_props {q₁ q₂ q₃ : E3} {P₁ P₂ : E2} (σ : ℝ)
    (hlin : LinearIndependent ℝ ![q₂ - q₁, q₃ - q₁])
    (hdist : dist P₂ P₁ = dist q₂ q₁)
    (hσ : σ ^ 2 = 1) :
    let B := placePt q₁ q₂ q₃ P₁ P₂ σ
    dist B P₁ = dist q₃ q₁ ∧
    dist B P₂ = dist q₃ q₂ ∧
    (0 < σ → 0 < det2 (P₂ - P₁) (B - P₁)) ∧
    (σ < 0 → det2 (P₂ - P₁) (B - P₁) < 0) := by
  obtain ⟨hL_pos, _, hcs⟩ := cauchy_strict_of_linIndep hlin
  set L : ℝ := ‖q₂ - q₁‖
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hP_norm : ‖P₂ - P₁‖ = L := by simpa only [dist_eq_norm, L] using hdist
  set e₁ : E2 := L⁻¹ • (P₂ - P₁)
  set n : E2 := !₂[-(e₁ 1), e₁ 0]
  set a : ℝ := L⁻¹ * ⟪q₃ - q₁, q₂ - q₁⟫
  set hsq : ℝ := ‖q₃ - q₁‖ ^ 2 - a ^ 2
  have hhsq_pos : 0 < hsq := by
    have h1 : L ^ 2 * hsq = ‖q₃ - q₁‖ ^ 2 * L ^ 2 - ⟪q₃ - q₁, q₂ - q₁⟫ ^ 2 := by
      dsimp only [hsq, a]; field_simp [hL_ne]
    nlinarith [hcs, h1]
  set h : ℝ := √hsq
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hhsq_pos
  have hh_sq : h ^ 2 = hsq := Real.sq_sqrt (le_of_lt hhsq_pos)
  have he₁_norm : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hL_pos)),
        hP_norm, inv_mul_cancel₀ hL_ne, one_pow]
  set B : E2 := placePt q₁ q₂ q₃ P₁ P₂ σ
  have hB_sub₁ : B - P₁ = a • e₁ + (σ * h) • n := by
    dsimp only [B, placePt, L, e₁, n, a, h, hsq]; abel
  have hnorm₁_sq : ‖B - P₁‖ ^ 2 = ‖q₃ - q₁‖ ^ 2 := by
    rw [hB_sub₁, e2_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a * e₁ 0 + σ * h * -e₁ 1) ^ 2 + (a * e₁ 1 + σ * h * e₁ 0) ^ 2
        = (a ^ 2 + σ ^ 2 * h ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = a ^ 2 + hsq := by rw [he₁_norm, mul_one, hσ, one_mul, hh_sq]
      _ = ‖q₃ - q₁‖ ^ 2 := by dsimp only [hsq]; ring
  have hd₁ : dist B P₁ = dist q₃ q₁ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm₁_sq
  have hP₂_sub : P₂ - P₁ = L • e₁ := by
    dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hL_ne, one_smul]
  have hB_sub₂ : B - P₂ = (a - L) • e₁ + (σ * h) • n := by
    have h1 : B - P₂ = (B - P₁) - (P₂ - P₁) := by abel
    rw [h1, hB_sub₁, hP₂_sub, sub_smul]; abel
  have hnorm₂_sq : ‖B - P₂‖ ^ 2 = ‖q₃ - q₂‖ ^ 2 := by
    rw [hB_sub₂, e2_norm_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3d : ‖q₃ - q₂‖ ^ 2 = ‖q₃ - q₁‖ ^ 2 - 2 * ⟪q₃ - q₁, q₂ - q₁⟫ + L ^ 2 := by
      have hsub : q₃ - q₂ = (q₃ - q₁) - (q₂ - q₁) := by abel
      rw [hsub, norm_sub_sq_real]
    have haL : a * L = ⟪q₃ - q₁, q₂ - q₁⟫ := by
      dsimp only [a]; field_simp [hL_ne]
    calc ((a - L) * e₁ 0 + σ * h * -e₁ 1) ^ 2 + ((a - L) * e₁ 1 + σ * h * e₁ 0) ^ 2
        = ((a - L) ^ 2 + σ ^ 2 * h ^ 2) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = (a - L) ^ 2 + hsq := by rw [he₁_norm, mul_one, hσ, one_mul, hh_sq]
      _ = ‖q₃ - q₁‖ ^ 2 - 2 * (a * L) + L ^ 2 := by dsimp only [hsq]; ring
      _ = ‖q₃ - q₂‖ ^ 2 := by rw [haL, h3d]
  have hd₂ : dist B P₂ = dist q₃ q₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm₂_sq
  have hdet : det2 (P₂ - P₁) (B - P₁) = L * (σ * h) := by
    rw [hP₂_sub, hB_sub₁]
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc L * e₁ 0 * (a * e₁ 1 + σ * h * e₁ 0) - L * e₁ 1 * (a * e₁ 0 + σ * h * -e₁ 1)
        = L * (σ * h) * ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) := by ring
      _ = L * (σ * h) := by rw [he₁_norm, mul_one]
  refine ⟨hd₁, hd₂, fun hpos => ?_, fun hneg => ?_⟩
  · rw [hdet]; exact mul_pos hL_pos (mul_pos hpos hh_pos)
  · rw [hdet]; exact mul_neg_of_pos_of_neg hL_pos (mul_neg_of_neg_of_pos hneg hh_pos)

private lemma gram_three_pos {u v w : E3} (hlin : LinearIndependent ℝ ![u, v, w]) :
    let uh : E3 := ‖u‖⁻¹ • u
    let vh : E3 := ‖v‖⁻¹ • v
    let wh : E3 := ‖w‖⁻¹ • w
    let c₁₂ : ℝ := ⟪uh, vh⟫
    let c₁₃ : ℝ := ⟪uh, wh⟫
    let c₂₃ : ℝ := ⟪vh, wh⟫
    0 < ‖u‖ ∧ 0 < ‖v‖ ∧ 0 < ‖w‖ ∧
    c₁₂ ^ 2 < 1 ∧ c₁₃ ^ 2 < 1 ∧ c₂₃ ^ 2 < 1 ∧
    0 < 1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by
  have hu_ne : u ≠ 0 := fun h => hlin.ne_zero (0 : Fin 3) (by simpa using h)
  have hv_ne : v ≠ 0 := fun h => hlin.ne_zero (1 : Fin 3) (by simpa using h)
  have hw_ne : w ≠ 0 := fun h => hlin.ne_zero (2 : Fin 3) (by simpa using h)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set uh : E3 := ‖u‖⁻¹ • u
  set vh : E3 := ‖v‖⁻¹ • v
  set wh : E3 := ‖w‖⁻¹ • w
  have huh1 : ⟪uh, uh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        inv_mul_cancel₀ (ne_of_gt hu_pos), one_pow]
  have hvh1 : ⟪vh, vh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        inv_mul_cancel₀ (ne_of_gt hv_pos), one_pow]
  have hwh1 : ⟪wh, wh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  set c₁₂ : ℝ := ⟪uh, vh⟫
  set c₁₃ : ℝ := ⟪uh, wh⟫
  set c₂₃ : ℝ := ⟪vh, wh⟫
  have hlin12 : LinearIndependent ℝ ![u, v] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 1], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![u, v] = ![u, v, w] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin13 : LinearIndependent ℝ ![u, w] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![u, w] = ![u, v, w] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin23 : LinearIndependent ℝ ![v, w] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![1, 2], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![v, w] = ![u, v, w] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hc12_lt : c₁₂ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin12
    have h1 : c₁₂ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2) = ⟪v, u⟫ ^ 2 := by
      dsimp only [c₁₂, uh, vh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm u v]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    have huv_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 := by positivity
    nlinarith
  have hc13_lt : c₁₃ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin13
    have h1 : c₁₃ ^ 2 * (‖u‖ ^ 2 * ‖w‖ ^ 2) = ⟪w, u⟫ ^ 2 := by
      dsimp only [c₁₃, uh, wh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm u w]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu_pos, ne_of_gt hw_pos]
    have huw_pos : 0 < ‖u‖ ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith
  have hc23_lt : c₂₃ ^ 2 < 1 := by
    obtain ⟨_, _, hcs⟩ := cauchy_strict_of_linIndep hlin23
    have h1 : c₂₃ ^ 2 * (‖v‖ ^ 2 * ‖w‖ ^ 2) = ⟪w, v⟫ ^ 2 := by
      dsimp only [c₂₃, vh, wh]
      rw [inner_smul_left, inner_smul_right, real_inner_comm v w]
      simp only [conj_trivial]
      field_simp [ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hvw_pos : 0 < ‖v‖ ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith
  let r : E3 := (1 - c₁₂ ^ 2) • wh - (c₁₃ - c₁₂ * c₂₃) • uh - (c₂₃ - c₁₂ * c₁₃) • vh
  have hr_ne : r ≠ 0 := by
    intro hr0
    let a₀ : ℝ := -(c₁₃ - c₁₂ * c₂₃) * ‖u‖⁻¹
    let a₁ : ℝ := -(c₂₃ - c₁₂ * c₁₃) * ‖v‖⁻¹
    let a₂ : ℝ := (1 - c₁₂ ^ 2) * ‖w‖⁻¹
    have hcomb : ∑ i : Fin 3, (![a₀, a₁, a₂] i) • (![u, v, w] i) = 0 := by
      rw [Fin.sum_univ_three]
      change a₀ • u + a₁ • v + a₂ • w = 0
      dsimp only [a₀, a₁, a₂]
      rw [mul_smul, mul_smul, mul_smul, neg_smul, neg_smul]
      have : -((c₁₃ - c₁₂ * c₂₃) • uh) + -((c₂₃ - c₁₂ * c₁₃) • vh) + (1 - c₁₂ ^ 2) • wh = r := by
        dsimp only [r, uh, vh, wh]; abel
      rw [this, hr0]
    have ha₂0 : a₂ = 0 := by
      simpa using (Fintype.linearIndependent_iff.mp hlin) ![a₀, a₁, a₂] hcomb 2
    have ha₂_pos : 0 < a₂ := mul_pos (by linarith) (inv_pos.mpr hw_pos)
    linarith
  have hr_pos : 0 < ⟪r, r⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hr_ne)
  have hr_expand : ⟪r, r⟫ =
      (1 - c₁₂ ^ 2) * (1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃) := by
    dsimp only [r]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      conj_trivial, huh1, hvh1, hwh1]
    have h21 : ⟪vh, uh⟫ = c₁₂ := real_inner_comm uh vh
    have h31 : ⟪wh, uh⟫ = c₁₃ := real_inner_comm uh wh
    have h32 : ⟪wh, vh⟫ = c₂₃ := real_inner_comm vh wh
    rw [h21, h31, h32]
    dsimp only [c₁₂, c₁₃, c₂₃]
    ring
  rw [hr_expand] at hr_pos
  exact ⟨hu_pos, hv_pos, hw_pos, hc12_lt, hc13_lt, hc23_lt, by nlinarith⟩

private lemma pair_inner_from_dists {a b : E2} {u v : E3}
    (ha : ‖a‖ = ‖u‖) (hb : ‖b‖ = ‖v‖) (hab : ‖b - a‖ = ‖v - u‖) :
    ⟪a, b⟫ = ⟪u, v⟫ := by
  have h1 : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 - 2 * ⟪b, a⟫ + ‖a‖ ^ 2 := norm_sub_sq_real b a
  have h2 : ‖v - u‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, u⟫ + ‖u‖ ^ 2 := norm_sub_sq_real v u
  have h3 : ‖b - a‖ ^ 2 = ‖v - u‖ ^ 2 := by rw [hab]
  rw [ha, hb, real_inner_comm a b] at h1
  rw [real_inner_comm u v] at h2
  linarith

private lemma lower_semicircle_cross_pos {x₁ y₁ c₁₃ s₁₃ : ℝ}
    (hu1 : x₁ ^ 2 + y₁ ^ 2 = 1) (hu2 : c₁₃ ^ 2 + s₁₃ ^ 2 = 1)
    (hy₁ : y₁ < 0) (hs₁₃ : 0 < s₁₃) (hxlt : x₁ < c₁₃) :
    0 < -s₁₃ * x₁ - c₁₃ * y₁ := by
  by_cases hc : 0 ≤ c₁₃
  · by_cases hx : x₁ ≤ 0
    · by_cases hc0 : c₁₃ = 0
      · have hxneg : x₁ < 0 := by linarith
        nlinarith
      · have hcpos : 0 < c₁₃ := lt_of_le_of_ne hc (Ne.symm hc0)
        nlinarith
    · push Not at hx
      have hsq : x₁ ^ 2 < c₁₃ ^ 2 := by nlinarith
      have hysq : s₁₃ ^ 2 < (-y₁) ^ 2 := by linarith
      have hyle : s₁₃ < -y₁ := by nlinarith
      nlinarith
  · push Not at hc
    have hxneg : x₁ < 0 := by linarith
    have hsq : c₁₃ ^ 2 < x₁ ^ 2 := by nlinarith
    have hysq : (-y₁) ^ 2 < s₁₃ ^ 2 := by linarith
    have hyle : -y₁ < s₁₃ := by nlinarith
    nlinarith

private lemma unfolded_cones_disjoint
    {q₀ q₁ q₂ q₃ : E3} {Q₀ Q₁ Q₂ R₁ R₂ : E2}
    (hlin : LinearIndependent ℝ ![q₁ - q₀, q₂ - q₀, q₃ - q₀])
    (hd10 : dist Q₁ Q₀ = dist q₁ q₀)
    (hd20 : dist Q₂ Q₀ = dist q₂ q₀)
    (hd21 : dist Q₂ Q₁ = dist q₂ q₁)
    (hdR20 : dist R₂ Q₀ = dist q₃ q₀)
    (hdR21 : dist R₂ Q₁ = dist q₃ q₁)
    (hdR10 : dist R₁ Q₀ = dist q₃ q₀)
    (hdR12 : dist R₁ Q₂ = dist q₃ q₂)
    (hopp2 : det2 (Q₁ - Q₀) (Q₂ - Q₀) * det2 (Q₁ - Q₀) (R₂ - Q₀) < 0)
    (hopp1 : det2 (Q₂ - Q₀) (Q₁ - Q₀) * det2 (Q₂ - Q₀) (R₁ - Q₀) < 0)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    Q₀ + α • (Q₁ - Q₀) + β • (R₂ - Q₀) ≠ Q₀ + γ • (Q₂ - Q₀) + δ • (R₁ - Q₀) := by
  set u : E3 := q₁ - q₀
  set v : E3 := q₂ - q₀
  set w : E3 := q₃ - q₀
  obtain ⟨hu_pos, hv_pos, hw_pos, hc12_lt, hc13_lt, hc23_lt, hgram⟩ := gram_three_pos hlin
  set uh : E3 := ‖u‖⁻¹ • u
  set vh : E3 := ‖v‖⁻¹ • v
  set wh : E3 := ‖w‖⁻¹ • w
  set c₁₂ : ℝ := ⟪uh, vh⟫
  set c₁₃ : ℝ := ⟪uh, wh⟫
  set c₂₃ : ℝ := ⟪vh, wh⟫
  set s₁₂ : ℝ := √(1 - c₁₂ ^ 2)
  set s₁₃ : ℝ := √(1 - c₁₃ ^ 2)
  set s₂₃ : ℝ := √(1 - c₂₃ ^ 2)
  have hs12_pos : 0 < s₁₂ := Real.sqrt_pos.mpr (by linarith)
  have hs13_pos : 0 < s₁₃ := Real.sqrt_pos.mpr (by linarith)
  have hs23_pos : 0 < s₂₃ := Real.sqrt_pos.mpr (by linarith)
  have hs12_sq : s₁₂ ^ 2 = 1 - c₁₂ ^ 2 := Real.sq_sqrt (by linarith)
  have hs13_sq : s₁₃ ^ 2 = 1 - c₁₃ ^ 2 := Real.sq_sqrt (by linarith)
  have hs23_sq : s₂₃ ^ 2 = 1 - c₂₃ ^ 2 := Real.sq_sqrt (by linarith)
  set A₁ : E2 := Q₁ - Q₀
  set A₂ : E2 := Q₂ - Q₀
  set B₁ : E2 := R₁ - Q₀
  set B₂ : E2 := R₂ - Q₀
  have hA₁_norm : ‖A₁‖ = ‖u‖ := by simpa only [dist_eq_norm, A₁, u] using hd10
  have hA₂_norm : ‖A₂‖ = ‖v‖ := by simpa only [dist_eq_norm, A₂, v] using hd20
  have hB₂_norm : ‖B₂‖ = ‖w‖ := by simpa only [dist_eq_norm, B₂, w] using hdR20
  have hB₁_norm : ‖B₁‖ = ‖w‖ := by simpa only [dist_eq_norm, B₁, w] using hdR10
  have hA₂₁_norm : ‖A₂ - A₁‖ = ‖v - u‖ := by
    have h1 : A₂ - A₁ = Q₂ - Q₁ := by dsimp only [A₁, A₂]; abel
    have h2 : v - u = q₂ - q₁ := by dsimp only [u, v]; abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hd21
  have hB₂₁_norm : ‖B₂ - A₁‖ = ‖w - u‖ := by
    have h1 : B₂ - A₁ = R₂ - Q₁ := by dsimp only [A₁, B₂]; abel
    have h2 : w - u = q₃ - q₁ := by dsimp only [u, w]; abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hdR21
  have hB₁₂_norm : ‖B₁ - A₂‖ = ‖w - v‖ := by
    have h1 : B₁ - A₂ = R₁ - Q₂ := by dsimp only [A₂, B₁]; abel
    have h2 : w - v = q₃ - q₂ := by dsimp only [v, w]; abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hdR12
  have hinn12 : ⟪A₁, A₂⟫ = ⟪u, v⟫ := pair_inner_from_dists hA₁_norm hA₂_norm hA₂₁_norm
  have hinn13 : ⟪A₁, B₂⟫ = ⟪u, w⟫ := pair_inner_from_dists hA₁_norm hB₂_norm hB₂₁_norm
  have hinn23 : ⟪A₂, B₁⟫ = ⟪v, w⟫ := pair_inner_from_dists hA₂_norm hB₁_norm hB₁₂_norm
  let U₁ : E2 := ‖u‖⁻¹ • A₁
  let U₂ : E2 := ‖v‖⁻¹ • A₂
  let W₂ : E2 := ‖w‖⁻¹ • B₂
  let W₁ : E2 := ‖w‖⁻¹ • B₁
  have hU₁_unit : (U₁ 0) ^ 2 + (U₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        hA₁_norm, inv_mul_cancel₀ (ne_of_gt hu_pos), one_pow]
  have hU₂_unit : (U₂ 0) ^ 2 + (U₂ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        hA₂_norm, inv_mul_cancel₀ (ne_of_gt hv_pos), one_pow]
  have hW₂_unit : (W₂ 0) ^ 2 + (W₂ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        hB₂_norm, inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  have hW₁_unit : (W₁ 0) ^ 2 + (W₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        hB₁_norm, inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  have hU12_dot : ⟪U₁, U₂⟫ = c₁₂ := by
    dsimp only [U₁, U₂, c₁₂, uh, vh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn12]
  have hU1W2_dot : ⟪U₁, W₂⟫ = c₁₃ := by
    dsimp only [U₁, W₂, c₁₃, uh, wh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn13]
  have hU2W1_dot : ⟪U₂, W₁⟫ = c₂₃ := by
    dsimp only [U₂, W₁, c₂₃, vh, wh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn23]
  have hdet_U12_ne : det2 U₁ U₂ ≠ 0 := by
    intro h0
    have hmul : det2 A₁ A₂ = ‖u‖ * ‖v‖ * det2 U₁ U₂ := by
      dsimp only [U₁, U₂, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos]
    rw [h0, mul_zero] at hmul
    rw [hmul, zero_mul] at hopp2
    exact lt_irrefl 0 hopp2
  let τ : ℝ := if 0 < det2 U₁ U₂ then 1 else -1
  have hτ_sq : τ ^ 2 = 1 := by dsimp only [τ]; split_ifs <;> norm_num
  have hτ_det12_pos : 0 < τ * det2 U₁ U₂ := by
    dsimp only [τ]
    by_cases h : 0 < det2 U₁ U₂
    · rw [if_pos h, one_mul]; exact h
    · rw [if_neg h]
      have hneg : det2 U₁ U₂ < 0 := lt_of_le_of_ne (le_of_not_gt h) hdet_U12_ne
      linarith
  let e₁ : E2 := U₁
  let e₂ : E2 := !₂[-τ * (U₁ 1), τ * (U₁ 0)]
  let tx : E2 → ℝ := fun z => ⟪z, e₁⟫
  let ty : E2 → ℝ := fun z => ⟪z, e₂⟫
  have hU₁_unit_swap : (U₁ 1) ^ 2 + (U₁ 0) ^ 2 = 1 := by rw [add_comm]; exact hU₁_unit
  have hnorm_t : ∀ z : E2, (tx z) ^ 2 + (ty z) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    intro z
    dsimp only [tx, ty, e₁, e₂]
    rw [e2_inner z U₁, e2_inner z !₂[-τ * (U₁ 1), τ * (U₁ 0)]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (z 0 * U₁ 0 + z 1 * U₁ 1) ^ 2 + (z 0 * (-τ * U₁ 1) + z 1 * (τ * U₁ 0)) ^ 2
        = (z 0) ^ 2 * ((U₁ 0) ^ 2 + τ ^ 2 * (U₁ 1) ^ 2) +
          (z 1) ^ 2 * ((U₁ 1) ^ 2 + τ ^ 2 * (U₁ 0) ^ 2) +
          2 * z 0 * z 1 * U₁ 0 * U₁ 1 * (1 - τ ^ 2) := by ring
      _ = (z 0) ^ 2 + (z 1) ^ 2 := by rw [hτ_sq, one_mul, one_mul, hU₁_unit, hU₁_unit_swap]; ring
  have hinner_t : ∀ a b : E2, tx a * tx b + ty a * ty b = ⟪a, b⟫ := by
    intro a b
    dsimp only [tx, ty, e₁, e₂]
    rw [e2_inner a U₁, e2_inner b U₁, e2_inner a !₂[-τ * (U₁ 1), τ * (U₁ 0)],
        e2_inner b !₂[-τ * (U₁ 1), τ * (U₁ 0)], e2_inner a b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * U₁ 0 + a 1 * U₁ 1) * (b 0 * U₁ 0 + b 1 * U₁ 1) +
         (a 0 * (-τ * U₁ 1) + a 1 * (τ * U₁ 0)) * (b 0 * (-τ * U₁ 1) + b 1 * (τ * U₁ 0))
        = a 0 * b 0 * ((U₁ 0) ^ 2 + τ ^ 2 * (U₁ 1) ^ 2) +
          a 1 * b 1 * ((U₁ 1) ^ 2 + τ ^ 2 * (U₁ 0) ^ 2) +
          (a 0 * b 1 + a 1 * b 0) * U₁ 0 * U₁ 1 * (1 - τ ^ 2) := by ring
      _ = a 0 * b 0 + a 1 * b 1 := by rw [hτ_sq, one_mul, one_mul, hU₁_unit, hU₁_unit_swap]; ring
  have hdet_t : ∀ a b : E2, tx a * ty b - ty a * tx b = τ * det2 a b := by
    intro a b
    dsimp only [tx, ty, e₁, e₂, det2]
    rw [e2_inner a U₁, e2_inner b !₂[-τ * (U₁ 1), τ * (U₁ 0)],
        e2_inner a !₂[-τ * (U₁ 1), τ * (U₁ 0)], e2_inner b U₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * U₁ 0 + a 1 * U₁ 1) * (b 0 * (-τ * U₁ 1) + b 1 * (τ * U₁ 0)) -
         (a 0 * (-τ * U₁ 1) + a 1 * (τ * U₁ 0)) * (b 0 * U₁ 0 + b 1 * U₁ 1)
        = τ * (a 0 * b 1 - a 1 * b 0) * ((U₁ 0) ^ 2 + (U₁ 1) ^ 2) := by ring
      _ = τ * (a 0 * b 1 - a 1 * b 0) := by rw [hU₁_unit, mul_one]
  have htx_U₁ : tx U₁ = 1 := by dsimp only [tx, e₁]; rw [e2_inner]; linarith [hU₁_unit]
  have hty_U₁ : ty U₁ = 0 := by
    dsimp only [ty, e₂]; rw [e2_inner]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have htx_U₂ : tx U₂ = c₁₂ := by dsimp only [tx, e₁]; rw [real_inner_comm, hU12_dot]
  have hty_U₂_pos : 0 < ty U₂ := by
    have hd := hdet_t U₁ U₂; rw [htx_U₁, hty_U₁] at hd; linarith [hτ_det12_pos]
  have hty_U₂ : ty U₂ = s₁₂ := by
    have hn := hnorm_t U₂; rw [hU₂_unit, htx_U₂] at hn
    have hsq : (ty U₂) ^ 2 = s₁₂ ^ 2 := by linarith [hs12_sq]
    exact (sq_eq_sq₀ (le_of_lt hty_U₂_pos) (le_of_lt hs12_pos)).mp hsq
  have htx_W₂ : tx W₂ = c₁₃ := by dsimp only [tx, e₁]; rw [real_inner_comm, hU1W2_dot]
  have hty_W₂_neg : ty W₂ < 0 := by
    have hscale : det2 A₁ A₂ * det2 A₁ B₂ =
        (‖u‖ ^ 2 * ‖v‖ * ‖w‖) * (det2 U₁ U₂ * det2 U₁ W₂) := by
      dsimp only [U₁, U₂, W₂, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hprod_neg : det2 U₁ U₂ * det2 U₁ W₂ < 0 := by
      have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ * ‖w‖ := by positivity
      have hmul_neg : (‖u‖ ^ 2 * ‖v‖ * ‖w‖) * (det2 U₁ U₂ * det2 U₁ W₂) < 0 := by
        rw [← hscale]; exact hopp2
      exact neg_of_mul_neg_right hmul_neg (le_of_lt hpos)
    have hτ_prod : (τ * det2 U₁ U₂) * (τ * det2 U₁ W₂) = det2 U₁ U₂ * det2 U₁ W₂ := by
      calc (τ * det2 U₁ U₂) * (τ * det2 U₁ W₂) = τ ^ 2 * (det2 U₁ U₂ * det2 U₁ W₂) := by ring
        _ = det2 U₁ U₂ * det2 U₁ W₂ := by rw [hτ_sq, one_mul]
    have hτ_detW2_neg : τ * det2 U₁ W₂ < 0 := by
      have h1 : (τ * det2 U₁ U₂) * (τ * det2 U₁ W₂) < 0 := by rw [hτ_prod]; exact hprod_neg
      exact neg_of_mul_neg_right h1 (le_of_lt hτ_det12_pos)
    have hd := hdet_t U₁ W₂; rw [htx_U₁, hty_U₁] at hd; linarith
  have hty_W₂ : ty W₂ = -s₁₃ := by
    have hn := hnorm_t W₂; rw [hW₂_unit, htx_W₂] at hn
    have hsq : (-ty W₂) ^ 2 = s₁₃ ^ 2 := by linarith [hs13_sq]
    linarith [(sq_eq_sq₀ (by linarith) (le_of_lt hs13_pos)).mp hsq]
  have hdot_U2W1 : c₁₂ * tx W₁ + s₁₂ * ty W₁ = c₂₃ := by
    have hi := hinner_t U₂ W₁; rwa [hU2W1_dot, htx_U₂, hty_U₂] at hi
  have hdet_U2W1_pos : 0 < c₁₂ * ty W₁ - s₁₂ * tx W₁ := by
    have hscale : det2 A₂ A₁ * det2 A₂ B₁ =
        (‖v‖ ^ 2 * ‖u‖ * ‖w‖) * (det2 U₂ U₁ * det2 U₂ W₁) := by
      dsimp only [U₁, U₂, W₁, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hprod_neg : det2 U₂ U₁ * det2 U₂ W₁ < 0 := by
      have hpos : 0 < ‖v‖ ^ 2 * ‖u‖ * ‖w‖ := by positivity
      have hmul_neg : (‖v‖ ^ 2 * ‖u‖ * ‖w‖) * (det2 U₂ U₁ * det2 U₂ W₁) < 0 := by
        rw [← hscale]; exact hopp1
      exact neg_of_mul_neg_right hmul_neg (le_of_lt hpos)
    have hanti : det2 U₂ U₁ = -det2 U₁ U₂ := det2_antisymm U₁ U₂
    have hτ_det21_neg : τ * det2 U₂ U₁ < 0 := by rw [hanti]; linarith [hτ_det12_pos]
    have hτ_prod : (τ * det2 U₂ U₁) * (τ * det2 U₂ W₁) = det2 U₂ U₁ * det2 U₂ W₁ := by
      calc (τ * det2 U₂ U₁) * (τ * det2 U₂ W₁) = τ ^ 2 * (det2 U₂ U₁ * det2 U₂ W₁) := by ring
        _ = det2 U₂ U₁ * det2 U₂ W₁ := by rw [hτ_sq, one_mul]
    have hτ_det2W1_pos : 0 < τ * det2 U₂ W₁ := by
      have h1 : (τ * det2 U₂ U₁) * (τ * det2 U₂ W₁) < 0 := by rw [hτ_prod]; exact hprod_neg
      exact pos_of_mul_neg_right h1 (le_of_lt hτ_det21_neg)
    have hd := hdet_t U₂ W₁; rw [htx_U₂, hty_U₂] at hd; linarith
  have hdet_U2W1_eq : c₁₂ * ty W₁ - s₁₂ * tx W₁ = s₂₃ := by
    have hn := hnorm_t W₁; rw [hW₁_unit] at hn
    have hid : (c₁₂ * tx W₁ + s₁₂ * ty W₁) ^ 2 + (c₁₂ * ty W₁ - s₁₂ * tx W₁) ^ 2 =
        (c₁₂ ^ 2 + s₁₂ ^ 2) * ((tx W₁) ^ 2 + (ty W₁) ^ 2) := by ring
    rw [hdot_U2W1, hn, mul_one] at hid
    have hcs1 : c₁₂ ^ 2 + s₁₂ ^ 2 = 1 := by linarith [hs12_sq]
    rw [hcs1] at hid
    have hsq : (c₁₂ * ty W₁ - s₁₂ * tx W₁) ^ 2 = s₂₃ ^ 2 := by linarith [hs23_sq]
    exact (sq_eq_sq₀ (le_of_lt hdet_U2W1_pos) (le_of_lt hs23_pos)).mp hsq
  have htx_W₁ : tx W₁ = c₁₂ * c₂₃ - s₁₂ * s₂₃ := by
    have hcs1 : c₁₂ ^ 2 + s₁₂ ^ 2 = 1 := by linarith [hs12_sq]
    calc tx W₁ = (c₁₂ ^ 2 + s₁₂ ^ 2) * tx W₁ := by rw [hcs1, one_mul]
      _ = c₁₂ * (c₁₂ * tx W₁ + s₁₂ * ty W₁) - s₁₂ * (c₁₂ * ty W₁ - s₁₂ * tx W₁) := by ring
      _ = c₁₂ * c₂₃ - s₁₂ * s₂₃ := by rw [hdot_U2W1, hdet_U2W1_eq]
  intro heq
  have hdiff_eq : α • A₁ + β • B₂ = γ • A₂ + δ • B₁ := by
    have h1 : (Q₀ + α • A₁ + β • B₂) - Q₀ = α • A₁ + β • B₂ := by abel
    have h2 : (Q₀ + γ • A₂ + δ • B₁) - Q₀ = γ • A₂ + δ • B₁ := by abel
    rw [← h1, heq, h2]
  let α' : ℝ := α * ‖u‖
  let β' : ℝ := β * ‖w‖
  let γ' : ℝ := γ * ‖v‖
  let δ' : ℝ := δ * ‖w‖
  have hα'_pos : 0 < α' := mul_pos hα hu_pos
  have hβ'_pos : 0 < β' := mul_pos hβ hw_pos
  have hγ'_pos : 0 < γ' := mul_pos hγ hv_pos
  have hδ'_pos : 0 < δ' := mul_pos hδ hw_pos
  have hunit_eq : α' • U₁ + β' • W₂ = γ' • U₂ + δ' • W₁ := by
    have h1 : α' • U₁ = α • A₁ := by
      dsimp only [α', U₁]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hu_pos), mul_one]
    have h2 : β' • W₂ = β • B₂ := by
      dsimp only [β', W₂]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one]
    have h3 : γ' • U₂ = γ • A₂ := by
      dsimp only [γ', U₂]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hv_pos), mul_one]
    have h4 : δ' • W₁ = δ • B₁ := by
      dsimp only [δ', W₁]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hw_pos), mul_one]
    rw [h1, h2, h3, h4, hdiff_eq]
  have htx_lin : ∀ (r₁ r₂ : ℝ) (z₁ z₂ : E2), tx (r₁ • z₁ + r₂ • z₂) = r₁ * tx z₁ + r₂ * tx z₂ := by
    intro r₁ r₂ z₁ z₂; dsimp only [tx]; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
  have hty_lin : ∀ (r₁ r₂ : ℝ) (z₁ z₂ : E2), ty (r₁ • z₁ + r₂ • z₂) = r₁ * ty z₁ + r₂ * ty z₂ := by
    intro r₁ r₂ z₁ z₂; dsimp only [ty]; rw [inner_add_left, inner_smul_left, inner_smul_left]; simp
  have hxeq : α' * tx U₁ + β' * tx W₂ = γ' * tx U₂ + δ' * tx W₁ := by
    rw [← htx_lin, ← htx_lin, hunit_eq]
  have hyeq : α' * ty U₁ + β' * ty W₂ = γ' * ty U₂ + δ' * ty W₁ := by
    rw [← hty_lin, ← hty_lin, hunit_eq]
  by_cases hy1 : 0 ≤ ty W₁
  · rw [hty_U₁, hty_W₂, hty_U₂] at hyeq
    have hlhs_neg : α' * 0 + β' * (-s₁₃) < 0 := by
      rw [mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hβ'_pos (neg_lt_zero.mpr hs13_pos)
    have hrhs_pos : 0 < γ' * s₁₂ + δ' * ty W₁ :=
      add_pos_of_pos_of_nonneg (mul_pos hγ'_pos hs12_pos) (mul_nonneg (le_of_lt hδ'_pos) hy1)
    linarith
  · push Not at hy1
    have hxlt : tx W₁ < c₁₃ := by
      have hsq_ineq : (c₁₃ - c₁₂ * c₂₃) ^ 2 < (s₁₂ * s₂₃) ^ 2 := by
        have hid : (s₁₂ * s₂₃) ^ 2 - (c₁₃ - c₁₂ * c₂₃) ^ 2 =
            1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by
          calc (s₁₂ * s₂₃) ^ 2 - (c₁₃ - c₁₂ * c₂₃) ^ 2
              = s₁₂ ^ 2 * s₂₃ ^ 2 - (c₁₃ - c₁₂ * c₂₃) ^ 2 := by ring
            _ = (1 - c₁₂ ^ 2) * (1 - c₂₃ ^ 2) - (c₁₃ - c₁₂ * c₂₃) ^ 2 := by rw [hs12_sq, hs23_sq]
            _ = 1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by ring
        linarith
      have habs := abs_lt_of_sq_lt_sq' hsq_ineq (le_of_lt (mul_pos hs12_pos hs23_pos))
      linarith [htx_W₁, habs.1]
    have hW1_norm1 : (tx W₁) ^ 2 + (ty W₁) ^ 2 = 1 := by rw [hnorm_t W₁, hW₁_unit]
    have hcs13_1 : c₁₃ ^ 2 + s₁₃ ^ 2 = 1 := by linarith [hs13_sq]
    have hcross_W2 : 0 < tx W₁ * ty W₂ - ty W₁ * tx W₂ := by
      rw [htx_W₂, hty_W₂]
      linarith [lower_semicircle_cross_pos hW1_norm1 hcs13_1 hy1 hs13_pos hxlt]
    have hcross_U1 : 0 < tx W₁ * ty U₁ - ty W₁ * tx U₁ := by rw [htx_U₁, hty_U₁]; linarith
    have hcross_U2 : tx W₁ * ty U₂ - ty W₁ * tx U₂ < 0 := by
      rw [htx_U₂, hty_U₂]; linarith [hdet_U2W1_eq, hs23_pos]
    have hlhs_pos : 0 <
        tx W₁ * (α' * ty U₁ + β' * ty W₂) - ty W₁ * (α' * tx U₁ + β' * tx W₂) := by
      have hid : tx W₁ * (α' * ty U₁ + β' * ty W₂) - ty W₁ * (α' * tx U₁ + β' * tx W₂) =
          α' * (tx W₁ * ty U₁ - ty W₁ * tx U₁) + β' * (tx W₁ * ty W₂ - ty W₁ * tx W₂) := by ring
      rw [hid]
      exact add_pos (mul_pos hα'_pos hcross_U1) (mul_pos hβ'_pos hcross_W2)
    have hrhs_neg :
        tx W₁ * (γ' * ty U₂ + δ' * ty W₁) - ty W₁ * (γ' * tx U₂ + δ' * tx W₁) < 0 := by
      have hid : tx W₁ * (γ' * ty U₂ + δ' * ty W₁) - ty W₁ * (γ' * tx U₂ + δ' * tx W₁) =
          γ' * (tx W₁ * ty U₂ - ty W₁ * tx U₂) := by ring
      rw [hid]
      exact mul_neg_of_pos_of_neg hγ'_pos hcross_U2
    rw [hxeq, hyeq] at hlhs_pos
    linarith

private lemma base_lateral_disjoint
    {A_j A_k A_r B_r : E2}
    (hopp : det2 (A_k - A_j) (A_r - A_j) * det2 (A_k - A_j) (B_r - A_j) < 0)
    {c_k1 c_r1 c_k2 c_32 : ℝ} (hr1 : 0 < c_r1) (h32 : 0 < c_32) :
    A_j + c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) ≠
      A_j + c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by
  intro heq
  have hsub : c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) =
      c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by
    have h1 : (A_j + c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j)) - A_j =
        c_k1 • (A_k - A_j) + c_r1 • (A_r - A_j) := by abel
    have h2 : (A_j + c_k2 • (A_k - A_j) + c_32 • (B_r - A_j)) - A_j =
        c_k2 • (A_k - A_j) + c_32 • (B_r - A_j) := by abel
    rw [← h1, heq, h2]
  have hself : det2 (A_k - A_j) (A_k - A_j) = 0 := by simp only [det2]; ring
  have hd := congrArg (det2 (A_k - A_j)) hsub
  simp only [det2_lin_right, hself, mul_zero, zero_add] at hd
  have hprod : (c_r1 * det2 (A_k - A_j) (A_r - A_j)) * (c_32 * det2 (A_k - A_j) (B_r - A_j)) =
      (c_r1 * c_32) * (det2 (A_k - A_j) (A_r - A_j) * det2 (A_k - A_j) (B_r - A_j)) := by ring
  have hneg : (c_r1 * det2 (A_k - A_j) (A_r - A_j)) * (c_32 * det2 (A_k - A_j) (B_r - A_j)) < 0 := by
    rw [hprod]; exact mul_neg_of_pos_of_neg (mul_pos hr1 h32) hopp
  rw [hd] at hneg
  nlinarith

private lemma hinge_dist_strict
    {q₀ q₁ q₂ q₃ : E3} {Q₀ Q₁ Q₂ Q₃ : E2}
    (hlin : LinearIndependent ℝ ![q₁ - q₀, q₂ - q₀, q₃ - q₀])
    (hd10 : dist Q₁ Q₀ = dist q₁ q₀)
    (hd20 : dist Q₂ Q₀ = dist q₂ q₀)
    (hd21 : dist Q₂ Q₁ = dist q₂ q₁)
    (hd30 : dist Q₃ Q₀ = dist q₃ q₀)
    (hd31 : dist Q₃ Q₁ = dist q₃ q₁)
    (hopp : det2 (Q₁ - Q₀) (Q₂ - Q₀) * det2 (Q₁ - Q₀) (Q₃ - Q₀) < 0) :
    dist q₃ q₂ < dist Q₃ Q₂ := by
  set u : E3 := q₁ - q₀
  set v : E3 := q₂ - q₀
  set w : E3 := q₃ - q₀
  obtain ⟨hu_pos, hv_pos, hw_pos, hc12_lt, hc13_lt, _, hgram⟩ := gram_three_pos hlin
  set uh : E3 := ‖u‖⁻¹ • u
  set vh : E3 := ‖v‖⁻¹ • v
  set wh : E3 := ‖w‖⁻¹ • w
  set c₁₂ : ℝ := ⟪uh, vh⟫
  set c₁₃ : ℝ := ⟪uh, wh⟫
  set c₂₃ : ℝ := ⟪vh, wh⟫
  set s₁₂ : ℝ := √(1 - c₁₂ ^ 2)
  set s₁₃ : ℝ := √(1 - c₁₃ ^ 2)
  have hs12_pos : 0 < s₁₂ := Real.sqrt_pos.mpr (by linarith)
  have hs13_pos : 0 < s₁₃ := Real.sqrt_pos.mpr (by linarith)
  have hs12_sq : s₁₂ ^ 2 = 1 - c₁₂ ^ 2 := Real.sq_sqrt (by linarith)
  have hs13_sq : s₁₃ ^ 2 = 1 - c₁₃ ^ 2 := Real.sq_sqrt (by linarith)
  set A₁ : E2 := Q₁ - Q₀
  set A₂ : E2 := Q₂ - Q₀
  set A₃ : E2 := Q₃ - Q₀
  have hA₁_norm : ‖A₁‖ = ‖u‖ := by simpa only [dist_eq_norm, A₁, u] using hd10
  have hA₂_norm : ‖A₂‖ = ‖v‖ := by simpa only [dist_eq_norm, A₂, v] using hd20
  have hA₃_norm : ‖A₃‖ = ‖w‖ := by simpa only [dist_eq_norm, A₃, w] using hd30
  have hA₂₁_norm : ‖A₂ - A₁‖ = ‖v - u‖ := by
    have h1 : A₂ - A₁ = Q₂ - Q₁ := by dsimp only [A₁, A₂]; abel
    have h2 : v - u = q₂ - q₁ := by dsimp only [u, v]; abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hd21
  have hA₃₁_norm : ‖A₃ - A₁‖ = ‖w - u‖ := by
    have h1 : A₃ - A₁ = Q₃ - Q₁ := by dsimp only [A₁, A₃]; abel
    have h2 : w - u = q₃ - q₁ := by dsimp only [u, w]; abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hd31
  have hinn12 : ⟪A₁, A₂⟫ = ⟪u, v⟫ := pair_inner_from_dists hA₁_norm hA₂_norm hA₂₁_norm
  have hinn13 : ⟪A₁, A₃⟫ = ⟪u, w⟫ := pair_inner_from_dists hA₁_norm hA₃_norm hA₃₁_norm
  let U₁ : E2 := ‖u‖⁻¹ • A₁
  let U₂ : E2 := ‖v‖⁻¹ • A₂
  let U₃ : E2 := ‖w‖⁻¹ • A₃
  have hU₁_unit : (U₁ 0) ^ 2 + (U₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu_pos)),
        hA₁_norm, inv_mul_cancel₀ (ne_of_gt hu_pos), one_pow]
  have hU₂_unit : (U₂ 0) ^ 2 + (U₂ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)),
        hA₂_norm, inv_mul_cancel₀ (ne_of_gt hv_pos), one_pow]
  have hU₃_unit : (U₃ 0) ^ 2 + (U₃ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw_pos)),
        hA₃_norm, inv_mul_cancel₀ (ne_of_gt hw_pos), one_pow]
  have hU12_dot : ⟪U₁, U₂⟫ = c₁₂ := by
    dsimp only [U₁, U₂, c₁₂, uh, vh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn12]
  have hU13_dot : ⟪U₁, U₃⟫ = c₁₃ := by
    dsimp only [U₁, U₃, c₁₃, uh, wh]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hinn13]
  have hid_lagrange : ∀ z : E2, (⟪U₁, z⟫) ^ 2 + (det2 U₁ z) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    intro z
    rw [e2_inner]
    dsimp only [det2]
    calc (U₁ 0 * z 0 + U₁ 1 * z 1) ^ 2 + (U₁ 0 * z 1 - U₁ 1 * z 0) ^ 2
        = ((U₁ 0) ^ 2 + (U₁ 1) ^ 2) * ((z 0) ^ 2 + (z 1) ^ 2) := by ring
      _ = (z 0) ^ 2 + (z 1) ^ 2 := by rw [hU₁_unit, one_mul]
  have hid_prod : ⟪U₂, U₃⟫ = ⟪U₁, U₂⟫ * ⟪U₁, U₃⟫ + det2 U₁ U₂ * det2 U₁ U₃ := by
    rw [e2_inner, e2_inner, e2_inner]
    dsimp only [det2]
    calc U₂ 0 * U₃ 0 + U₂ 1 * U₃ 1
        = ((U₁ 0) ^ 2 + (U₁ 1) ^ 2) * (U₂ 0 * U₃ 0 + U₂ 1 * U₃ 1) := by rw [hU₁_unit, one_mul]
      _ = (U₁ 0 * U₂ 0 + U₁ 1 * U₂ 1) * (U₁ 0 * U₃ 0 + U₁ 1 * U₃ 1) +
          (U₁ 0 * U₂ 1 - U₁ 1 * U₂ 0) * (U₁ 0 * U₃ 1 - U₁ 1 * U₃ 0) := by ring
  have hdet2_sq : (det2 U₁ U₂) ^ 2 = s₁₂ ^ 2 := by
    have h := hid_lagrange U₂
    rw [hU₂_unit, hU12_dot] at h
    linarith [hs12_sq]
  have hdet3_sq : (det2 U₁ U₃) ^ 2 = s₁₃ ^ 2 := by
    have h := hid_lagrange U₃
    rw [hU₃_unit, hU13_dot] at h
    linarith [hs13_sq]
  have hprod_neg : det2 U₁ U₂ * det2 U₁ U₃ < 0 := by
    have hscale : det2 A₁ A₂ * det2 A₁ A₃ =
        (‖u‖ ^ 2 * ‖v‖ * ‖w‖) * (det2 U₁ U₂ * det2 U₁ U₃) := by
      dsimp only [U₁, U₂, U₃, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu_pos, ne_of_gt hv_pos, ne_of_gt hw_pos]
    have hpos : 0 < ‖u‖ ^ 2 * ‖v‖ * ‖w‖ := by positivity
    rw [hscale] at hopp
    exact neg_of_mul_neg_right hopp (le_of_lt hpos)
  have hprod_eq : det2 U₁ U₂ * det2 U₁ U₃ = -(s₁₂ * s₁₃) := by
    have hsq : (-(det2 U₁ U₂ * det2 U₁ U₃)) ^ 2 = (s₁₂ * s₁₃) ^ 2 := by
      calc (-(det2 U₁ U₂ * det2 U₁ U₃)) ^ 2
          = (det2 U₁ U₂) ^ 2 * (det2 U₁ U₃) ^ 2 := by ring
        _ = (s₁₂ * s₁₃) ^ 2 := by rw [hdet2_sq, hdet3_sq]; ring
    have h1 := (sq_eq_sq₀ (by linarith) (le_of_lt (mul_pos hs12_pos hs13_pos))).mp hsq
    linarith
  have hU23_dot : ⟪U₂, U₃⟫ = c₁₂ * c₁₃ - s₁₂ * s₁₃ := by
    rw [hid_prod, hU12_dot, hU13_dot, hprod_eq]; ring
  have hdot_lt : ⟪U₂, U₃⟫ < c₂₃ := by
    have hsq_ineq : (c₂₃ - c₁₂ * c₁₃) ^ 2 < (s₁₂ * s₁₃) ^ 2 := by
      have hid : (s₁₂ * s₁₃) ^ 2 - (c₂₃ - c₁₂ * c₁₃) ^ 2 =
          1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by
        calc (s₁₂ * s₁₃) ^ 2 - (c₂₃ - c₁₂ * c₁₃) ^ 2
            = s₁₂ ^ 2 * s₁₃ ^ 2 - (c₂₃ - c₁₂ * c₁₃) ^ 2 := by ring
          _ = (1 - c₁₂ ^ 2) * (1 - c₁₃ ^ 2) - (c₂₃ - c₁₂ * c₁₃) ^ 2 := by rw [hs12_sq, hs13_sq]
          _ = 1 - c₁₂ ^ 2 - c₁₃ ^ 2 - c₂₃ ^ 2 + 2 * c₁₂ * c₁₃ * c₂₃ := by ring
      linarith
    have habs := abs_lt_of_sq_lt_sq' hsq_ineq (le_of_lt (mul_pos hs12_pos hs13_pos))
    linarith [hU23_dot, habs.1]
  have hinn_2d_lt : ⟪A₂, A₃⟫ < ⟪v, w⟫ := by
    have h1 : ⟪A₂, A₃⟫ = ‖v‖ * ‖w‖ * ⟪U₂, U₃⟫ := by
      dsimp only [U₂, U₃]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hv_pos, ne_of_gt hw_pos]
    have h2 : ⟪v, w⟫ = ‖v‖ * ‖w‖ * c₂₃ := by
      dsimp only [c₂₃, vh, wh]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hv_pos, ne_of_gt hw_pos]
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hdot_lt (mul_pos hv_pos hw_pos)
  have hsq_lt : ‖w - v‖ ^ 2 < ‖A₃ - A₂‖ ^ 2 := by
    have hwv := norm_sub_sq_real w v
    have hA32 := norm_sub_sq_real A₃ A₂
    rw [hwv, hA32, hA₃_norm, hA₂_norm, real_inner_comm v w, real_inner_comm A₂ A₃]
    linarith only [hinn_2d_lt]
  have hsub2d : Q₃ - Q₂ = A₃ - A₂ := by dsimp only [A₃, A₂]; abel
  have hsub3d : q₃ - q₂ = w - v := by dsimp only [w, v]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub2d, hsub3d]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (A₃ - A₂)) hsq_lt

private noncomputable def uAngle (x y : E3) : ℝ :=
  Real.arccos ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫

private lemma uAngle_symm (x y : E3) : uAngle x y = uAngle y x := by
  dsimp only [uAngle]; rw [real_inner_comm]

private lemma abs_lt_one_of_sq_lt_one {c : ℝ} (h : c ^ 2 < 1) : -1 < c ∧ c < 1 :=
  abs_lt_of_sq_lt_sq' (show c ^ 2 < 1 ^ 2 by linarith) zero_le_one

private lemma uAngle_bounds {x y : E3} (hlin : LinearIndependent ℝ ![x, y]) :
    0 < uAngle x y ∧ uAngle x y < Real.pi ∧
    (⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫) ^ 2 < 1 := by
  obtain ⟨hx_pos, hy_pos, hcs⟩ := cauchy_strict_of_linIndep hlin
  set c : ℝ := ⟪‖x‖⁻¹ • x, ‖y‖⁻¹ • y⟫
  have hc_sq : c ^ 2 < 1 := by
    have h1 : c ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) = ⟪y, x⟫ ^ 2 := by
      dsimp only [c]
      rw [inner_smul_left, inner_smul_right, real_inner_comm x y]
      simp only [conj_trivial]
      field_simp [ne_of_gt hx_pos, ne_of_gt hy_pos]
    have hxy_pos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 := by positivity
    nlinarith
  have habs : -1 < c ∧ c < 1 := abs_lt_one_of_sq_lt_one hc_sq
  have hc_gt : -1 < c := habs.1
  have hc_lt : c < 1 := habs.2
  refine ⟨?_, ?_, hc_sq⟩
  · exact Real.arccos_pos.mpr hc_lt
  · exact Real.arccos_lt_pi.mpr hc_gt

private lemma arccos_triangle_strict {a b c : E3}
    (hlin : LinearIndependent ℝ ![a, b, c]) :
    uAngle a c < uAngle a b + uAngle b c := by
  have hlin_bac : LinearIndependent ℝ ![b, a, c] := by
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have heq : ![b, a, c] = ![a, b, c] ∘ e := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp e e.injective
  obtain ⟨_, _, _, hc12_lt, hc13_lt, hc23_lt, hgram⟩ := gram_three_pos hlin_bac
  set ah : E3 := ‖a‖⁻¹ • a
  set bh : E3 := ‖b‖⁻¹ • b
  set ch : E3 := ‖c‖⁻¹ • c
  have hlin_ab : LinearIndependent ℝ ![a, b] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 1], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![a, b] = ![a, b, c] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_bc : LinearIndependent ℝ ![b, c] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![1, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![b, c] = ![a, b, c] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_ac : LinearIndependent ℝ ![a, c] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![a, c] = ![a, b, c] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hb_ab := uAngle_bounds hlin_ab
  have hb_bc := uAngle_bounds hlin_bc
  have hb_ac := uAngle_bounds hlin_ac
  by_cases hsum_pi : Real.pi ≤ uAngle a b + uAngle b c
  · linarith [hb_ac.2.1]
  · push Not at hsum_pi
    set c₁₂ : ℝ := ⟪bh, ah⟫
    set c₁₃ : ℝ := ⟪bh, ch⟫
    set c₂₃ : ℝ := ⟪ah, ch⟫
    have hc12_abs := abs_lt_one_of_sq_lt_one hc12_lt
    have hc13_abs := abs_lt_one_of_sq_lt_one hc13_lt
    have hc23_abs := abs_lt_one_of_sq_lt_one hc23_lt
    have hcos_sum : Real.cos (uAngle a b + uAngle b c) =
        c₁₂ * c₁₃ - √(1 - c₁₂ ^ 2) * √(1 - c₁₃ ^ 2) := by
      rw [uAngle_symm a b, Real.cos_add]
      dsimp only [uAngle]
      rw [Real.cos_arccos (le_of_lt hc12_abs.1) (le_of_lt hc12_abs.2),
          Real.cos_arccos (le_of_lt hc13_abs.1) (le_of_lt hc13_abs.2),
          Real.sin_arccos, Real.sin_arccos]
    have hs_pos : 0 < √(1 - c₁₂ ^ 2) * √(1 - c₁₃ ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))
    have hsq_ineq : (c₂₃ - c₁₂ * c₁₃) ^ 2 < (√(1 - c₁₂ ^ 2) * √(1 - c₁₃ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      linarith
    have habs := abs_lt_of_sq_lt_sq' hsq_ineq (le_of_lt hs_pos)
    have hcos_ac : Real.cos (uAngle a c) = c₂₃ := by
      dsimp only [uAngle, c₂₃, ah, ch]
      exact Real.cos_arccos (le_of_lt hc23_abs.1) (le_of_lt hc23_abs.2)
    have hcos_lt : Real.cos (uAngle a b + uAngle b c) < Real.cos (uAngle a c) := by
      rw [hcos_sum, hcos_ac]
      linarith [habs.1]
    by_contra hle
    push Not at hle
    have hmem1 : uAngle a b + uAngle b c ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [hb_ab.1, hb_bc.1], le_of_lt hsum_pi⟩
    have hmem2 : uAngle a c ∈ Set.Icc 0 Real.pi :=
      ⟨le_of_lt hb_ac.1, le_of_lt hb_ac.2.1⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hcos_lt; exact lt_irrefl _ hcos_lt
    · exact not_le_of_gt hcos_lt (le_of_lt (Real.strictAntiOn_cos hmem1 hmem2 hlt))

private lemma arccos_pos_comb {a b : E3}
    (hlin : LinearIndependent ℝ ![a, b]) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    uAngle a (s • a + t • b) + uAngle (s • a + t • b) b = uAngle a b := by
  obtain ⟨ha_pos, hb_pos, _⟩ := cauchy_strict_of_linIndep hlin
  obtain ⟨_, _, hc_sq⟩ := uAngle_bounds hlin
  set ah : E3 := ‖a‖⁻¹ • a
  set bh : E3 := ‖b‖⁻¹ • b
  set c : ℝ := ⟪ah, bh⟫
  have hah1 : ⟪ah, ah⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ha_pos)),
        inv_mul_cancel₀ (ne_of_gt ha_pos), one_pow]
  have hbh1 : ⟪bh, bh⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hb_pos)),
        inv_mul_cancel₀ (ne_of_gt hb_pos), one_pow]
  set r : E3 := s • a + t • b
  let s' : ℝ := s * ‖a‖
  let t' : ℝ := t * ‖b‖
  have hs'_pos : 0 < s' := mul_pos hs ha_pos
  have ht'_pos : 0 < t' := mul_pos ht hb_pos
  have hr_eq : r = s' • ah + t' • bh := by
    dsimp only [r, s', t', ah, bh]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt ha_pos), mul_one,
        smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hb_pos), mul_one]
  have hlin_ar : LinearIndependent ℝ ![a, r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, r] at hg
    have hcomb : ∑ k : Fin 2, (![g 0 + g 1 * s, g 1 * t] k) • (![a, b] k) = 0 := by
      rw [Fin.sum_univ_two]
      change (g 0 + g 1 * s) • a + (g 1 * t) • b = 0
      rw [add_smul, mul_smul, mul_smul, add_assoc]
      simpa [smul_add] using hg
    have h1 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 + g 1 * s, g 1 * t] hcomb 1
    have h0 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 + g 1 * s, g 1 * t] hcomb 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt ht)
    have hg0 : g 0 = 0 := by rw [hg1, zero_mul, add_zero] at h0; exact h0
    fin_cases i <;> assumption
  have hlin_rb : LinearIndependent ℝ ![r, b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, r] at hg
    have hcomb : ∑ k : Fin 2, (![g 0 * s, g 0 * t + g 1] k) • (![a, b] k) = 0 := by
      rw [Fin.sum_univ_two]
      change (g 0 * s) • a + (g 0 * t + g 1) • b = 0
      rw [add_smul, mul_smul, mul_smul, ← add_assoc]
      simpa [smul_add] using hg
    have h0 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 * s, g 0 * t + g 1] hcomb 0
    have h1 := (Fintype.linearIndependent_iff.mp hlin) ![g 0 * s, g 0 * t + g 1] hcomb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hs)
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, zero_add] at h1; exact h1
    fin_cases i <;> assumption
  obtain ⟨hθ₁_pos, hθ₁_lt, hc₁_sq⟩ := uAngle_bounds hlin_ar
  obtain ⟨hθ₂_pos, hθ₂_lt, hc₂_sq⟩ := uAngle_bounds hlin_rb
  set R : ℝ := ‖r‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (fun h0 => hlin_ar.ne_zero (1 : Fin 2) (by simpa [r] using h0))
  have hR_sq : R ^ 2 = s' ^ 2 + 2 * s' * t' * c + t' ^ 2 := by
    dsimp only [R]
    rw [← real_inner_self_eq_norm_sq, hr_eq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      conj_trivial, hah1, hbh1, real_inner_comm ah bh]
    dsimp only [c]
    ring
  set rh : E3 := R⁻¹ • r
  set c₁ : ℝ := ⟪ah, rh⟫
  set c₂ : ℝ := ⟪rh, bh⟫
  have hc₁_eq : c₁ = R⁻¹ * (s' + t' * c) := by
    calc c₁ = ⟪ah, R⁻¹ • (s' • ah + t' • bh)⟫ := by dsimp only [c₁, rh]; rw [hr_eq]
      _ = R⁻¹ * (s' * ⟪ah, ah⟫ + t' * ⟪ah, bh⟫) := by
            rw [inner_smul_right, inner_add_right, inner_smul_right ah ah s',
                inner_smul_right ah bh t']
      _ = R⁻¹ * (s' + t' * c) := by rw [hah1]; dsimp only [c]; ring
  have hc₂_eq : c₂ = R⁻¹ * (s' * c + t') := by
    calc c₂ = ⟪R⁻¹ • (s' • ah + t' • bh), bh⟫ := by dsimp only [c₂, rh]; rw [hr_eq]
      _ = R⁻¹ * (s' * ⟪ah, bh⟫ + t' * ⟪bh, bh⟫) := by
            rw [inner_smul_left, inner_add_left, inner_smul_left ah bh s',
                inner_smul_left bh bh t']
            simp only [conj_trivial]
      _ = R⁻¹ * (s' * c + t') := by rw [hbh1]; dsimp only [c]; ring
  set sc : ℝ := √(1 - c ^ 2)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by linarith)
  have hsc_sq : sc ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hs₁_eq : √(1 - c₁ ^ 2) = R⁻¹ * t' * sc := by
    have hsq : 1 - c₁ ^ 2 = (R⁻¹ * t' * sc) ^ 2 := by
      rw [hc₁_eq]
      calc 1 - (R⁻¹ * (s' + t' * c)) ^ 2
          = R⁻¹ ^ 2 * (R ^ 2 - (s' + t' * c) ^ 2) := by
              field_simp [ne_of_gt hR_pos]
        _ = R⁻¹ ^ 2 * (t' ^ 2 * (1 - c ^ 2)) := by rw [hR_sq]; ring
        _ = (R⁻¹ * t' * sc) ^ 2 := by rw [← hsc_sq]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hs₂_eq : √(1 - c₂ ^ 2) = R⁻¹ * s' * sc := by
    have hsq : 1 - c₂ ^ 2 = (R⁻¹ * s' * sc) ^ 2 := by
      rw [hc₂_eq]
      calc 1 - (R⁻¹ * (s' * c + t')) ^ 2
          = R⁻¹ ^ 2 * (R ^ 2 - (s' * c + t') ^ 2) := by
              field_simp [ne_of_gt hR_pos]
        _ = R⁻¹ ^ 2 * (s' ^ 2 * (1 - c ^ 2)) := by rw [hR_sq]; ring
        _ = (R⁻¹ * s' * sc) ^ 2 := by rw [← hsc_sq]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hc₁_abs := abs_lt_one_of_sq_lt_one hc₁_sq
  have hc₂_abs := abs_lt_one_of_sq_lt_one hc₂_sq
  have hcos_sum : Real.cos (uAngle a r + uAngle r b) = c := by
    rw [Real.cos_add]
    dsimp only [uAngle]
    change Real.cos (Real.arccos c₁) * Real.cos (Real.arccos c₂) -
      Real.sin (Real.arccos c₁) * Real.sin (Real.arccos c₂) = c
    rw [Real.cos_arccos (le_of_lt hc₁_abs.1) (le_of_lt hc₁_abs.2),
        Real.cos_arccos (le_of_lt hc₂_abs.1) (le_of_lt hc₂_abs.2),
        Real.sin_arccos, Real.sin_arccos, hs₁_eq, hs₂_eq, hc₁_eq, hc₂_eq]
    have hnum : (s' + t' * c) * (s' * c + t') - t' * s' * sc ^ 2 = c * R ^ 2 := by
      rw [hsc_sq, hR_sq]; ring
    calc R⁻¹ * (s' + t' * c) * (R⁻¹ * (s' * c + t')) - R⁻¹ * t' * sc * (R⁻¹ * s' * sc)
        = R⁻¹ ^ 2 * ((s' + t' * c) * (s' * c + t') - t' * s' * sc ^ 2) := by ring
      _ = R⁻¹ ^ 2 * (c * R ^ 2) := by rw [hnum]
      _ = c := by field_simp [ne_of_gt hR_pos]
  have hsin_sum_pos : 0 < Real.sin (uAngle a r + uAngle r b) := by
    rw [Real.sin_add]
    dsimp only [uAngle]
    change 0 < Real.sin (Real.arccos c₁) * Real.cos (Real.arccos c₂) +
      Real.cos (Real.arccos c₁) * Real.sin (Real.arccos c₂)
    rw [Real.cos_arccos (le_of_lt hc₁_abs.1) (le_of_lt hc₁_abs.2),
        Real.cos_arccos (le_of_lt hc₂_abs.1) (le_of_lt hc₂_abs.2),
        Real.sin_arccos, Real.sin_arccos, hs₁_eq, hs₂_eq, hc₁_eq, hc₂_eq]
    have hval : R⁻¹ * t' * sc * (R⁻¹ * (s' * c + t')) +
        R⁻¹ * (s' + t' * c) * (R⁻¹ * s' * sc) = sc := by
      have hnum : t' * (s' * c + t') + (s' + t' * c) * s' = R ^ 2 := by
        rw [hR_sq]; ring
      calc R⁻¹ * t' * sc * (R⁻¹ * (s' * c + t')) + R⁻¹ * (s' + t' * c) * (R⁻¹ * s' * sc)
          = sc * (R⁻¹ ^ 2 * (t' * (s' * c + t') + (s' + t' * c) * s')) := by ring
        _ = sc * (R⁻¹ ^ 2 * R ^ 2) := by rw [hnum]
        _ = sc := by field_simp [ne_of_gt hR_pos]
    rw [hval]
    exact hsc_pos
  have hsum_le_pi : uAngle a r + uAngle r b ≤ Real.pi := by
    by_contra hgt
    push Not at hgt
    have hnonneg : 0 ≤ Real.sin ((uAngle a r + uAngle r b) - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ₁_lt, hθ₂_lt])
    rw [Real.sin_sub_pi] at hnonneg
    linarith
  calc uAngle a r + uAngle r b
      = Real.arccos (Real.cos (uAngle a r + uAngle r b)) :=
          (Real.arccos_cos (by linarith [hθ₁_pos, hθ₂_pos]) hsum_le_pi).symm
    _ = uAngle a b := by rw [hcos_sum]; rfl

private lemma deg4_convex_unfold_props
    {u₁ u₂ u₃ u₄ : E3} {V₁ V₃ V₄ W : E2}
    (hlin : LinearIndependent ℝ ![u₁, u₂, u₃])
    {α₁ α₂ β₃ β₄ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₃ : 0 < β₃) (hβ₄ : 0 < β₄)
    (hrad : β₃ • u₃ + β₄ • u₄ = α₁ • u₁ + α₂ • u₂)
    (hV₁_norm : ‖V₁‖ = ‖u₁‖)
    (hV₃_norm : ‖V₃‖ = ‖u₃‖)
    (hV₄_norm : ‖V₄‖ = ‖u₄‖)
    (hW_norm : ‖W‖ = ‖u₂‖)
    (hdot13 : ⟪V₁, V₃⟫ = ⟪u₁, u₃⟫)
    (hdot14 : ⟪V₁, V₄⟫ = ⟪u₁, u₄⟫)
    (hdot32 : ⟪V₃, W⟫ = ⟪u₃, u₂⟫)
    (hdet13 : 0 < det2 V₁ V₃)
    (hdet14 : det2 V₁ V₄ < 0)
    (hdet32 : 0 < det2 V₃ W) :
    ‖u₄ - u₂‖ < ‖V₄ - W‖ ∧ (0 ≤ det2 V₁ W ∨ 0 < det2 W V₄) := by
  have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr (fun h => hlin.ne_zero (0 : Fin 3) (by simpa using h))
  have hu₂_pos : 0 < ‖u₂‖ := norm_pos_iff.mpr (fun h => hlin.ne_zero (1 : Fin 3) (by simpa using h))
  have hu₃_pos : 0 < ‖u₃‖ := norm_pos_iff.mpr (fun h => hlin.ne_zero (2 : Fin 3) (by simpa using h))
  have hu₄_eq : u₄ = β₄⁻¹ • (α₁ • u₁ + α₂ • u₂ - β₃ • u₃) := by
    have h1 : β₄ • u₄ = α₁ • u₁ + α₂ • u₂ - β₃ • u₃ := by
      calc β₄ • u₄ = (β₃ • u₃ + β₄ • u₄) - β₃ • u₃ := by abel
        _ = α₁ • u₁ + α₂ • u₂ - β₃ • u₃ := by rw [hrad]
    rw [← h1, inv_smul_smul₀ (ne_of_gt hβ₄)]
  have hlin124 : LinearIndependent ℝ ![u₁, u₂, u₄] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    change g 0 • u₁ + g 1 • u₂ + g 2 • u₄ = 0 at hg
    rw [hu₄_eq, smul_smul] at hg
    set c : ℝ := g 2 * β₄⁻¹
    have hcomb : ∑ k : Fin 3, (![g 0 + c * α₁, g 1 + c * α₂, -(c * β₃)] k) • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change (g 0 + c * α₁) • u₁ + (g 1 + c * α₂) • u₂ + -(c * β₃) • u₃ = 0
      simp only [add_smul, mul_smul, neg_smul, smul_sub, smul_add] at hg ⊢
      rw [← hg]; abel
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 0
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    change -(c * β₃) = 0 at h2
    have hc0 : c = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right (ne_of_gt hβ₃)
    have hg2 : g 2 = 0 := (mul_eq_zero.mp hc0).resolve_right (inv_ne_zero (ne_of_gt hβ₄))
    have hg0 : g 0 = 0 := by rw [hc0, zero_mul, add_zero] at h0; exact h0
    have hg1 : g 1 = 0 := by rw [hc0, zero_mul, add_zero] at h1; exact h1
    fin_cases i <;> assumption
  have hu₄_pos : 0 < ‖u₄‖ := norm_pos_iff.mpr (fun h => hlin124.ne_zero (2 : Fin 3) (by simpa using h))
  -- Lower bound: δ < α + β + γ
  set α : ℝ := uAngle u₃ u₂
  set β : ℝ := uAngle u₁ u₃
  set γ : ℝ := uAngle u₁ u₄
  set δ : ℝ := uAngle u₂ u₄
  have hlin132 : LinearIndependent ℝ ![u₁, u₃, u₂] := by
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
    have heq : ![u₁, u₃, u₂] = ![u₁, u₂, u₃] ∘ e := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp e e.injective
  have hlin214 : LinearIndependent ℝ ![u₂, u₁, u₄] := by
    let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have heq : ![u₂, u₁, u₄] = ![u₁, u₂, u₄] ∘ e := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin124.comp e e.injective
  have hlow1 : uAngle u₁ u₂ < β + α := arccos_triangle_strict hlin132
  have hlow2 : δ < uAngle u₁ u₂ + γ := by
    have := arccos_triangle_strict hlin214
    rwa [uAngle_symm u₂ u₁] at this
  have hδ_lt_sum : δ < α + β + γ := by linarith
  -- Upper bound: α + β + γ + δ < 2 * π via r = α₁ • u₁ + β₄ • (-u₄) = β₃ • u₃ - α₂ • u₂
  let r : E3 := α₁ • u₁ + β₄ • (-u₄)
  have hr_alt : r + α₂ • u₂ = β₃ • u₃ := by
    dsimp only [r]
    rw [smul_neg]
    calc α₁ • u₁ + -(β₄ • u₄) + α₂ • u₂
        = (α₁ • u₁ + α₂ • u₂) - β₄ • u₄ := by abel
      _ = (β₃ • u₃ + β₄ • u₄) - β₄ • u₄ := by rw [← hrad]
      _ = β₃ • u₃ := by abel
  have hr_eq2 : r = β₃ • u₃ - α₂ • u₂ := by
    calc r = (r + α₂ • u₂) - α₂ • u₂ := by abel
      _ = β₃ • u₃ - α₂ • u₂ := by rw [hr_alt]
  have hlin_u1_nu4 : LinearIndependent ℝ ![u₁, -u₄] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have hcomb : ∑ k : Fin 3, (![g 0, (0 : ℝ), -g 1] k) • (![u₁, u₂, u₄] k) = 0 := by
      rw [Fin.sum_univ_three]
      change g 0 • u₁ + (0 : ℝ) • u₂ + (-g 1) • u₄ = 0
      rw [zero_smul, add_zero, neg_smul, ← smul_neg]
      exact hg
    have h0 := (Fintype.linearIndependent_iff.mp hlin124) _ hcomb 0
    have h2 := (Fintype.linearIndependent_iff.mp hlin124) _ hcomb 2
    simp only [Matrix.cons_val_zero] at h0
    change -g 1 = 0 at h2
    have hg1 : g 1 = 0 := neg_eq_zero.mp h2
    fin_cases i <;> assumption
  have hlin_r_u2 : LinearIndependent ℝ ![r, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    rw [hr_eq2] at hg
    have hcomb : ∑ k : Fin 3, (![(0 : ℝ), g 1 - g 0 * α₂, g 0 * β₃] k) • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change (0 : ℝ) • u₁ + (g 1 - g 0 * α₂) • u₂ + (g 0 * β₃) • u₃ = 0
      rw [zero_smul, zero_add, sub_smul, mul_smul, mul_smul]
      rw [← hg, smul_sub, smul_smul, smul_smul]; abel
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    change g 0 * β₃ = 0 at h2
    simp only [Matrix.cons_val_one] at h1
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h2).resolve_right (ne_of_gt hβ₃)
    have hg1 : g 1 = 0 := by rw [hg0, zero_mul, sub_zero] at h1; exact h1
    fin_cases i <;> assumption
  have hlin_u1_r_u3 : LinearIndependent ℝ ![u₁, r, u₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    change g 0 • u₁ + g 1 • r + g 2 • u₃ = 0 at hg
    rw [hr_eq2] at hg
    have hcomb : ∑ k : Fin 3, (![g 0, -(g 1 * α₂), g 1 * β₃ + g 2] k) • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change g 0 • u₁ + -(g 1 * α₂) • u₂ + (g 1 * β₃ + g 2) • u₃ = 0
      simp only [add_smul, neg_smul, smul_sub, smul_smul] at hg ⊢
      rw [← hg]; abel
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 0
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    change g 1 * β₃ + g 2 = 0 at h2
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right (ne_of_gt hα₂)
    have hg2 : g 2 = 0 := by rw [hg1, zero_mul, zero_add] at h2; exact h2
    fin_cases i <;> assumption
  have hlin_r_nu4_u2 : LinearIndependent ℝ ![r, -u₄, u₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    change g 0 • r + g 1 • (-u₄) + g 2 • u₂ = 0 at hg
    have hnu4 : -u₄ = β₄⁻¹ • (r - α₁ • u₁) := by
      have h1 : β₄ • (-u₄) = r - α₁ • u₁ := by dsimp only [r]; abel
      rw [← h1, inv_smul_smul₀ (ne_of_gt hβ₄)]
    rw [hnu4, smul_smul] at hg
    set c : ℝ := g 1 * β₄⁻¹
    rw [hr_eq2] at hg
    have hcomb : ∑ k : Fin 3,
        ![-(c * α₁), g 2 - (g 0 + c) * α₂, (g 0 + c) * β₃] k • (![u₁, u₂, u₃] k) = 0 := by
      rw [Fin.sum_univ_three]
      change -(c * α₁) • u₁ + (g 2 - (g 0 + c) * α₂) • u₂ + ((g 0 + c) * β₃) • u₃ = 0
      simp only [sub_smul, add_smul, mul_smul, neg_smul, smul_sub] at hg ⊢
      rw [← hg]; abel
    have h0 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 0
    have h2 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 2
    have h1 := (Fintype.linearIndependent_iff.mp hlin) _ hcomb 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    change (g 0 + c) * β₃ = 0 at h2
    have hc0 : c = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_right (ne_of_gt hα₁)
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hc0).resolve_right (inv_ne_zero (ne_of_gt hβ₄))
    have hg0 : g 0 = 0 := by
      have := (mul_eq_zero.mp h2).resolve_right (ne_of_gt hβ₃)
      linarith
    have hg2 : g 2 = 0 := by rw [hg0, hc0] at h1; linarith
    fin_cases i <;> assumption
  have hneg_angle : ∀ x : E3, uAngle x (-u₄) = Real.pi - uAngle x u₄ := by
    intro x
    dsimp only [uAngle]
    rw [norm_neg, smul_neg, inner_neg_right, Real.arccos_neg]
  have hcomb1 : uAngle u₁ r + uAngle r (-u₄) = Real.pi - γ := by
    have h := arccos_pos_comb hlin_u1_nu4 hα₁ hβ₄
    change uAngle u₁ r + uAngle r (-u₄) = uAngle u₁ (-u₄) at h
    rw [h, hneg_angle u₁]
  have hcomb2 : uAngle r u₃ + α = uAngle r u₂ := by
    have hu₃_pos_comb : u₃ = (β₃⁻¹ * 1) • r + (β₃⁻¹ * α₂) • u₂ := by
      have : u₃ = β₃⁻¹ • (β₃ • u₃) := (inv_smul_smul₀ (ne_of_gt hβ₃) u₃).symm
      rw [this, ← hr_alt, smul_add, smul_smul, mul_one]
    have h := arccos_pos_comb hlin_r_u2
      (mul_pos (inv_pos.mpr hβ₃) zero_lt_one) (mul_pos (inv_pos.mpr hβ₃) hα₂)
    rw [← hu₃_pos_comb] at h
    exact h
  have htri1 : β < uAngle u₁ r + uAngle r u₃ := arccos_triangle_strict hlin_u1_r_u3
  have htri2 : uAngle r u₂ < uAngle r (-u₄) + (Real.pi - δ) := by
    have h := arccos_triangle_strict hlin_r_nu4_u2
    rwa [uAngle_symm (-u₄) u₂, hneg_angle u₂] at h
  have hsum_lt_2pi : α + β + γ + δ < 2 * Real.pi := by linarith
  -- Bounds on α, β, γ, δ
  have hlin_u32 : LinearIndependent ℝ ![u₃, u₂] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![2, 1], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₃, u₂] = ![u₁, u₂, u₃] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_u13 : LinearIndependent ℝ ![u₁, u₃] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₁, u₃] = ![u₁, u₂, u₃] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin.comp emb emb.injective
  have hlin_u14 : LinearIndependent ℝ ![u₁, u₄] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₁, u₄] = ![u₁, u₂, u₄] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin124.comp emb emb.injective
  have hlin_u24 : LinearIndependent ℝ ![u₂, u₄] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![1, 2], by
      intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)⟩
    have heq : ![u₂, u₄] = ![u₁, u₂, u₄] ∘ emb := by funext i; fin_cases i <;> rfl
    rw [heq]; exact hlin124.comp emb emb.injective
  obtain ⟨hα_pos, hα_lt, hcα_sq⟩ := uAngle_bounds hlin_u32
  obtain ⟨hβ_pos, hβ_lt, hcβ_sq⟩ := uAngle_bounds hlin_u13
  obtain ⟨hγ_pos, hγ_lt, hcγ_sq⟩ := uAngle_bounds hlin_u14
  obtain ⟨hδ_pos, hδ_lt, hcδ_sq⟩ := uAngle_bounds hlin_u24
  -- 2D unit vectors in orthonormal frame (e₁, e₂) along V₁
  let e₁ : E2 := ‖u₁‖⁻¹ • V₁
  let e₂ : E2 := !₂[-(e₁ 1), e₁ 0]
  let Vh₃ : E2 := ‖u₃‖⁻¹ • V₃
  let Vh₄ : E2 := ‖u₄‖⁻¹ • V₄
  let Wh : E2 := ‖u₂‖⁻¹ • W
  have he₁_unit : (e₁ 0) ^ 2 + (e₁ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₁_pos)),
        hV₁_norm, inv_mul_cancel₀ (ne_of_gt hu₁_pos), one_pow]
  have hVh₃_unit : (Vh₃ 0) ^ 2 + (Vh₃ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₃_pos)),
        hV₃_norm, inv_mul_cancel₀ (ne_of_gt hu₃_pos), one_pow]
  have hVh₄_unit : (Vh₄ 0) ^ 2 + (Vh₄ 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₄_pos)),
        hV₄_norm, inv_mul_cancel₀ (ne_of_gt hu₄_pos), one_pow]
  have hWh_unit : (Wh 0) ^ 2 + (Wh 1) ^ 2 = 1 := by
    rw [← e2_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hu₂_pos)),
        hW_norm, inv_mul_cancel₀ (ne_of_gt hu₂_pos), one_pow]
  let tx : E2 → ℝ := fun z => ⟪z, e₁⟫
  let ty : E2 → ℝ := fun z => ⟪z, e₂⟫
  have hty_det : ∀ z : E2, ty z = det2 e₁ z := by
    intro z; dsimp only [ty, e₂, det2]; rw [e2_inner]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hnorm_t : ∀ z : E2, (tx z) ^ 2 + (ty z) ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    intro z
    dsimp only [tx, ty, e₂]
    rw [e2_inner z e₁, e2_inner z !₂[-(e₁ 1), e₁ 0]]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (z 0 * e₁ 0 + z 1 * e₁ 1) ^ 2 + (z 0 * -e₁ 1 + z 1 * e₁ 0) ^ 2
        = ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) * ((z 0) ^ 2 + (z 1) ^ 2) := by ring
      _ = (z 0) ^ 2 + (z 1) ^ 2 := by rw [he₁_unit, one_mul]
  have hinner_t : ∀ a b : E2, tx a * tx b + ty a * ty b = ⟪a, b⟫ := by
    intro a b
    dsimp only [tx, ty, e₂]
    rw [e2_inner a e₁, e2_inner b e₁, e2_inner a !₂[-(e₁ 1), e₁ 0],
        e2_inner b !₂[-(e₁ 1), e₁ 0], e2_inner a b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * e₁ 0 + a 1 * e₁ 1) * (b 0 * e₁ 0 + b 1 * e₁ 1) +
         (a 0 * -e₁ 1 + a 1 * e₁ 0) * (b 0 * -e₁ 1 + b 1 * e₁ 0)
        = ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) * (a 0 * b 0 + a 1 * b 1) := by ring
      _ = a 0 * b 0 + a 1 * b 1 := by rw [he₁_unit, one_mul]
  have hdet_t : ∀ a b : E2, tx a * ty b - ty a * tx b = det2 a b := by
    intro a b
    dsimp only [tx, ty, e₂, det2]
    rw [e2_inner a e₁, e2_inner b !₂[-(e₁ 1), e₁ 0],
        e2_inner a !₂[-(e₁ 1), e₁ 0], e2_inner b e₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (a 0 * e₁ 0 + a 1 * e₁ 1) * (b 0 * -e₁ 1 + b 1 * e₁ 0) -
         (a 0 * -e₁ 1 + a 1 * e₁ 0) * (b 0 * e₁ 0 + b 1 * e₁ 1)
        = ((e₁ 0) ^ 2 + (e₁ 1) ^ 2) * (a 0 * b 1 - a 1 * b 0) := by ring
      _ = a 0 * b 1 - a 1 * b 0 := by rw [he₁_unit, one_mul]
  have hcα_abs := abs_lt_one_of_sq_lt_one hcα_sq
  have hcβ_abs := abs_lt_one_of_sq_lt_one hcβ_sq
  have hcγ_abs := abs_lt_one_of_sq_lt_one hcγ_sq
  have hcδ_abs := abs_lt_one_of_sq_lt_one hcδ_sq
  -- Coordinates of Vh₃: (cos β, sin β)
  have htx_V₃ : tx Vh₃ = Real.cos β := by
    dsimp only [tx, e₁, Vh₃, β, uAngle]
    rw [Real.cos_arccos (le_of_lt hcβ_abs.1) (le_of_lt hcβ_abs.2), real_inner_comm]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hdot13]
  have hty_V₃_pos : 0 < ty Vh₃ := by
    rw [hty_det]
    have : det2 e₁ Vh₃ = (‖u₁‖⁻¹ * ‖u₃‖⁻¹) * det2 V₁ V₃ := by
      dsimp only [e₁, Vh₃, det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos (by positivity) hdet13
  have hty_V₃ : ty Vh₃ = Real.sin β := by
    have hn := hnorm_t Vh₃; rw [hVh₃_unit, htx_V₃] at hn
    have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
    have hsq : (ty Vh₃) ^ 2 = (Real.sin β) ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    exact (sq_eq_sq₀ (le_of_lt hty_V₃_pos) (le_of_lt hsin_pos)).mp hsq
  -- Coordinates of Vh₄: (cos γ, -sin γ)
  have htx_V₄ : tx Vh₄ = Real.cos γ := by
    dsimp only [tx, e₁, Vh₄, γ, uAngle]
    rw [Real.cos_arccos (le_of_lt hcγ_abs.1) (le_of_lt hcγ_abs.2), real_inner_comm]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hdot14]
  have hty_V₄_neg : ty Vh₄ < 0 := by
    rw [hty_det]
    have : det2 e₁ Vh₄ = (‖u₁‖⁻¹ * ‖u₄‖⁻¹) * det2 V₁ V₄ := by
      dsimp only [e₁, Vh₄, det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_neg_of_pos_of_neg (by positivity) hdet14
  have hty_V₄ : ty Vh₄ = -Real.sin γ := by
    have hn := hnorm_t Vh₄; rw [hVh₄_unit, htx_V₄] at hn
    have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_pos hγ_lt
    have hsq : (-ty Vh₄) ^ 2 = (Real.sin γ) ^ 2 := by linarith [Real.sin_sq_add_cos_sq γ]
    linarith [(sq_eq_sq₀ (by linarith) (le_of_lt hsin_pos)).mp hsq]
  -- Coordinates of Wh: (cos(α + β), sin(α + β))
  have hdot_V3W : Real.cos β * tx Wh + Real.sin β * ty Wh = Real.cos α := by
    have hi := hinner_t Vh₃ Wh
    rw [htx_V₃, hty_V₃] at hi
    rw [hi]
    dsimp only [Vh₃, Wh, α, uAngle]
    rw [Real.cos_arccos (le_of_lt hcα_abs.1) (le_of_lt hcα_abs.2)]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hdot32]
  have hdet_V3W_pos : 0 < Real.cos β * ty Wh - Real.sin β * tx Wh := by
    have hd := hdet_t Vh₃ Wh
    rw [htx_V₃, hty_V₃] at hd
    rw [hd]
    have : det2 Vh₃ Wh = (‖u₃‖⁻¹ * ‖u₂‖⁻¹) * det2 V₃ W := by
      dsimp only [Vh₃, Wh, det2]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos (by positivity) hdet32
  have hdet_V3W : Real.cos β * ty Wh - Real.sin β * tx Wh = Real.sin α := by
    have hn := hnorm_t Wh; rw [hWh_unit] at hn
    have hid : (Real.cos β * tx Wh + Real.sin β * ty Wh) ^ 2 +
        (Real.cos β * ty Wh - Real.sin β * tx Wh) ^ 2 =
        ((Real.cos β) ^ 2 + (Real.sin β) ^ 2) * ((tx Wh) ^ 2 + (ty Wh) ^ 2) := by ring
    have hcsβ : (Real.cos β) ^ 2 + (Real.sin β) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq β]
    rw [hdot_V3W, hn, hcsβ, one_mul] at hid
    have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
    have hsq : (Real.cos β * ty Wh - Real.sin β * tx Wh) ^ 2 = (Real.sin α) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq α]
    exact (sq_eq_sq₀ (le_of_lt hdet_V3W_pos) (le_of_lt hsin_pos)).mp hsq
  have htx_W : tx Wh = Real.cos (α + β) := by
    have hcsβ : (Real.cos β) ^ 2 + (Real.sin β) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq β]
    rw [Real.cos_add]
    calc tx Wh = ((Real.cos β) ^ 2 + (Real.sin β) ^ 2) * tx Wh := by rw [hcsβ, one_mul]
      _ = Real.cos β * (Real.cos β * tx Wh + Real.sin β * ty Wh) -
          Real.sin β * (Real.cos β * ty Wh - Real.sin β * tx Wh) := by ring
      _ = Real.cos α * Real.cos β - Real.sin α * Real.sin β := by
          rw [hdot_V3W, hdet_V3W]; ring
  have hty_W : ty Wh = Real.sin (α + β) := by
    have hcsβ : (Real.cos β) ^ 2 + (Real.sin β) ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq β]
    rw [Real.sin_add]
    calc ty Wh = ((Real.cos β) ^ 2 + (Real.sin β) ^ 2) * ty Wh := by rw [hcsβ, one_mul]
      _ = Real.sin β * (Real.cos β * tx Wh + Real.sin β * ty Wh) +
          Real.cos β * (Real.cos β * ty Wh - Real.sin β * tx Wh) := by ring
      _ = Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
          rw [hdot_V3W, hdet_V3W]; ring
  -- Claim 1: ‖u₄ - u₂‖ < ‖V₄ - W‖
  have hWV4_dot : ⟪Wh, Vh₄⟫ = Real.cos (α + β + γ) := by
    rw [← hinner_t Wh Vh₄, htx_W, hty_W, htx_V₄, hty_V₄, Real.cos_add (α + β) γ]
    ring
  have hcos_lt_δ : Real.cos (α + β + γ) < Real.cos δ := by
    have hmem_δ : δ ∈ Set.Icc 0 Real.pi := ⟨le_of_lt hδ_pos, le_of_lt hδ_lt⟩
    by_cases hle_pi : α + β + γ ≤ Real.pi
    · exact Real.strictAntiOn_cos hmem_δ ⟨by linarith, hle_pi⟩ hδ_lt_sum
    · push Not at hle_pi
      have hmem2 : 2 * Real.pi - (α + β + γ) ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith, by linarith⟩
      have hlt2 : δ < 2 * Real.pi - (α + β + γ) := by linarith
      rw [← Real.cos_two_pi_sub (α + β + γ)]
      exact Real.strictAntiOn_cos hmem_δ hmem2 hlt2
  have hdot_WV4_lt : ⟪W, V₄⟫ < ⟪u₂, u₄⟫ := by
    have h1 : ⟪W, V₄⟫ = ‖u₂‖ * ‖u₄‖ * ⟪Wh, Vh₄⟫ := by
      dsimp only [Wh, Vh₄]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu₂_pos, ne_of_gt hu₄_pos]
    have h2 : ⟪u₂, u₄⟫ = ‖u₂‖ * ‖u₄‖ * Real.cos δ := by
      dsimp only [δ, uAngle]
      rw [Real.cos_arccos (le_of_lt hcδ_abs.1) (le_of_lt hcδ_abs.2)]
      rw [inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      field_simp [ne_of_gt hu₂_pos, ne_of_gt hu₄_pos]
    rw [h1, h2, hWV4_dot]
    exact mul_lt_mul_of_pos_left hcos_lt_δ (mul_pos hu₂_pos hu₄_pos)
  have hdist_claim : ‖u₄ - u₂‖ < ‖V₄ - W‖ := by
    have hsq : ‖u₄ - u₂‖ ^ 2 < ‖V₄ - W‖ ^ 2 := by
      rw [norm_sub_sq_real u₄ u₂, norm_sub_sq_real V₄ W, hV₄_norm, hW_norm,
          real_inner_comm u₂ u₄, real_inner_comm W V₄]
      linarith only [hdot_WV4_lt]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg (V₄ - W)) hsq
  -- Claim 2: 0 ≤ det2 V₁ W ∨ 0 < det2 W V₄
  refine ⟨hdist_claim, ?_⟩
  by_cases hab_pi : α + β ≤ Real.pi
  · left
    have hsin_nn : 0 ≤ Real.sin (α + β) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hab_pi
    have hscale : det2 V₁ W = ‖u₁‖ * ‖u₂‖ * ty Wh := by
      rw [hty_det]
      dsimp only [e₁, Wh, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu₁_pos, ne_of_gt hu₂_pos]
    rw [hscale, hty_W]
    exact mul_nonneg (by positivity) hsin_nn
  · right
    push Not at hab_pi
    have hdet_WV4 : det2 Wh Vh₄ = Real.sin (2 * Real.pi - (α + β + γ)) := by
      rw [← hdet_t Wh Vh₄, htx_W, hty_W, htx_V₄, hty_V₄]
      have h1 : Real.sin (2 * Real.pi - (α + β + γ)) = -Real.sin (α + β + γ) := by
        have : 2 * Real.pi - (α + β + γ) = -(α + β + γ) + 2 * Real.pi := by ring
        rw [this, Real.sin_add_two_pi, Real.sin_neg]
      rw [h1, Real.sin_add (α + β) γ]
      ring
    have hsin_pos : 0 < Real.sin (2 * Real.pi - (α + β + γ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hscale : det2 W V₄ = ‖u₂‖ * ‖u₄‖ * det2 Wh Vh₄ := by
      dsimp only [Wh, Vh₄, det2]
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp [ne_of_gt hu₂_pos, ne_of_gt hu₄_pos]
    rw [hscale, hdet_WV4]
    exact mul_pos (mul_pos hu₂_pos hu₄_pos) hsin_pos

private lemma voronoi_triangles_disjoint
    {U₀ U₁ C₁ V₀ V₁ C₂ : E2} (hne : C₁ ≠ C₂)
    (hU₀ : ‖U₀ - C₁‖ ≤ ‖U₀ - C₂‖) (hU₁ : ‖U₁ - C₁‖ ≤ ‖U₁ - C₂‖)
    (hV₀ : ‖V₀ - C₂‖ ≤ ‖V₀ - C₁‖) (hV₁ : ‖V₁ - C₂‖ ≤ ‖V₁ - C₁‖)
    {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha : a₀ + a₁ + a₂ = 1)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₀ + b₁ + b₂ = 1) :
    a₀ • U₀ + a₁ • U₁ + a₂ • C₁ ≠ b₀ • V₀ + b₁ • V₁ + b₂ • C₂ := by
  let Φ : E2 → ℝ := fun X => 2 * ⟪X, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)
  have hΦ_eq : ∀ X : E2, Φ X = ‖X - C₁‖ ^ 2 - ‖X - C₂‖ ^ 2 := by
    intro X
    dsimp only [Φ]
    rw [norm_sub_sq_real X C₁, norm_sub_sq_real X C₂, inner_sub_right]
    ring
  have hΦ_aff : ∀ (c₀ c₁ c₂ : ℝ) (hc : c₀ + c₁ + c₂ = 1) (X₀ X₁ X₂ : E2),
      Φ (c₀ • X₀ + c₁ • X₁ + c₂ • X₂) = c₀ * Φ X₀ + c₁ * Φ X₁ + c₂ * Φ X₂ := by
    intro c₀ c₁ c₂ hc X₀ X₁ X₂
    dsimp only [Φ]
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    calc 2 * (c₀ * ⟪X₀, C₂ - C₁⟫ + c₁ * ⟪X₁, C₂ - C₁⟫ + c₂ * ⟪X₂, C₂ - C₁⟫) +
         (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)
        = 2 * (c₀ * ⟪X₀, C₂ - C₁⟫ + c₁ * ⟪X₁, C₂ - C₁⟫ + c₂ * ⟪X₂, C₂ - C₁⟫) +
          (c₀ + c₁ + c₂) * (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2) := by rw [hc, one_mul]
      _ = c₀ * (2 * ⟪X₀, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)) +
          c₁ * (2 * ⟪X₁, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)) +
          c₂ * (2 * ⟪X₂, C₂ - C₁⟫ + (‖C₁‖ ^ 2 - ‖C₂‖ ^ 2)) := by ring
  have hΦ_U₀ : Φ U₀ ≤ 0 := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (U₀ - C₁), norm_nonneg (U₀ - C₂)]
  have hΦ_U₁ : Φ U₁ ≤ 0 := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (U₁ - C₁), norm_nonneg (U₁ - C₂)]
  have hΦ_V₀ : 0 ≤ Φ V₀ := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (V₀ - C₁), norm_nonneg (V₀ - C₂)]
  have hΦ_V₁ : 0 ≤ Φ V₁ := by
    rw [hΦ_eq]; nlinarith [norm_nonneg (V₁ - C₁), norm_nonneg (V₁ - C₂)]
  have hC_pos : 0 < ‖C₁ - C₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hΦ_C₁ : Φ C₁ < 0 := by rw [hΦ_eq, sub_self, norm_zero]; nlinarith
  have hΦ_C₂ : 0 < Φ C₂ := by rw [hΦ_eq, sub_self, norm_zero, norm_sub_rev C₂ C₁]; nlinarith
  intro heq
  have hlhs : Φ (a₀ • U₀ + a₁ • U₁ + a₂ • C₁) < 0 := by
    rw [hΦ_aff a₀ a₁ a₂ ha]; nlinarith
  have hrhs : 0 < Φ (b₀ • V₀ + b₁ • V₁ + b₂ • C₂) := by
    rw [hΦ_aff b₀ b₁ b₂ hb]; nlinarith
  rw [heq] at hlhs
  linarith

/-! ### Part 4: Tetrahedron unfolding (general interior point) & 5-vertex Radon partition -/

private lemma barycentric_triangle_isometry (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ i₃ : Fin 4)
    (huniv : ∀ i : Fin 4, i = i₀ ∨ i = i₁ ∨ i = i₂ ∨ i = i₃)
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (Q : Fin 4 → E2)
    (hd10 : dist (Q i₁) (Q i₀) = dist (b i₁) (b i₀))
    (hd20 : dist (Q i₂) (Q i₀) = dist (b i₂) (b i₀))
    (hd21 : dist (Q i₂) (Q i₁) = dist (b i₂) (b i₁))
    {x y : E3} (hx : b.coord i₃ x = 0) (hy : b.coord i₃ y = 0) :
    dist (∑ i : Fin 4, b.coord i x • Q i) (∑ i : Fin 4, b.coord i y • Q i) = dist x y := by
  have huniv_set : (Finset.univ : Finset (Fin 4)) = {i₀, i₁, i₂, i₃} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact huniv i
  have hsum_R : ∀ (f : Fin 4 → ℝ), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f; rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    abel
  have hsum_E3 : ∀ (f : Fin 4 → E3), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f; rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    abel
  have hsum_E2 : ∀ (f : Fin 4 → E2), ∑ i : Fin 4, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
    intro f; rw [huniv_set]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    abel
  have hcx : b.coord i₀ x + b.coord i₁ x + b.coord i₂ x = 1 := by
    have h := b.sum_coord_apply_eq_one x; rw [hsum_R (fun i => b.coord i x), hx, add_zero] at h; exact h
  have hcy : b.coord i₀ y + b.coord i₁ y + b.coord i₂ y = 1 := by
    have h := b.sum_coord_apply_eq_one y; rw [hsum_R (fun i => b.coord i y), hy, add_zero] at h; exact h
  let α : ℝ := b.coord i₁ x - b.coord i₁ y
  let β : ℝ := b.coord i₂ x - b.coord i₂ y
  have hc0 : b.coord i₀ x - b.coord i₀ y = -α - β := by dsimp only [α, β]; linarith
  have hxy_3d : x - y = α • (b i₁ - b i₀) + β • (b i₂ - b i₀) := by
    conv_lhs => rw [← b.linear_combination_coord_eq_self x, ← b.linear_combination_coord_eq_self y]
    rw [hsum_E3 (fun i => b.coord i x • b i), hsum_E3 (fun i => b.coord i y • b i)]
    simp only [hx, hy, zero_smul, add_zero]
    calc (b.coord i₀ x • b i₀ + b.coord i₁ x • b i₁ + b.coord i₂ x • b i₂) -
         (b.coord i₀ y • b i₀ + b.coord i₁ y • b i₁ + b.coord i₂ y • b i₂)
        = (b.coord i₀ x - b.coord i₀ y) • b i₀ + α • b i₁ + β • b i₂ := by
            dsimp only [α, β]; simp only [sub_smul]; abel
      _ = (-α - β) • b i₀ + α • b i₁ + β • b i₂ := by rw [hc0]
      _ = α • (b i₁ - b i₀) + β • (b i₂ - b i₀) := by simp only [sub_smul, smul_sub, neg_smul]; abel
  have hxy_2d :
      (∑ i : Fin 4, b.coord i x • Q i) - (∑ i : Fin 4, b.coord i y • Q i) =
        α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀) := by
    rw [hsum_E2 (fun i => b.coord i x • Q i), hsum_E2 (fun i => b.coord i y • Q i)]
    simp only [hx, hy, zero_smul, add_zero]
    calc (b.coord i₀ x • Q i₀ + b.coord i₁ x • Q i₁ + b.coord i₂ x • Q i₂) -
         (b.coord i₀ y • Q i₀ + b.coord i₁ y • Q i₁ + b.coord i₂ y • Q i₂)
        = (b.coord i₀ x - b.coord i₀ y) • Q i₀ + α • Q i₁ + β • Q i₂ := by
            dsimp only [α, β]; simp only [sub_smul]; abel
      _ = (-α - β) • Q i₀ + α • Q i₁ + β • Q i₂ := by rw [hc0]
      _ = α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀) := by simp only [sub_smul, smul_sub, neg_smul]; abel
  have hn10 : ‖Q i₁ - Q i₀‖ = ‖b i₁ - b i₀‖ := by simpa only [dist_eq_norm] using hd10
  have hn20 : ‖Q i₂ - Q i₀‖ = ‖b i₂ - b i₀‖ := by simpa only [dist_eq_norm] using hd20
  have hn21 : ‖(Q i₂ - Q i₀) - (Q i₁ - Q i₀)‖ = ‖(b i₂ - b i₀) - (b i₁ - b i₀)‖ := by
    have h1 : (Q i₂ - Q i₀) - (Q i₁ - Q i₀) = Q i₂ - Q i₁ := by abel
    have h2 : (b i₂ - b i₀) - (b i₁ - b i₀) = b i₂ - b i₁ := by abel
    rw [h1, h2]; simpa only [dist_eq_norm] using hd21
  have hinn : ⟪Q i₁ - Q i₀, Q i₂ - Q i₀⟫ = ⟪b i₁ - b i₀, b i₂ - b i₀⟫ :=
    pair_inner_from_dists hn10 hn20 hn21
  have hsq_eq :
      ‖α • (Q i₁ - Q i₀) + β • (Q i₂ - Q i₀)‖ ^ 2 =
        ‖α • (b i₁ - b i₀) + β • (b i₂ - b i₀)‖ ^ 2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left, inner_smul_right,
      conj_trivial, hn10, hn20, hinn]
  rw [dist_eq_norm, dist_eq_norm, hxy_2d, hxy_3d]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

private lemma linIndep_three_of_basis (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ i₃ : Fin 4)
    (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀) (h30 : i₃ ≠ i₀)
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    LinearIndependent ℝ ![b i₁ - b i₀, b i₂ - b i₀, b i₃ - b i₀] := by
  let idx : Fin 3 → {j : Fin 4 // j ≠ i₀} := ![⟨i₁, h10⟩, ⟨i₂, h20⟩, ⟨i₃, h30⟩]
  have hinj : Function.Injective idx := by
    intro a c h
    have hv : (idx a).1 = (idx c).1 := congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h
    fin_cases a <;> fin_cases c <;>
      first | rfl
            | exact False.elim (h12 hv) | exact False.elim (h12 hv.symm)
            | exact False.elim (h13 hv) | exact False.elim (h13 hv.symm)
            | exact False.elim (h23 hv) | exact False.elim (h23 hv.symm)
  have heq : ![b i₁ - b i₀, b i₂ - b i₀, b i₃ - b i₀] = (b.basisOf i₀) ∘ idx := by
    funext k; fin_cases k <;> simp [idx, vsub_eq_sub]
  rw [heq]
  exact (b.basisOf i₀).linearIndependent.comp idx hinj

private lemma linIndep_two_of_basis (b : AffineBasis (Fin 4) ℝ E3)
    (i₀ i₁ i₂ : Fin 4) (h10 : i₁ ≠ i₀) (h20 : i₂ ≠ i₀) (h12 : i₁ ≠ i₂) :
    LinearIndependent ℝ ![b i₁ - b i₀, b i₂ - b i₀] := by
  let idx : Fin 2 → {j : Fin 4 // j ≠ i₀} := ![⟨i₁, h10⟩, ⟨i₂, h20⟩]
  have hinj : Function.Injective idx := by
    intro a c h
    have hv : (idx a).1 = (idx c).1 := congrArg (fun z : {j : Fin 4 // j ≠ i₀} => z.1) h
    fin_cases a <;> fin_cases c <;>
      first | rfl | exact False.elim (h12 hv) | exact False.elim (h12 hv.symm)
  have heq : ![b i₁ - b i₀, b i₂ - b i₀] = (b.basisOf i₀) ∘ idx := by
    funext k; fin_cases k <;> simp [idx, vsub_eq_sub]
  rw [heq]
  exact (b.basisOf i₀).linearIndependent.comp idx hinj

private def starGraph4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun a b : Fin 4 => a = 3 ∨ b = 3)

private lemma starGraph4_adj (a b : Fin 4) :
    starGraph4.Adj a b ↔ a ≠ b ∧ (a = 3 ∨ b = 3) := by
  rw [starGraph4, SimpleGraph.fromRel_adj]; tauto

private lemma isTree_of_connected_and_sum_deg {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg : (∑ v : Fin m, G.degree v) + 2 = 2 * m) : G.IsTree := by
  rw [G.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2 := G.sum_degrees_eq_twice_card_edges
  omega

private lemma starGraph4_isTree : starGraph4.IsTree := by
  classical
  refine isTree_of_connected_and_sum_deg starGraph4 ?_ ?_
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨3, fun w => ?_⟩
    by_cases hw : w = 3
    · subst hw; exact SimpleGraph.Reachable.refl 3
    · exact ((starGraph4_adj 3 w).mpr ⟨Ne.symm hw, Or.inl rfl⟩).reachable
  · have hdeg : ∀ v : Fin 4, starGraph4.degree v = if v = 3 then 3 else 1 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : starGraph4.neighborFinset v =
          Finset.univ.filter (fun w : Fin 4 => v ≠ w ∧ (v = 3 ∨ w = 3)) := by
        ext w; simp [SimpleGraph.mem_neighborFinset, starGraph4_adj]
      rw [this]
      fin_cases v <;> decide
    simp [Fin.sum_univ_four, hdeg]

private noncomputable def facetEquiv (b : AffineBasis (Fin 4) ℝ E3) :
    Fin 4 ≃ faces (faceSet b Finset.univ) 2 where
  toFun i := ⟨facet b i, (mem_faces_two_iff b _).mpr ⟨i, rfl⟩⟩
  invFun F := Classical.choose ((mem_faces_two_iff b F.1).mp F.2)
  left_inv i := by
    have h := Classical.choose_spec ((mem_faces_two_iff b (facet b i)).mp
      ((mem_faces_two_iff b (facet b i)).mpr ⟨i, rfl⟩))
    exact (facet_inj b h).symm
  right_inv F := Subtype.ext (Classical.choose_spec ((mem_faces_two_iff b F.1).mp F.2)).symm

private lemma facetEquiv_coe (b : AffineBasis (Fin 4) ℝ E3) (i : Fin 4) :
    ((facetEquiv b i) : Set E3) = facet b i := rfl

private lemma dual_star_isTree (b : AffineBasis (Fin 4) ℝ E3) (U : Set (Set E3))
    (hU : ∀ i j : Fin 4, facet b i ∩ facet b j ∈ U ↔ i ≠ j ∧ (i = 3 ∨ j = 3)) :
    (SimpleGraph.fromRel (fun F G : faces (faceSet b Finset.univ) 2 =>
      (F : Set E3) ∩ G ∈ U)).IsTree := by
  let iso : starGraph4 ≃g
      SimpleGraph.fromRel (fun F G : faces (faceSet b Finset.univ) 2 =>
        (F : Set E3) ∩ G ∈ U) :=
    { toEquiv := facetEquiv b
      map_rel_iff' := by
        intro i j
        rw [SimpleGraph.fromRel_adj, starGraph4_adj]
        have hne : facetEquiv b i ≠ facetEquiv b j ↔ i ≠ j := (facetEquiv b).injective.ne_iff
        rw [hne, facetEquiv_coe, facetEquiv_coe, hU i j, hU j i]
        tauto }
  exact iso.isTree_iff.mp starGraph4_isTree

private lemma unfold_tetrahedron_zero (S : Finset E3) (hcard : S.card = 4)
    (hzero : (0 : E3) ∈ interior (convexHull ℝ (S : Set E3))) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
  classical
  obtain ⟨b, hrange⟩ := exists_tetraBasis S hcard hzero
  have hP_eq : convexHull ℝ (S : Set E3) = faceSet b Finset.univ := by
    rw [← hrange, faceSet_univ_eq]
  rw [hP_eq]
  let E₀ : Set E3 := faceSet b {1, 2}
  let E₁ : Set E3 := faceSet b {0, 2}
  let E₂ : Set E3 := faceSet b {0, 1}
  let U : Set (Set E3) := {E₀, E₁, E₂}
  let A₀ : E2 := !₂[0, 0]
  let A₁ : E2 := !₂[‖b 1 - b 0‖, 0]
  have hdA10 : dist A₁ A₀ = dist (b 1) (b 0) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖A₁ - A₀‖ ^ 2 = ‖b 1 - b 0‖ ^ 2 := by rw [e2_norm_sq]; simp [A₀, A₁]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let A₂ : E2 := placePt (b 0) (b 1) (b 2) A₀ A₁ 1
  have hA₂_props := placePt_props 1
    (linIndep_two_of_basis b 0 1 2 (by decide) (by decide) (by decide)) hdA10 (by norm_num)
  have hdA20 : dist A₂ A₀ = dist (b 2) (b 0) := hA₂_props.1
  have hdA21 : dist A₂ A₁ = dist (b 2) (b 1) := hA₂_props.2.1
  have hdetA_pos : 0 < det2 (A₁ - A₀) (A₂ - A₀) := hA₂_props.2.2.1 (by norm_num)
  let B₂ : E2 := placePt (b 0) (b 1) (b 3) A₀ A₁ (-1)
  have hB₂_props := placePt_props (-1)
    (linIndep_two_of_basis b 0 1 3 (by decide) (by decide) (by decide)) hdA10 (by norm_num)
  have hdB20 : dist B₂ A₀ = dist (b 3) (b 0) := hB₂_props.1
  have hdB21 : dist B₂ A₁ = dist (b 3) (b 1) := hB₂_props.2.1
  have hdetB₂_neg : det2 (A₁ - A₀) (B₂ - A₀) < 0 := hB₂_props.2.2.2 (by norm_num)
  let B₀ : E2 := placePt (b 1) (b 2) (b 3) A₁ A₂ (-1)
  have hB₀_props := placePt_props (-1)
    (linIndep_two_of_basis b 1 2 3 (by decide) (by decide) (by decide)) hdA21 (by norm_num)
  have hdB01 : dist B₀ A₁ = dist (b 3) (b 1) := hB₀_props.1
  have hdB02 : dist B₀ A₂ = dist (b 3) (b 2) := hB₀_props.2.1
  have hdetB₀_neg : det2 (A₂ - A₁) (B₀ - A₁) < 0 := hB₀_props.2.2.2 (by norm_num)
  have hdA02 : dist A₀ A₂ = dist (b 0) (b 2) := by
    rw [dist_comm A₀ A₂, dist_comm (b 0) (b 2)]; exact hdA20
  let B₁ : E2 := placePt (b 2) (b 0) (b 3) A₂ A₀ (-1)
  have hB₁_props := placePt_props (-1)
    (linIndep_two_of_basis b 2 0 3 (by decide) (by decide) (by decide)) hdA02 (by norm_num)
  have hdB12 : dist B₁ A₂ = dist (b 3) (b 2) := hB₁_props.1
  have hdB10 : dist B₁ A₀ = dist (b 3) (b 0) := hB₁_props.2.1
  have hdetB₁_neg : det2 (A₀ - A₂) (B₁ - A₂) < 0 := hB₁_props.2.2.2 (by norm_num)
  have hfin4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k => by fin_cases k <;> decide
  let Qtab : Fin 4 → Fin 4 → E2 := fun r k =>
    match r, k with
    | 0, 0 => 0 | 0, 1 => A₁ | 0, 2 => A₂ | 0, 3 => B₀
    | 1, 0 => A₀ | 1, 1 => 0 | 1, 2 => A₂ | 1, 3 => B₁
    | 2, 0 => A₀ | 2, 1 => A₁ | 2, 2 => 0 | 2, 3 => B₂
    | 3, 0 => A₀ | 3, 1 => A₁ | 3, 2 => A₂ | 3, 3 => 0
  let φ_idx : Fin 4 → E3 → E2 := fun r x => ∑ i : Fin 4, b.coord i x • Qtab r i
  let φ : Set E3 → E3 → E2 := fun F x =>
    if F = facet b 0 then φ_idx 0 x
    else if F = facet b 1 then φ_idx 1 x
    else if F = facet b 2 then φ_idx 2 x
    else φ_idx 3 x
  have hφ_facet : ∀ (r : Fin 4) (x : E3), φ (facet b r) x = φ_idx r x := by
    intro r x
    have h01 : facet b 1 ≠ facet b 0 := fun h => absurd (facet_inj b h) (by decide)
    have h02 : facet b 2 ≠ facet b 0 := fun h => absurd (facet_inj b h) (by decide)
    have h12 : facet b 2 ≠ facet b 1 := fun h => absurd (facet_inj b h) (by decide)
    have h03 : facet b 3 ≠ facet b 0 := fun h => absurd (facet_inj b h) (by decide)
    have h13 : facet b 3 ≠ facet b 1 := fun h => absurd (facet_inj b h) (by decide)
    have h23 : facet b 3 ≠ facet b 2 := fun h => absurd (facet_inj b h) (by decide)
    fin_cases r <;> simp [φ, h01, h02, h12, h03, h13, h23]
  have hfacet_inter_mem_U : ∀ i j : Fin 4,
      facet b i ∩ facet b j ∈ U ↔ i ≠ j ∧ (i = 3 ∨ j = 3) := by
    intro i j
    dsimp only [facet, U, E₀, E₁, E₂]
    rw [faceSet_inter]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [faceSet_eq_iff b, faceSet_eq_iff b, faceSet_eq_iff b]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨U, φ, ?_, dual_star_isTree b U hfacet_inter_mem_U, ?_, ?_, ?_⟩
  · intro E hE
    rw [mem_faces_iff b 1 (by omega)]
    rcases hE with rfl | rfl | rfl
    · exact ⟨{1, 2}, by decide, rfl⟩
    · exact ⟨{0, 2}, by decide, rfl⟩
    · exact ⟨{0, 1}, by decide, rfl⟩
  · intro F hF x hx y hy
    obtain ⟨r, rfl⟩ := (mem_faces_two_iff b F).mp hF
    rw [hφ_facet r x, hφ_facet r y]
    have hcr_x : b.coord r x = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase r) x).mp hx).2 r (Finset.notMem_erase r _)
    have hcr_y : b.coord r y = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase r) y).mp hy).2 r (Finset.notMem_erase r _)
    rcases hfin4 r with rfl | rfl | rfl | rfl
    · exact barycentric_triangle_isometry b 1 2 3 0
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 0) hdA21 hdB01 hdB02 hcr_x hcr_y
    · exact barycentric_triangle_isometry b 0 2 3 1
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 1) hdA20 hdB10 hdB12 hcr_x hcr_y
    · exact barycentric_triangle_isometry b 0 1 3 2
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 2) hdA10 hdB20 hdB21 hcr_x hcr_y
    · exact barycentric_triangle_isometry b 0 1 2 3 hfin4
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Qtab 3) hdA10 hdA20 hdA21 hcr_x hcr_y
  · intro F hF G hG hFG x hx
    obtain ⟨i, rfl⟩ := (mem_faces_two_iff b F).mp hF
    obtain ⟨j, rfl⟩ := (mem_faces_two_iff b G).mp hG
    rw [hφ_facet i x, hφ_facet j x]
    have hci : b.coord i x = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase i) x).mp hx.1).2 i (Finset.notMem_erase i _)
    have hcj : b.coord j x = 0 :=
      ((mem_faceSet_iff b (Finset.univ.erase j) x).mp hx.2).2 j (Finset.notMem_erase j _)
    have hijU := (hfacet_inter_mem_U i j).mp hFG
    dsimp only [φ_idx]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; revert hijU; decide)
      | (dsimp only [Qtab]; rw [hci, hcj]; simp only [zero_smul, zero_add, add_zero])
  · intro F hF G hG hFG
    obtain ⟨i, rfl⟩ := (mem_faces_two_iff b F).mp hF
    obtain ⟨j, rfl⟩ := (mem_faces_two_iff b G).mp hG
    have hij : i ≠ j := fun h => hFG (congrArg (facet b) h)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq_img_rev⟩
    have heq_img : φ_idx i x = φ_idx j y := by
      have h := heq_img_rev.symm; rwa [hφ_facet i x, hφ_facet j y] at h
    have hx_int := intrinsicInterior_facet_subset b i hx
    have hy_int := intrinsicInterior_facet_subset b j hy
    have hsum1_x := b.sum_coord_apply_eq_one x
    have hsum1_y := b.sum_coord_apply_eq_one y
    rw [Fin.sum_univ_four] at hsum1_x hsum1_y
    have hexp : ∀ r z, φ_idx r z =
        b.coord 0 z • Qtab r 0 + b.coord 1 z • Qtab r 1 +
        b.coord 2 z • Qtab r 2 + b.coord 3 z • Qtab r 3 := by
      intro r z; dsimp only [φ_idx]; rw [Fin.sum_univ_four]
    have hdetA_12 : 0 < det2 (A₂ - A₁) (A₀ - A₁) := by rw [det2_cyclic_one]; exact hdetA_pos
    have hdetA_20 : 0 < det2 (A₀ - A₂) (A₁ - A₂) := by rw [det2_cyclic_two]; exact hdetA_pos
    have hopp_base2 : det2 (A₁ - A₀) (A₂ - A₀) * det2 (A₁ - A₀) (B₂ - A₀) < 0 :=
      mul_neg_of_pos_of_neg hdetA_pos hdetB₂_neg
    have hopp_base0 : det2 (A₂ - A₁) (A₀ - A₁) * det2 (A₂ - A₁) (B₀ - A₁) < 0 :=
      mul_neg_of_pos_of_neg hdetA_12 hdetB₀_neg
    have hopp_base1 : det2 (A₀ - A₂) (A₁ - A₂) * det2 (A₀ - A₂) (B₁ - A₂) < 0 :=
      mul_neg_of_pos_of_neg hdetA_20 hdetB₁_neg
    have hopp_rev02 : det2 (A₂ - A₀) (A₁ - A₀) * det2 (A₂ - A₀) (B₁ - A₀) < 0 := by
      have h1 : det2 (A₂ - A₀) (A₁ - A₀) = -det2 (A₁ - A₀) (A₂ - A₀) := det2_antisymm _ _
      have h2 : det2 (A₂ - A₀) (B₁ - A₀) = -det2 (A₀ - A₂) (B₁ - A₂) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [h1, h2]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdetA_pos) (neg_pos.mpr hdetB₁_neg)
    have hopp_rev10 : det2 (A₀ - A₁) (A₂ - A₁) * det2 (A₀ - A₁) (B₂ - A₁) < 0 := by
      have h1 : det2 (A₀ - A₁) (A₂ - A₁) = -det2 (A₂ - A₁) (A₀ - A₁) := det2_antisymm _ _
      have h2 : det2 (A₀ - A₁) (B₂ - A₁) = -det2 (A₁ - A₀) (B₂ - A₀) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [h1, h2]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdetA_12) (neg_pos.mpr hdetB₂_neg)
    have hopp_rev21 : det2 (A₁ - A₂) (A₀ - A₂) * det2 (A₁ - A₂) (B₀ - A₂) < 0 := by
      have h1 : det2 (A₁ - A₂) (A₀ - A₂) = -det2 (A₀ - A₂) (A₁ - A₂) := det2_antisymm _ _
      have h2 : det2 (A₁ - A₂) (B₀ - A₂) = -det2 (A₂ - A₁) (B₀ - A₁) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [h1, h2]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hdetA_20) (neg_pos.mpr hdetB₀_neg)
    have haff3 : ∀ (a₀ a₁ a₂ : ℝ), a₀ + a₁ + a₂ = 1 → ∀ (P₀ P₁ P₂ : E2),
        a₀ • P₀ + a₁ • P₁ + a₂ • P₂ = P₀ + a₁ • (P₁ - P₀) + a₂ • (P₂ - P₀) := by
      intro a₀ a₁ a₂ h1 P₀ P₁ P₂
      have ha₀ : a₀ = 1 - a₁ - a₂ := by linarith
      rw [ha₀, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]; abel
    have haff3_mid : ∀ (a₁ a₀ a₂ : ℝ), a₁ + a₀ + a₂ = 1 → ∀ (P₁ P₀ P₂ : E2),
        a₁ • P₁ + a₀ • P₀ + a₂ • P₂ = P₀ + a₁ • (P₁ - P₀) + a₂ • (P₂ - P₀) := by
      intro a₁ a₀ a₂ h1 P₁ P₀ P₂
      rw [show a₁ • P₁ + a₀ • P₀ + a₂ • P₂ = a₀ • P₀ + a₁ • P₁ + a₂ • P₂ by abel]
      exact haff3 a₀ a₁ a₂ (by linarith) P₀ P₁ P₂
    have haff3_mid_swap : ∀ (a₁ a₀ a₂ : ℝ), a₁ + a₀ + a₂ = 1 → ∀ (P₁ P₀ P₂ : E2),
        a₁ • P₁ + a₀ • P₀ + a₂ • P₂ = P₀ + a₂ • (P₂ - P₀) + a₁ • (P₁ - P₀) := by
      intro a₁ a₀ a₂ h1 P₁ P₀ P₂
      rw [show a₁ • P₁ + a₀ • P₀ + a₂ • P₂ = a₀ • P₀ + a₂ • P₂ + a₁ • P₁ by abel]
      exact haff3 a₀ a₂ a₁ (by linarith) P₀ P₂ P₁
    have haff3_last : ∀ (a₁ a₂ a₀ : ℝ), a₁ + a₂ + a₀ = 1 → ∀ (P₁ P₂ P₀ : E2),
        a₁ • P₁ + a₂ • P₂ + a₀ • P₀ = P₀ + a₁ • (P₁ - P₀) + a₂ • (P₂ - P₀) := by
      intro a₁ a₂ a₀ h1 P₁ P₂ P₀
      rw [show a₁ • P₁ + a₂ • P₂ + a₀ • P₀ = a₀ • P₀ + a₁ • P₁ + a₂ • P₂ by abel]
      exact haff3 a₀ a₁ a₂ (by linarith) P₀ P₁ P₂
    rcases hfin4 i with rfl | rfl | rfl | rfl <;> rcases hfin4 j with rfl | rfl | rfl | rfl
    · exact hij rfl
    · have h1 : φ_idx 0 x = A₂ + b.coord 1 x • (A₁ - A₂) + b.coord 3 x • (B₀ - A₂) := by
        rw [hexp 0 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        exact haff3_mid _ _ _ (by linarith [hx_int.1, hsum1_x]) A₁ A₂ B₀
      have h2 : φ_idx 1 y = A₂ + b.coord 0 y • (A₀ - A₂) + b.coord 3 y • (B₁ - A₂) := by
        rw [hexp 1 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₂ B₁
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA02 (by rw [dist_comm A₁ A₂, dist_comm (b 1) (b 2)]; exact hdA21) hdA10
        hdB12 hdB10 hdB02 hdB01 hopp_base1 hopp_rev21
        (hy_int.2 0 (by decide)) (hy_int.2 3 (by decide))
        (hx_int.2 1 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · have h1 : φ_idx 0 x = A₁ + b.coord 2 x • (A₂ - A₁) + b.coord 3 x • (B₀ - A₁) := by
        rw [hexp 0 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        exact haff3 _ _ _ (by linarith [hx_int.1, hsum1_x]) A₁ A₂ B₀
      have h2 : φ_idx 2 y = A₁ + b.coord 0 y • (A₀ - A₁) + b.coord 3 y • (B₂ - A₁) := by
        rw [hexp 2 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₁ B₂
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA21 (by rw [dist_comm A₀ A₁, dist_comm (b 0) (b 1)]; exact hdA10) hdA02
        hdB01 hdB02 hdB21 hdB20 hopp_base0 hopp_rev10
        (hx_int.2 2 (by decide)) (hx_int.2 3 (by decide))
        (hy_int.2 0 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · have h1 : φ_idx 0 x = A₁ + b.coord 2 x • (A₂ - A₁) + b.coord 3 x • (B₀ - A₁) := by
        rw [hexp 0 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        exact haff3 _ _ _ (by linarith [hx_int.1, hsum1_x]) A₁ A₂ B₀
      have h2 : φ_idx 3 y = A₁ + b.coord 2 y • (A₂ - A₁) + b.coord 0 y • (A₀ - A₁) := by
        rw [hexp 3 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid_swap _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₁ A₂
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base0 (hy_int.2 0 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · have h1 : φ_idx 1 x = A₂ + b.coord 0 x • (A₀ - A₂) + b.coord 3 x • (B₁ - A₂) := by
        rw [hexp 1 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₂ B₁
      have h2 : φ_idx 0 y = A₂ + b.coord 1 y • (A₁ - A₂) + b.coord 3 y • (B₀ - A₂) := by
        rw [hexp 0 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        exact haff3_mid _ _ _ (by linarith [hy_int.1, hsum1_y]) A₁ A₂ B₀
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA02 (by rw [dist_comm A₁ A₂, dist_comm (b 1) (b 2)]; exact hdA21) hdA10
        hdB12 hdB10 hdB02 hdB01 hopp_base1 hopp_rev21
        (hx_int.2 0 (by decide)) (hx_int.2 3 (by decide))
        (hy_int.2 1 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · exact hij rfl
    · have h1 : φ_idx 1 x = A₀ + b.coord 2 x • (A₂ - A₀) + b.coord 3 x • (B₁ - A₀) := by
        rw [hexp 1 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₂ B₁
      have h2 : φ_idx 2 y = A₀ + b.coord 1 y • (A₁ - A₀) + b.coord 3 y • (B₂ - A₀) := by
        rw [hexp 2 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₁ B₂
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA10 hdA20 hdA21 hdB20 hdB21 hdB10 hdB12 hopp_base2 hopp_rev02
        (hy_int.2 1 (by decide)) (hy_int.2 3 (by decide))
        (hx_int.2 2 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · have h1 : φ_idx 1 x = A₂ + b.coord 0 x • (A₀ - A₂) + b.coord 3 x • (B₁ - A₂) := by
        rw [hexp 1 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₂ B₁
      have h2 : φ_idx 3 y = A₂ + b.coord 0 y • (A₀ - A₂) + b.coord 1 y • (A₁ - A₂) := by
        rw [hexp 3 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_last _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₁ A₂
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base1 (hy_int.2 1 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · have h1 : φ_idx 2 x = A₁ + b.coord 0 x • (A₀ - A₁) + b.coord 3 x • (B₂ - A₁) := by
        rw [hexp 2 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₁ B₂
      have h2 : φ_idx 0 y = A₁ + b.coord 2 y • (A₂ - A₁) + b.coord 3 y • (B₀ - A₁) := by
        rw [hexp 0 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        exact haff3 _ _ _ (by linarith [hy_int.1, hsum1_y]) A₁ A₂ B₀
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA21 (by rw [dist_comm A₀ A₁, dist_comm (b 0) (b 1)]; exact hdA10) hdA02
        hdB01 hdB02 hdB21 hdB20 hopp_base0 hopp_rev10
        (hy_int.2 2 (by decide)) (hy_int.2 3 (by decide))
        (hx_int.2 0 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · have h1 : φ_idx 2 x = A₀ + b.coord 1 x • (A₁ - A₀) + b.coord 3 x • (B₂ - A₀) := by
        rw [hexp 2 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₁ B₂
      have h2 : φ_idx 1 y = A₀ + b.coord 2 y • (A₂ - A₀) + b.coord 3 y • (B₁ - A₀) := by
        rw [hexp 1 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₂ B₁
      rw [h1, h2] at heq_img
      exact unfolded_cones_disjoint
        (linIndep_three_of_basis b 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdA10 hdA20 hdA21 hdB20 hdB21 hdB10 hdB12 hopp_base2 hopp_rev02
        (hx_int.2 1 (by decide)) (hx_int.2 3 (by decide))
        (hy_int.2 2 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · exact hij rfl
    · have h1 : φ_idx 2 x = A₀ + b.coord 1 x • (A₁ - A₀) + b.coord 3 x • (B₂ - A₀) := by
        rw [hexp 2 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₁ B₂
      have h2 : φ_idx 3 y = A₀ + b.coord 1 y • (A₁ - A₀) + b.coord 2 y • (A₂ - A₀) := by
        rw [hexp 3 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₁ A₂
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base2 (hy_int.2 2 (by decide)) (hx_int.2 3 (by decide)) heq_img.symm
    · have h1 : φ_idx 3 x = A₁ + b.coord 2 x • (A₂ - A₁) + b.coord 0 x • (A₀ - A₁) := by
        rw [hexp 3 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid_swap _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₁ A₂
      have h2 : φ_idx 0 y = A₁ + b.coord 2 y • (A₂ - A₁) + b.coord 3 y • (B₀ - A₁) := by
        rw [hexp 0 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, zero_add]
        exact haff3 _ _ _ (by linarith [hy_int.1, hsum1_y]) A₁ A₂ B₀
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base0 (hx_int.2 0 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · have h1 : φ_idx 3 x = A₂ + b.coord 0 x • (A₀ - A₂) + b.coord 1 x • (A₁ - A₂) := by
        rw [hexp 3 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_last _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₁ A₂
      have h2 : φ_idx 1 y = A₂ + b.coord 0 y • (A₀ - A₂) + b.coord 3 y • (B₁ - A₂) := by
        rw [hexp 1 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3_mid _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₂ B₁
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base1 (hx_int.2 1 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · have h1 : φ_idx 3 x = A₀ + b.coord 1 x • (A₁ - A₀) + b.coord 2 x • (A₂ - A₀) := by
        rw [hexp 3 x, hx_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hx_int.1, hsum1_x]) A₀ A₁ A₂
      have h2 : φ_idx 2 y = A₀ + b.coord 1 y • (A₁ - A₀) + b.coord 3 y • (B₂ - A₀) := by
        rw [hexp 2 y, hy_int.1]; dsimp only [Qtab]; simp only [zero_smul, add_zero]
        exact haff3 _ _ _ (by linarith [hy_int.1, hsum1_y]) A₀ A₁ B₂
      rw [h1, h2] at heq_img
      exact base_lateral_disjoint hopp_base2 (hx_int.2 2 (by decide)) (hy_int.2 3 (by decide)) heq_img
    · exact hij rfl

private lemma unfold_tetrahedron_any (S : Finset E3) (hcard : S.card = 4)
    (hint : (interior (convexHull ℝ (S : Set E3))).Nonempty) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3)) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hint
  let F := stdFrame y₀
  refine F.hasUnfolding_of_image (convexHull ℝ (S : Set E3)) ?_
  rw [F.image_convexHull]
  let S' : Finset E3 := S.image F.fwd
  have hS'_coe : (S' : Set E3) = F.fwd '' (S : Set E3) := Finset.coe_image
  rw [← hS'_coe]
  have hS'_card : S'.card = 4 := by
    rw [Finset.card_image_of_injective S F.fwd_injective, hcard]
  have hzero : (0 : E3) ∈ interior (convexHull ℝ (S' : Set E3)) := by
    rw [hS'_coe, ← F.image_convexHull, ← F.image_interior]
    refine ⟨y₀, hy₀, ?_⟩
    change F.linFwd (y₀ - y₀) = 0
    rw [sub_self, map_zero]
  exact unfold_tetrahedron_zero S' hS'_card hzero

/-! ### Part 5: 5-vertex exposed-face machinery and Radon partition -/

private def face5 (p : Fin 5 → E3) (I : Finset (Fin 5)) : Set E3 :=
  convexHull ℝ (p '' (I : Set (Fin 5)))

private lemma face5_univ (p : Fin 5 → E3) :
    face5 p Finset.univ = convexHull ℝ (Set.range p) := by
  dsimp only [face5]
  rw [Finset.coe_univ, Set.image_univ]

private lemma mem_face5_iff (p : Fin 5 → E3) (I : Finset (Fin 5)) (x : E3) :
    x ∈ face5 p I ↔
      ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ I → c i = 0) ∧
        (∑ i : Fin 5, c i = 1) ∧ ∑ i : Fin 5, c i • p i = x := by
  classical
  let C : Set E3 :=
    {y | ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ I → c i = 0) ∧
      (∑ i : Fin 5, c i = 1) ∧ ∑ i : Fin 5, c i • p i = y}
  constructor
  · intro hx
    have hsub : p '' (I : Set (Fin 5)) ⊆ C := by
      rintro _ ⟨j, hjI, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0,
        fun i => by dsimp only; split_ifs <;> norm_num,
        fun i hi => by dsimp only; exact if_neg (fun (h : i = j) => hi (h ▸ Finset.mem_coe.mp hjI)),
        by simp,
        by simp⟩
    have hconv : Convex ℝ C := by
      rintro _ ⟨c₁, hc₁_nn, hc₁_z, hc₁_s, rfl⟩ _ ⟨c₂, hc₂_nn, hc₂_z, hc₂_s, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * c₁ i + b * c₂ i,
        fun i => add_nonneg (mul_nonneg ha (hc₁_nn i)) (mul_nonneg hb (hc₂_nn i)),
        fun i hi => by dsimp only; rw [hc₁_z i hi, hc₂_z i hi]; ring,
        ?_, ?_⟩
      · dsimp only; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc₁_s, hc₂_s, mul_one, hab]
      · dsimp only; simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    exact convexHull_min hsub hconv hx
  · rintro ⟨c, hc_nn, hc_z, hc_s, rfl⟩
    have hs_I : ∑ i ∈ I, c i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => hc_z i hi), hc_s]
    have hcomb_I : ∑ i ∈ I, c i • p i = ∑ i : Fin 5, c i • p i :=
      Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by rw [hc_z i hi, zero_smul])
    rw [← hcomb_I]
    exact (convex_convexHull ℝ (p '' (I : Set (Fin 5)))).sum_mem
      (fun i _ => hc_nn i) hs_I
      (fun i hi => subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩)

private lemma vertex_mem_face5_iff {p : Fin 5 → E3}
    (hirr : ∀ i : Fin 5, p i ∉ convexHull ℝ (p '' {j : Fin 5 | j ≠ i}))
    (I : Finset (Fin 5)) (i : Fin 5) :
    p i ∈ face5 p I ↔ i ∈ I := by
  constructor
  · intro hmem
    by_contra hi
    have hsub : p '' (I : Set (Fin 5)) ⊆ p '' {j : Fin 5 | j ≠ i} := by
      rintro _ ⟨j, hjI, rfl⟩
      exact ⟨j, fun h => hi (h ▸ Finset.mem_coe.mp hjI), rfl⟩
    exact hirr i (convexHull_mono hsub hmem)
  · intro hi
    exact subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩

private lemma face5_eq_iff {p : Fin 5 → E3}
    (hirr : ∀ i : Fin 5, p i ∉ convexHull ℝ (p '' {j : Fin 5 | j ≠ i}))
    (I J : Finset (Fin 5)) :
    face5 p I = face5 p J ↔ I = J := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  ext i
  rw [← vertex_mem_face5_iff hirr I i, ← vertex_mem_face5_iff hirr J i, h]

private lemma exposed_fin5_characterize (p : Fin 5 → E3) {F : Set E3}
    (hexp : IsExposed ℝ (convexHull ℝ (Set.range p)) F) (hF : F.Nonempty) :
    ∃ (l : StrongDual ℝ E3) (M : ℝ),
      (∀ i : Fin 5, l (p i) ≤ M) ∧
      (Finset.univ.filter (fun i : Fin 5 => l (p i) = M)).Nonempty ∧
      F = face5 p (Finset.univ.filter (fun i : Fin 5 => l (p i) = M)) := by
  obtain ⟨l, rfl⟩ := hexp hF
  let P := convexHull ℝ (Set.range p)
  have hP_eq : P = face5 p Finset.univ := (face5_univ p).symm
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 5 => l (p i))
  let I : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => l (p i) = M)
  have hM_ge : ∀ i : Fin 5, l (p i) ≤ M :=
    fun i => Finset.le_sup' (fun j : Fin 5 => l (p j)) (Finset.mem_univ i)
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 5 => l (p i))
  have hI_ne : I.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max.symm⟩⟩
  have hl_le : ∀ y ∈ P, l y ≤ M := by
    intro y hy
    rw [hP_eq] at hy
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ y).mp hy
    rw [map_sum]
    calc ∑ i : Fin 5, l (c i • p i)
        = ∑ i : Fin 5, c i * l (p i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [l.map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin 5, c i * M :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM_ge i) (hc_nn i)
      _ = (∑ i : Fin 5, c i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hc_s, one_mul]
  refine ⟨l, M, hM_ge, hI_ne, ?_⟩
  ext x
  change (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x) ↔ x ∈ face5 p I
  constructor
  · rintro ⟨hxP, hmax⟩
    have hp_max_P : p i_max ∈ P := subset_convexHull ℝ _ ⟨i_max, rfl⟩
    have hlx_eq : l x = M := le_antisymm (hl_le x hxP) (by have := hmax (p i_max) hp_max_P; linarith [hi_max])
    rw [hP_eq] at hxP
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ x).mp hxP
    rw [mem_face5_iff]
    refine ⟨c, hc_nn, fun i hiI => ?_, hc_s, rfl⟩
    have hdiff0 : ∑ j : Fin 5, c j * (M - l (p j)) = 0 := by
      have h1 : ∑ j : Fin 5, c j * (M - l (p j)) =
          (∑ j : Fin 5, c j) * M - ∑ j : Fin 5, l (c j • p j) := by
        simp_rw [mul_sub, l.map_smul, smul_eq_mul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [h1, hc_s, one_mul, ← map_sum, hlx_eq, sub_self]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ c j * (M - l (p j)) :=
      fun j _ => mul_nonneg (hc_nn j) (sub_nonneg.mpr (hM_ge j))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff0 i (Finset.mem_univ i)
    have hneM : M - l (p i) ≠ 0 := fun h0 =>
      hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (sub_eq_zero.mp h0).symm⟩)
    exact (mul_eq_zero.mp hterm0).resolve_right hneM
  · intro hxI
    obtain ⟨c, hc_nn, hc_z, hc_s, rfl⟩ := (mem_face5_iff p I x).mp hxI
    have hxP : (∑ i : Fin 5, c i • p i) ∈ P := by
      rw [hP_eq, mem_face5_iff]
      exact ⟨c, hc_nn, fun _ h => False.elim (h (Finset.mem_univ _)), hc_s, rfl⟩
    refine ⟨hxP, fun y hyP => ?_⟩
    have hlx : l (∑ i : Fin 5, c i • p i) = M := by
      rw [map_sum]
      have hpt : ∀ j : Fin 5, l (c j • p j) = c j * M := by
        intro j
        rw [l.map_smul, smul_eq_mul]
        by_cases hj : j ∈ I
        · rw [(Finset.mem_filter.mp hj).2]
        · rw [hc_z j hj, zero_mul, zero_mul]
      simp_rw [hpt]
      rw [← Finset.sum_mul, hc_s, one_mul]
    rw [hlx]
    exact hl_le y hyP

private noncomputable def mkDual3 (a b c : ℝ) : StrongDual ℝ E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : E3 => a * x 0 + b * x 1 + c * x 2
      map_add' := fun x y => by simp only [PiLp.add_apply]; ring
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma mkDual3_apply (a b c : ℝ) (x : E3) :
    mkDual3 a b c x = a * x 0 + b * x 1 + c * x 2 := rfl

private lemma isExposed_face5_of_dual (p : Fin 5 → E3) (I : Finset (Fin 5))
    (hI : I.Nonempty) (l : StrongDual ℝ E3) (M : ℝ)
    (heqM : ∀ i ∈ I, l (p i) = M)
    (hltM : ∀ i, i ∉ I → l (p i) < M) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) (face5 p I) := by
  intro _
  let P := convexHull ℝ (Set.range p)
  have hP_eq : P = face5 p Finset.univ := (face5_univ p).symm
  obtain ⟨i₀, hi₀⟩ := hI
  have hpi₀_P : p i₀ ∈ P := subset_convexHull ℝ _ ⟨i₀, rfl⟩
  have hl_leM : ∀ y ∈ P, l y ≤ M := by
    intro y hy
    rw [hP_eq] at hy
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ y).mp hy
    rw [map_sum]
    calc ∑ i : Fin 5, l (c i • p i)
        = ∑ i : Fin 5, c i * l (p i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [l.map_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin 5, c i * M := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc_nn i)
            by_cases hi : i ∈ I
            · exact le_of_eq (heqM i hi)
            · exact le_of_lt (hltM i hi)
      _ = (∑ i : Fin 5, c i) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hc_s, one_mul]
  refine ⟨l, ?_⟩
  ext x
  change x ∈ face5 p I ↔ (x ∈ P ∧ ∀ y ∈ P, l y ≤ l x)
  constructor
  · intro hxI
    obtain ⟨c, hc_nn, hc_z, hc_s, rfl⟩ := (mem_face5_iff p I x).mp hxI
    have hxP : (∑ i : Fin 5, c i • p i) ∈ P := by
      rw [hP_eq, mem_face5_iff]
      exact ⟨c, hc_nn, fun _ h => False.elim (h (Finset.mem_univ _)), hc_s, rfl⟩
    have hlxM : l (∑ i : Fin 5, c i • p i) = M := by
      rw [map_sum]
      have hpt : ∀ i : Fin 5, l (c i • p i) = c i * M := by
        intro i
        rw [l.map_smul, smul_eq_mul]
        by_cases hi : i ∈ I
        · rw [heqM i hi]
        · rw [hc_z i hi, zero_mul, zero_mul]
      simp_rw [hpt]
      rw [← Finset.sum_mul, hc_s, one_mul]
    refine ⟨hxP, fun y hyP => ?_⟩
    rw [hlxM]
    exact hl_leM y hyP
  · rintro ⟨hxP, hmax⟩
    have hlxM : l x = M := le_antisymm (hl_leM x hxP) (by have := hmax (p i₀) hpi₀_P; rwa [heqM i₀ hi₀] at this)
    rw [hP_eq] at hxP
    obtain ⟨c, hc_nn, _, hc_s, rfl⟩ := (mem_face5_iff p Finset.univ x).mp hxP
    rw [mem_face5_iff]
    refine ⟨c, hc_nn, fun i hi => ?_, hc_s, rfl⟩
    have hsum0 : ∑ j : Fin 5, c j * (M - l (p j)) = 0 := by
      have : ∑ j : Fin 5, c j * (M - l (p j)) = (∑ j : Fin 5, c j) * M - l (∑ j : Fin 5, c j • p j) := by
        rw [map_sum]
        simp_rw [mul_sub, l.map_smul, smul_eq_mul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [this, hc_s, one_mul, hlxM, sub_self]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ c j * (M - l (p j)) := by
      intro j _
      refine mul_nonneg (hc_nn j) ?_
      by_cases hj : j ∈ I
      · rw [heqM j hj, sub_self]
      · exact le_of_lt (sub_pos.mpr (hltM j hj))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt (sub_pos.mpr (hltM i hi)))

private lemma face5_inter_of_duals (p : Fin 5 → E3) (I₁ I₂ : Finset (Fin 5))
    (l₁ l₂ : StrongDual ℝ E3) (M₁ M₂ : ℝ)
    (_h1z : ∀ i ∈ I₁, l₁ (p i) = M₁) (_h1n : ∀ i, i ∉ I₁ → l₁ (p i) < M₁)
    (h2z : ∀ i ∈ I₂, l₂ (p i) = M₂) (h2n : ∀ i, i ∉ I₂ → l₂ (p i) < M₂) :
    face5 p I₁ ∩ face5 p I₂ = face5 p (I₁ ∩ I₂) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_inter
      (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right))))
  rintro x ⟨hx1, hx2⟩
  obtain ⟨c₁, hc₁_nn, hc₁_z, hc₁_s, hcomb1⟩ := (mem_face5_iff p I₁ x).mp hx1
  obtain ⟨c₂, _, hc₂_z, hc₂_s, hcomb2⟩ := (mem_face5_iff p I₂ x).mp hx2
  have hl₂x : l₂ x = M₂ := by
    rw [← hcomb2, map_sum]
    have hpt : ∀ i : Fin 5, l₂ (c₂ i • p i) = c₂ i * M₂ := by
      intro i
      rw [l₂.map_smul, smul_eq_mul]
      by_cases hi : i ∈ I₂
      · rw [h2z i hi]
      · rw [hc₂_z i hi, zero_mul, zero_mul]
    simp_rw [hpt]
    rw [← Finset.sum_mul, hc₂_s, one_mul]
  rw [mem_face5_iff]
  refine ⟨c₁, hc₁_nn, fun i hi12 => ?_, hc₁_s, hcomb1⟩
  by_cases hi1 : i ∈ I₁
  · have hi2 : i ∉ I₂ := fun h => hi12 (Finset.mem_inter.mpr ⟨hi1, h⟩)
    have hsum0 : ∑ j : Fin 5, c₁ j * (M₂ - l₂ (p j)) = 0 := by
      have : ∑ j : Fin 5, c₁ j * (M₂ - l₂ (p j)) = (∑ j : Fin 5, c₁ j) * M₂ - l₂ x := by
        rw [← hcomb1, map_sum]
        simp_rw [mul_sub, l₂.map_smul, smul_eq_mul]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [this, hc₁_s, one_mul, hl₂x, sub_self]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ c₁ j * (M₂ - l₂ (p j)) := by
      intro j _
      refine mul_nonneg (hc₁_nn j) ?_
      by_cases hj : j ∈ I₂
      · rw [h2z j hj, sub_self]
      · exact le_of_lt (sub_pos.mpr (h2n j hj))
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt (sub_pos.mpr (h2n i hi2)))
  · exact hc₁_z i hi1

private lemma finrank_face5_pair (p : Fin 5 → E3) {a b : Fin 5}
    (hp : p a ≠ p b) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p {a, b})) = 1 := by
  have hv : vectorSpan ℝ (face5 p {a, b}) = vectorSpan ℝ ({p a, p b} : Set E3) := by
    dsimp only [face5]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    congr 1
    ext x; simp; tauto
  rw [hv, vectorSpan_pair]
  exact finrank_span_singleton (by simp [vsub_eq_sub, sub_eq_zero, hp])

private lemma finrank_face5_triple (p : Fin 5 → E3) {a b c : Fin 5}
    (hlin : LinearIndependent ℝ ![p b - p a, p c - p a]) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p {a, b, c})) = 2 := by
  have hv : vectorSpan ℝ (face5 p {a, b, c}) =
      Submodule.span ℝ (Set.range ![p b - p a, p c - p a]) := by
    dsimp only [face5]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    have himg : p '' (({a, b, c} : Finset (Fin 5)) : Set (Fin 5)) = {p a, p b, p c} := by
      ext x; simp; tauto
    have hpa_ne_pb : p b ≠ p a := fun h =>
      hlin.ne_zero (0 : Fin 2) (by simpa [sub_eq_zero] using h)
    have hpa_ne_pc : p c ≠ p a := fun h =>
      hlin.ne_zero (1 : Fin 2) (by simpa [sub_eq_zero] using h)
    rw [himg, vectorSpan_eq_span_vsub_set_right_ne ℝ (Set.mem_insert (p a) {p b, p c})]
    have hsdiff : ({p a, p b, p c} : Set E3) \ {p a} = {p b, p c} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hne⟩
        · exact False.elim (hne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hpa_ne_pb⟩
        · exact ⟨Or.inr (Or.inr rfl), hpa_ne_pc⟩
    rw [hsdiff]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, vsub_eq_sub,
      Set.mem_range]
    constructor
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨p b, Or.inl rfl, rfl⟩
      · exact ⟨p c, Or.inr rfl, rfl⟩
  rw [hv, finrank_span_eq_card hlin, Fintype.card_fin]

private lemma finrank_face5_planar_ge_triple (p : Fin 5 → E3) (I : Finset (Fin 5))
    {a b c : Fin 5} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I)
    (hlin : LinearIndependent ℝ ![p b - p a, p c - p a])
    (hz : ∀ i ∈ I, (p i) 2 = 0) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p I)) = 2 := by
  have hsub_set : ({a, b, c} : Finset (Fin 5)) ⊆ I := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hle_low : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (face5 p I)) := by
    rw [← finrank_face5_triple p hlin]
    exact Submodule.finrank_mono
      (vectorSpan_mono ℝ (convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub_set))))
  let zMap : E3 →ₗ[ℝ] ℝ :=
    { toFun := fun x : E3 => x 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub_ker : vectorSpan ℝ (face5 p I) ≤ LinearMap.ker zMap := by
    dsimp only [face5]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_def,
        Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    change (p i - p j) 2 = 0
    simp [hz i (Finset.mem_coe.mp hi), hz j (Finset.mem_coe.mp hj)]
  have hker_lt : Module.finrank ℝ (LinearMap.ker zMap) ≤ 2 := by
    have hne : LinearMap.ker zMap ≠ ⊤ := by
      intro htop
      have hmem : (!₂[0, 0, 1] : E3) ∈ LinearMap.ker zMap := by rw [htop]; trivial
      change (!₂[0, 0, 1] : E3) 2 = 0 at hmem
      simp at hmem
    have hfin := Submodule.finrank_lt hne
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    omega
  exact le_antisymm ((Submodule.finrank_mono hsub_ker).trans hker_lt) hle_low

private lemma radon_split_five (S : Finset E3) (hcard : S.card = 5)
    (hirr : ∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) :
    ∃ q : Fin 5 → E3,
      Function.Injective q ∧
      Set.range q = (S : Set E3) ∧
      (∀ i : Fin 5, q i ∉ convexHull ℝ (q '' {j : Fin 5 | j ≠ i})) ∧
      ((∃ α₀ α₂ β₁ β₃ : ℝ,
          0 < α₀ ∧ 0 < α₂ ∧ α₀ + α₂ = 1 ∧
          0 < β₁ ∧ 0 < β₃ ∧ β₁ + β₃ = 1 ∧
          α₀ • q 0 + α₂ • q 2 = β₁ • q 1 + β₃ • q 3) ∨
       (∃ α₀ α₁ α₂ β₃ β₄ : ℝ,
          0 < α₀ ∧ 0 < α₁ ∧ 0 < α₂ ∧ α₀ + α₁ + α₂ = 1 ∧
          0 < β₃ ∧ 0 < β₄ ∧ β₃ + β₄ = 1 ∧
          α₀ • q 0 + α₁ • q 1 + α₂ • q 2 = β₃ • q 3 + β₄ • q 4)) := by
  classical
  have hcard_coe : Fintype.card S = 5 := by simpa using hcard
  let eS : Fin 5 ≃ S := (Fintype.equivFinOfCardEq hcard_coe).symm
  let p₀ : Fin 5 → E3 := fun i => (eS i).1
  have hp₀_inj : Function.Injective p₀ := fun i j h => eS.injective (Subtype.ext h)
  have hp₀_range : Set.range p₀ = (S : Set E3) := by
    ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (eS i).2, fun hx => ⟨eS.symm ⟨x, hx⟩, by simp [p₀]⟩⟩
  have hp₀_irr : ∀ i : Fin 5, p₀ i ∉ convexHull ℝ (p₀ '' {j : Fin 5 | j ≠ i}) := by
    intro i hmem
    have hsub : p₀ '' {j : Fin 5 | j ≠ i} ⊆ (S : Set E3) \ {p₀ i} := by
      rintro _ ⟨j, hji, rfl⟩
      exact ⟨(eS j).2, fun h => hji (hp₀_inj h)⟩
    exact hirr (p₀ i) (eS i).2 (convexHull_mono hsub hmem)
  have hnot_aff : ¬ AffineIndependent ℝ p₀ := by
    intro haff
    have h1 := haff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range p₀)) ≤ Module.finrank ℝ E3 :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    omega
  have hnot_lin : ¬ LinearIndependent ℝ (fun k : Fin 4 => p₀ k.succ - p₀ 0) := by
    intro hlin
    let eIdx : {j : Fin 5 // j ≠ 0} ≃ Fin 4 :=
      { toFun := fun ⟨j, hj⟩ => j.pred hj
        invFun := fun k => ⟨k.succ, Fin.succ_ne_zero k⟩
        left_inv := fun ⟨j, hj⟩ => Subtype.ext (Fin.succ_pred j hj)
        right_inv := fun k => Fin.pred_succ k }
    have hcomp : (fun j : {j : Fin 5 // j ≠ 0} => p₀ j.1 - p₀ 0) =
        (fun k : Fin 4 => p₀ k.succ - p₀ 0) ∘ eIdx := by
      funext ⟨j, hj⟩
      change p₀ j - p₀ 0 = p₀ (j.pred hj).succ - p₀ 0
      rw [Fin.succ_pred]
    have hlin' : LinearIndependent ℝ (fun j : {j : Fin 5 // j ≠ 0} => p₀ j.1 - p₀ 0) := by
      rw [hcomp]
      exact hlin.comp eIdx eIdx.injective
    exact hnot_aff ((affineIndependent_iff_linearIndependent_vsub ℝ p₀ 0).mpr hlin')
  rw [Fintype.linearIndependent_iff] at hnot_lin
  push Not at hnot_lin
  obtain ⟨g, hg_sum, k₀, hgk₀⟩ := hnot_lin
  let w₀ : Fin 5 → ℝ := Fin.cons (-∑ k : Fin 4, g k) g
  have hw₀_sum : ∑ i : Fin 5, w₀ i = 0 := by
    dsimp only [w₀]
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    ring
  have hw₀_vec : ∑ i : Fin 5, w₀ i • p₀ i = 0 := by
    dsimp only [w₀]
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [neg_smul, Finset.sum_smul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
    simpa only [smul_sub] using hg_sum
  have hw₀_ne : w₀ k₀.succ ≠ 0 := by
    dsimp only [w₀]; rw [Fin.cons_succ]; exact hgk₀
  -- Neither Pos(u) nor Neg(u) can have card ≤ 1 for any nonzero Radon relation u on p₀
  have htwo_le_pos : ∀ u : Fin 5 → ℝ,
      (∑ i : Fin 5, u i = 0) → (∑ i : Fin 5, u i • p₀ i = 0) → (∃ i, u i ≠ 0) →
      2 ≤ (Finset.univ.filter (fun i : Fin 5 => 0 < u i)).card := by
    intro u hu_s hu_v ⟨i_nz, hi_nz⟩
    let Pset := Finset.univ.filter (fun i : Fin 5 => 0 < u i)
    have hP_ne : Pset.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle0 : ∀ i ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ -u i := by
        intro i _
        have : i ∉ Pset := by simp [hemp]
        have : ¬ 0 < u i := fun h => this (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        linarith
      have hsum_neg : ∑ i : Fin 5, (-u i) = 0 := by rw [Finset.sum_neg_distrib, hu_s, neg_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hle0).mp hsum_neg i_nz (Finset.mem_univ _)
      exact hi_nz (neg_eq_zero.mp h0)
    by_contra hlt2
    change ¬ 2 ≤ Pset.card at hlt2
    have hcard1 : Pset.card = 1 := by
      have := Finset.Nonempty.card_pos hP_ne
      omega
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard1
    have hk_in : k ∈ Pset := by rw [hk_eq]; simp
    have huk_pos : 0 < u k := (Finset.mem_filter.mp hk_in).2
    have hother_le : ∀ i : Fin 5, i ≠ k → u i ≤ 0 := by
      intro i hik
      by_contra hgt
      push Not at hgt
      have hiP : i ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [hk_eq, Finset.mem_singleton] at hiP
      exact hik hiP
    let c : Fin 5 → ℝ := fun i => if i = k then 0 else (-u i) / u k
    have hc_nn : ∀ i : Fin 5, 0 ≤ c i := by
      intro i; dsimp only [c]
      split_ifs with hik
      · norm_num
      · exact div_nonneg (by linarith [hother_le i hik]) (le_of_lt huk_pos)
    have hc_s : ∑ i : Fin 5, c i = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hck : c k = 0 := if_pos rfl
      have hrest : ∑ i ∈ Finset.univ.erase k, c i =
          (∑ i ∈ Finset.univ.erase k, (-u i)) / u k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
      have hsum_u : u k + ∑ i ∈ Finset.univ.erase k, u i = 0 := by
        rw [Finset.add_sum_erase Finset.univ u (Finset.mem_univ k)]; exact hu_s
      have hneg_u : ∑ i ∈ Finset.univ.erase k, (-u i) = u k := by
        rw [Finset.sum_neg_distrib]; linarith
      rw [hck, zero_add, hrest, hneg_u, div_self (ne_of_gt huk_pos)]
    have hc_comb : ∑ i : Fin 5, c i • p₀ i = p₀ k := by
      have hsum_v : u k • p₀ k + ∑ i ∈ Finset.univ.erase k, u i • p₀ i = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun i => u i • p₀ i) (Finset.mem_univ k)]
        exact hu_v
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hck : c k • p₀ k = 0 := by dsimp only [c]; rw [if_pos rfl, zero_smul]
      rw [hck, zero_add]
      have hrest : ∑ i ∈ Finset.univ.erase k, c i • p₀ i =
          (u k)⁻¹ • ∑ i ∈ Finset.univ.erase k, (-u i) • p₀ i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [c]
        rw [if_neg (Finset.mem_erase.mp hi).1, div_eq_inv_mul, mul_smul]
      have hneg_v : ∑ i ∈ Finset.univ.erase k, (-u i) • p₀ i = u k • p₀ k := by
        simp_rw [neg_smul]
        rw [Finset.sum_neg_distrib]
        calc -∑ i ∈ Finset.univ.erase k, u i • p₀ i
            = u k • p₀ k - (u k • p₀ k + ∑ i ∈ Finset.univ.erase k, u i • p₀ i) := by abel
          _ = u k • p₀ k := by rw [hsum_v, sub_zero]
      rw [hrest, hneg_v, inv_smul_smul₀ (ne_of_gt huk_pos)]
    have hmem : p₀ k ∈ face5 p₀ (Finset.univ.erase k) := by
      rw [mem_face5_iff]
      refine ⟨c, hc_nn, fun i hi => ?_, hc_s, hc_comb⟩
      have hik : i = k := by
        by_contra hne
        exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
      dsimp only [c]; exact if_pos hik
    exact absurd ((vertex_mem_face5_iff hp₀_irr (Finset.univ.erase k) k).mp hmem)
      (Finset.notMem_erase k _)
  -- Replace w₀ by -w₀ if Pos has 2 and Neg has 3 so Pos has ≥ Neg
  let Pos0 := Finset.univ.filter (fun i : Fin 5 => 0 < w₀ i)
  let Neg0 := Finset.univ.filter (fun i : Fin 5 => 0 < -w₀ i)
  have hPos0_ge2 : 2 ≤ Pos0.card := htwo_le_pos w₀ hw₀_sum hw₀_vec ⟨k₀.succ, hw₀_ne⟩
  have hNeg0_ge2 : 2 ≤ Neg0.card := htwo_le_pos (fun i => -w₀ i)
    (by simp [Finset.sum_neg_distrib, hw₀_sum])
    (by simp [neg_smul, Finset.sum_neg_distrib, hw₀_vec])
    ⟨k₀.succ, neg_ne_zero.mpr hw₀_ne⟩
  let w : Fin 5 → ℝ := if Pos0.card = 2 ∧ Neg0.card = 3 then (fun i => -w₀ i) else w₀
  have hw_sum : ∑ i : Fin 5, w i = 0 := by
    dsimp only [w]; split_ifs <;> simp [Finset.sum_neg_distrib, hw₀_sum]
  have hw_vec : ∑ i : Fin 5, w i • p₀ i = 0 := by
    dsimp only [w]; split_ifs <;> simp [neg_smul, Finset.sum_neg_distrib, hw₀_vec]
  let Pos := Finset.univ.filter (fun i : Fin 5 => 0 < w i)
  let Neg := Finset.univ.filter (fun i : Fin 5 => w i < 0)
  have hdisj_PN : Disjoint Pos Neg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hcard_le5 : Pos.card + Neg.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisj_PN]
    exact (Finset.card_le_univ _).trans (by simp)
  have hPN_cases : (Pos.card = 2 ∧ Neg.card = 2) ∨ (Pos.card = 3 ∧ Neg.card = 2) := by
    have hdisj0 : Disjoint Pos0 Neg0 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hle0 : Pos0.card + Neg0.card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hdisj0]
      exact (Finset.card_le_univ _).trans (by simp)
    by_cases h23 : Pos0.card = 2 ∧ Neg0.card = 3
    · right
      have hPos_eq : Pos = Neg0 := by
        ext i; simp only [Pos, Neg0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_pos h23]
      have hNeg_eq : Neg = Pos0 := by
        ext i; simp only [Neg, Pos0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_pos h23]; exact neg_lt_zero
      rw [hPos_eq, hNeg_eq]; exact ⟨h23.2, h23.1⟩
    · have hPos_eq : Pos = Pos0 := by
        ext i; simp only [Pos, Pos0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_neg h23]
      have hNeg_eq : Neg = Neg0 := by
        ext i; simp only [Neg, Neg0, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [w]; rw [if_neg h23]; exact neg_pos.symm
      rw [hPos_eq, hNeg_eq]
      omega
  have hperm_lift : ∀ σ : Fin 5 ≃ Fin 5,
      Function.Injective (p₀ ∘ σ) ∧
      Set.range (p₀ ∘ σ) = (S : Set E3) ∧
      (∀ i : Fin 5, (p₀ ∘ σ) i ∉ convexHull ℝ ((p₀ ∘ σ) '' {j : Fin 5 | j ≠ i})) := by
    intro σ
    refine ⟨hp₀_inj.comp σ.injective, ?_, fun i => ?_⟩
    · rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, hp₀_range]
    · have himg : (p₀ ∘ σ) '' {j : Fin 5 | j ≠ i} = p₀ '' {k : Fin 5 | k ≠ σ i} := by
        ext x
        simp only [Set.mem_image, Function.comp_apply]
        exact ⟨fun ⟨j, hj, hx⟩ => ⟨σ j, σ.injective.ne hj, hx⟩,
               fun ⟨k, hk, hx⟩ => ⟨σ.symm k, fun h => hk (by rw [← h, σ.apply_symm_apply]),
                 by simpa using hx⟩⟩
      rw [Function.comp_apply, himg]
      exact hp₀_irr (σ i)
  rcases hPN_cases with ⟨hP2, hN2⟩ | ⟨hP3, hN2⟩
  · -- Case (2, 2): Quadrilateral Pyramid
    obtain ⟨i₀, i₂, hi02, hPos_pair⟩ := Finset.card_eq_two.mp hP2
    obtain ⟨i₁, i₃, hi13, hNeg_pair⟩ := Finset.card_eq_two.mp hN2
    have hcompl1 : (Pos ∪ Neg)ᶜ.card = 1 := by
      have htot := Finset.card_add_card_compl (Pos ∪ Neg)
      rw [Finset.card_union_of_disjoint hdisj_PN, hP2, hN2, Fintype.card_fin] at htot
      omega
    obtain ⟨i₄, hCompl_sing⟩ := Finset.card_eq_one.mp hcompl1
    have hi₀P : i₀ ∈ Pos := by rw [hPos_pair]; simp
    have hi₂P : i₂ ∈ Pos := by rw [hPos_pair]; simp
    have hi₁N : i₁ ∈ Neg := by rw [hNeg_pair]; simp
    have hi₃N : i₃ ∈ Neg := by rw [hNeg_pair]; simp
    have hi₄C : i₄ ∈ (Pos ∪ Neg)ᶜ := by rw [hCompl_sing]; simp
    have hi₄_notP : i₄ ∉ Pos := fun h => (Finset.mem_compl.mp hi₄C) (Finset.mem_union_left _ h)
    have hi₄_notN : i₄ ∉ Neg := fun h => (Finset.mem_compl.mp hi₄C) (Finset.mem_union_right _ h)
    have hwi₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀P).2
    have hwi₂ : 0 < w i₂ := (Finset.mem_filter.mp hi₂P).2
    have hwi₁ : w i₁ < 0 := (Finset.mem_filter.mp hi₁N).2
    have hwi₃ : w i₃ < 0 := (Finset.mem_filter.mp hi₃N).2
    have hwi₄ : w i₄ = 0 := by
      have h1 : ¬ 0 < w i₄ := fun h => hi₄_notP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : ¬ w i₄ < 0 := fun h => hi₄_notN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      linarith
    let f : Fin 5 → Fin 5
      | 0 => i₀ | 1 => i₁ | 2 => i₂ | 3 => i₃ | 4 => i₄
    have hf_inj : Function.Injective f := by
      have hPN : ∀ a ∈ Pos, ∀ b ∈ Neg, a ≠ b :=
        fun a ha b hb h => Finset.disjoint_left.mp hdisj_PN ha (h ▸ hb)
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals dsimp only [f] at hab
      all_goals first
        | rfl
        | exact False.elim (hi02 hab)
        | exact False.elim (hi02 hab.symm)
        | exact False.elim (hi13 hab)
        | exact False.elim (hi13 hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₁N hab)
        | exact False.elim (hPN _ hi₀P _ hi₁N hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₃N hab)
        | exact False.elim (hPN _ hi₀P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₁N hab)
        | exact False.elim (hPN _ hi₂P _ hi₁N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₃N hab)
        | exact False.elim (hPN _ hi₂P _ hi₃N hab.symm)
        | exact False.elim (hi₄_notP (hab ▸ hi₀P))
        | exact False.elim (hi₄_notP (hab ▸ hi₂P))
        | exact False.elim (hi₄_notN (hab ▸ hi₁N))
        | exact False.elim (hi₄_notN (hab ▸ hi₃N))
    let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hpl := hperm_lift σ
    refine ⟨p₀ ∘ σ, hpl.1, hpl.2.1, hpl.2.2, Or.inl ?_⟩
    have hsum_σ : ∑ k : Fin 5, w (σ k) = 0 := by
      rw [Equiv.sum_comp σ]; exact hw_sum
    have hvec_σ : ∑ k : Fin 5, w (σ k) • p₀ (σ k) = 0 := by
      rw [Equiv.sum_comp σ (fun x => w x • p₀ x)]; exact hw_vec
    rw [Fin.sum_univ_five] at hsum_σ hvec_σ
    change w i₀ + w i₁ + w i₂ + w i₃ + w i₄ = 0 at hsum_σ
    change w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ + w i₄ • p₀ i₄ = 0 at hvec_σ
    rw [hwi₄, add_zero] at hsum_σ
    rw [hwi₄, zero_smul, add_zero] at hvec_σ
    let S_val : ℝ := w i₀ + w i₂
    have hS_pos : 0 < S_val := by dsimp only [S_val]; linarith
    refine ⟨w i₀ / S_val, w i₂ / S_val, (-w i₁) / S_val, (-w i₃) / S_val,
      div_pos hwi₀ hS_pos, div_pos hwi₂ hS_pos, ?_,
      div_pos (by linarith) hS_pos, div_pos (by linarith) hS_pos, ?_, ?_⟩
    · rw [← add_div, div_self (ne_of_gt hS_pos)]
    · have : -w i₁ + -w i₃ = S_val := by dsimp only [S_val]; linarith
      rw [← add_div, this, div_self (ne_of_gt hS_pos)]
    · change (w i₀ / S_val) • p₀ i₀ + (w i₂ / S_val) • p₀ i₂ =
        ((-w i₁) / S_val) • p₀ i₁ + ((-w i₃) / S_val) • p₀ i₃
      have hbal : w i₀ • p₀ i₀ + w i₂ • p₀ i₂ = (-w i₁) • p₀ i₁ + (-w i₃) • p₀ i₃ := by
        simp only [neg_smul]
        exact eq_of_sub_eq_zero (by
          calc (w i₀ • p₀ i₀ + w i₂ • p₀ i₂) - (-(w i₁ • p₀ i₁) + -(w i₃ • p₀ i₃))
              = w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ := by abel
            _ = 0 := hvec_σ)
      simp_rw [div_eq_inv_mul, mul_smul, ← smul_add, hbal]
  · -- Case (3, 2): Triangular Bipyramid
    obtain ⟨i₀, i₁, i₂, hi01, hi02, hi12, hPos_tri⟩ := Finset.card_eq_three.mp hP3
    obtain ⟨i₃, i₄, hi34, hNeg_pair⟩ := Finset.card_eq_two.mp hN2
    have hi₀P : i₀ ∈ Pos := by rw [hPos_tri]; simp
    have hi₁P : i₁ ∈ Pos := by rw [hPos_tri]; simp
    have hi₂P : i₂ ∈ Pos := by rw [hPos_tri]; simp
    have hi₃N : i₃ ∈ Neg := by rw [hNeg_pair]; simp
    have hi₄N : i₄ ∈ Neg := by rw [hNeg_pair]; simp
    have hwi₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀P).2
    have hwi₁ : 0 < w i₁ := (Finset.mem_filter.mp hi₁P).2
    have hwi₂ : 0 < w i₂ := (Finset.mem_filter.mp hi₂P).2
    have hwi₃ : w i₃ < 0 := (Finset.mem_filter.mp hi₃N).2
    have hwi₄ : w i₄ < 0 := (Finset.mem_filter.mp hi₄N).2
    let f : Fin 5 → Fin 5
      | 0 => i₀ | 1 => i₁ | 2 => i₂ | 3 => i₃ | 4 => i₄
    have hf_inj : Function.Injective f := by
      have hPN : ∀ a ∈ Pos, ∀ b ∈ Neg, a ≠ b :=
        fun a ha b hb h => Finset.disjoint_left.mp hdisj_PN ha (h ▸ hb)
      intro a b hab
      fin_cases a <;> fin_cases b
      all_goals dsimp only [f] at hab
      all_goals first
        | rfl
        | exact False.elim (hi01 hab) | exact False.elim (hi01 hab.symm)
        | exact False.elim (hi02 hab) | exact False.elim (hi02 hab.symm)
        | exact False.elim (hi12 hab) | exact False.elim (hi12 hab.symm)
        | exact False.elim (hi34 hab) | exact False.elim (hi34 hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₃N hab) | exact False.elim (hPN _ hi₀P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₀P _ hi₄N hab) | exact False.elim (hPN _ hi₀P _ hi₄N hab.symm)
        | exact False.elim (hPN _ hi₁P _ hi₃N hab) | exact False.elim (hPN _ hi₁P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₁P _ hi₄N hab) | exact False.elim (hPN _ hi₁P _ hi₄N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₃N hab) | exact False.elim (hPN _ hi₂P _ hi₃N hab.symm)
        | exact False.elim (hPN _ hi₂P _ hi₄N hab) | exact False.elim (hPN _ hi₂P _ hi₄N hab.symm)
    let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hpl := hperm_lift σ
    refine ⟨p₀ ∘ σ, hpl.1, hpl.2.1, hpl.2.2, Or.inr ?_⟩
    have hsum_σ : ∑ k : Fin 5, w (σ k) = 0 := by rw [Equiv.sum_comp σ]; exact hw_sum
    have hvec_σ : ∑ k : Fin 5, w (σ k) • p₀ (σ k) = 0 := by
      rw [Equiv.sum_comp σ (fun x => w x • p₀ x)]; exact hw_vec
    rw [Fin.sum_univ_five] at hsum_σ hvec_σ
    change w i₀ + w i₁ + w i₂ + w i₃ + w i₄ = 0 at hsum_σ
    change w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ + w i₄ • p₀ i₄ = 0 at hvec_σ
    let S_val : ℝ := w i₀ + w i₁ + w i₂
    have hS_pos : 0 < S_val := by dsimp only [S_val]; linarith
    refine ⟨w i₀ / S_val, w i₁ / S_val, w i₂ / S_val, (-w i₃) / S_val, (-w i₄) / S_val,
      div_pos hwi₀ hS_pos, div_pos hwi₁ hS_pos, div_pos hwi₂ hS_pos, ?_,
      div_pos (by linarith) hS_pos, div_pos (by linarith) hS_pos, ?_, ?_⟩
    · rw [← add_div, ← add_div, div_self (ne_of_gt hS_pos)]
    · have : -w i₃ + -w i₄ = S_val := by dsimp only [S_val]; linarith
      rw [← add_div, this, div_self (ne_of_gt hS_pos)]
    · change (w i₀ / S_val) • p₀ i₀ + (w i₁ / S_val) • p₀ i₁ + (w i₂ / S_val) • p₀ i₂ =
        ((-w i₃) / S_val) • p₀ i₃ + ((-w i₄) / S_val) • p₀ i₄
      have hbal : w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ =
          (-w i₃) • p₀ i₃ + (-w i₄) • p₀ i₄ := by
        simp only [neg_smul]
        exact eq_of_sub_eq_zero (by
          calc (w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂) - (-(w i₃ • p₀ i₃) + -(w i₄ • p₀ i₄))
              = w i₀ • p₀ i₀ + w i₁ • p₀ i₁ + w i₂ • p₀ i₂ + w i₃ • p₀ i₃ + w i₄ • p₀ i₄ := by abel
            _ = 0 := hvec_σ)
      simp_rw [div_eq_inv_mul, mul_smul, ← smul_add, hbal]

/-! ### Part 6: Shared 5-vertex dimension helpers and Case 1 (Quadrilateral Pyramid) -/

private lemma linIndep_three_of_span_fin5 (q : Fin 5 → E3) {u v w : E3}
    (hint : (interior (convexHull ℝ (Set.range q))).Nonempty)
    (hmem : ∀ i : Fin 5, q i - q 0 ∈ Submodule.span ℝ (Set.range ![u, v, w])) :
    LinearIndependent ℝ ![u, v, w] := by
  let W : Submodule ℝ E3 := Submodule.span ℝ (Set.range ![u, v, w])
  have hverts : Set.range q ⊆ {x : E3 | x - q 0 ∈ W} := by
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hconv : Convex ℝ {x : E3 | x - q 0 ∈ W} := by
    intro x hx y hy a d _ _ had
    change (a • x + d • y) - q 0 ∈ W
    have heq : (a • x + d • y) - q 0 = a • (x - q 0) + d • (y - q 0) := by
      calc (a • x + d • y) - q 0 = (a • x + d • y) - (a + d) • q 0 := by rw [had, one_smul]
        _ = a • (x - q 0) + d • (y - q 0) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [heq]
    exact W.add_mem (W.smul_mem a hx) (W.smul_mem d hy)
  have hhull : convexHull ℝ (Set.range q) ⊆ {x : E3 | x - q 0 ∈ W} :=
    convexHull_min hverts hconv
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  have hy₀W : y₀ - q 0 ∈ W := hhull (hball (Metric.mem_ball_self hr))
  have hW_top : W = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    let t : ℝ := r / (2 * (‖z‖ + 1))
    have hden : 0 < 2 * (‖z‖ + 1) := by positivity
    have ht_pos : 0 < t := div_pos hr hden
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hdist : dist (y₀ + t • z) y₀ < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      dsimp only [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    have hytW : (y₀ + t • z) - q 0 ∈ W := hhull (hball (Metric.mem_ball.mpr hdist))
    have htzW : t • z ∈ W := by
      have : t • z = ((y₀ + t • z) - q 0) - (y₀ - q 0) := by abel
      rw [this]; exact W.sub_mem hytW hy₀W
    rw [← inv_smul_smul₀ ht_ne z]
    exact W.smul_mem t⁻¹ htzW
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hW_top.symm) ?_
  simp [E3]

private lemma finrank_face5_le_card_sub_one (p : Fin 5 → E3) {I : Finset (Fin 5)}
    (hI : I.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p I)) ≤ I.card - 1 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  have hv : vectorSpan ℝ (face5 p I) =
      Submodule.span ℝ ((fun x => x -ᵥ p i₀) '' ((p '' (I : Set (Fin 5))) \ {p i₀})) := by
    dsimp only [face5]
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    have hp_mem : p i₀ ∈ p '' (I : Set (Fin 5)) := ⟨i₀, Finset.mem_coe.mpr hi₀, rfl⟩
    exact vectorSpan_eq_span_vsub_set_right_ne ℝ hp_mem
  rw [hv]
  let D : Finset E3 := (I.erase i₀).image (fun j => p j - p i₀)
  have hsub : ((fun x => x -ᵥ p i₀) '' ((p '' (I : Set (Fin 5))) \ {p i₀})) ⊆ (D : Set E3) := by
    rintro _ ⟨_, ⟨⟨j, hjI, rfl⟩, hj_ne⟩, rfl⟩
    have hj_ne_i0 : j ≠ i₀ := fun h => hj_ne (congrArg p h)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨j, Finset.mem_erase.mpr ⟨hj_ne_i0, Finset.mem_coe.mp hjI⟩, rfl⟩)
  calc Module.finrank ℝ (Submodule.span ℝ _)
      ≤ Module.finrank ℝ (Submodule.span ℝ (D : Set E3)) :=
          Submodule.finrank_mono (Submodule.span_mono hsub)
    _ ≤ D.card := finrank_span_finset_le_card D
    _ ≤ (I.erase i₀).card := Finset.card_image_le
    _ = I.card - 1 := Finset.card_erase_of_mem hi₀

private lemma finrank_face5_univ_eq_three (p : Fin 5 → E3) {a b c d : Fin 5}
    (hlin : LinearIndependent ℝ ![p b - p a, p c - p a, p d - p a]) :
    Module.finrank ℝ (vectorSpan ℝ (face5 p Finset.univ)) = 3 := by
  have hle3 : Module.finrank ℝ (vectorSpan ℝ (face5 p Finset.univ)) ≤ 3 := by
    have h := Submodule.finrank_le (vectorSpan ℝ (face5 p Finset.univ))
    have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
    omega
  have hspan_le : Submodule.span ℝ (Set.range ![p b - p a, p c - p a, p d - p a]) ≤
      vectorSpan ℝ (face5 p Finset.univ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : ∀ j : Fin 5, p j ∈ face5 p Finset.univ :=
      fun j => subset_convexHull ℝ _ ⟨j, by simp, rfl⟩
    fin_cases k
    · exact vsub_mem_vectorSpan ℝ (hmem b) (hmem a)
    · exact vsub_mem_vectorSpan ℝ (hmem c) (hmem a)
    · exact vsub_mem_vectorSpan ℝ (hmem d) (hmem a)
  have hge3 : 3 ≤ Module.finrank ℝ (vectorSpan ℝ (face5 p Finset.univ)) := by
    have hcard : Module.finrank ℝ
        (Submodule.span ℝ (Set.range ![p b - p a, p c - p a, p d - p a])) = 3 := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    have hmono := Submodule.finrank_mono hspan_le
    omega
  omega

private lemma face5_triple_eq_facet (p : Fin 5 → E3) {a b c : Fin 5} {tb : AffineBasis (Fin 4) ℝ E3}
    (h0 : tb 0 = p a) (h1 : tb 1 = p b) (h2 : tb 2 = p c) :
    face5 p {a, b, c} = facet tb 3 := by
  dsimp only [face5, facet, faceSet]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨j, rfl | rfl | rfl, rfl⟩
    · exact ⟨0, by decide, h0⟩
    · exact ⟨1, by decide, h1⟩
    · exact ⟨2, by decide, h2⟩
  · rintro ⟨k, hk3, rfl⟩
    fin_cases k
    · exact ⟨a, Or.inl rfl, h0.symm⟩
    · exact ⟨b, Or.inr (Or.inl rfl), h1.symm⟩
    · exact ⟨c, Or.inr (Or.inr rfl), h2.symm⟩
    · exact False.elim (hk3 rfl)

private lemma intrinsicInterior_face5_triple (p : Fin 5 → E3) {a b c d : Fin 5}
    (hlin : LinearIndependent ℝ ![p b - p a, p c - p a, p d - p a])
    {x : E3} (hx : x ∈ intrinsicInterior ℝ (face5 p {a, b, c})) :
    ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
      x = c₀ • p a + c₁ • p b + c₂ • p c := by
  obtain ⟨tb, h0, h1, h2, _⟩ := mk_tetraBasis hlin
  rw [face5_triple_eq_facet p h0 h1 h2] at hx
  have hint := intrinsicInterior_facet_subset tb 3 hx
  have hsum1 := tb.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_four, hint.1, add_zero] at hsum1
  have hcomb := tb.linear_combination_coord_eq_self x
  rw [Fin.sum_univ_four, hint.1, zero_smul, add_zero, h0, h1, h2] at hcomb
  exact ⟨tb.coord 0 x, tb.coord 1 x, tb.coord 2 x,
    hint.2 0 (by decide), hint.2 1 (by decide), hint.2 2 (by decide), hsum1, hcomb.symm⟩

private def cyc4 (k : Fin 4) : Fin 4 :=
  match k with
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0

private lemma cyc4_cyc4_ne_self (k : Fin 4) : cyc4 (cyc4 k) ≠ k := by
  fin_cases k <;> decide

private lemma cyc4_cyc4_ne_cyc4 (k : Fin 4) : cyc4 (cyc4 k) ≠ cyc4 k := by
  fin_cases k <;> decide

private lemma cyc4_castSucc_ne (k : Fin 4) : k.castSucc ≠ (cyc4 k).castSucc := by
  fin_cases k <;> decide

private def starGraph5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun a b : Fin 5 => a = 4 ∨ b = 4)

private lemma starGraph5_adj (a b : Fin 5) :
    starGraph5.Adj a b ↔ a ≠ b ∧ (a = 4 ∨ b = 4) := by
  rw [starGraph5, SimpleGraph.fromRel_adj]; tauto

private lemma starGraph5_isTree : starGraph5.IsTree := by
  classical
  refine isTree_of_connected_and_sum_deg starGraph5 ?_ ?_
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨4, fun w => ?_⟩
    by_cases hw : w = 4
    · subst hw; exact SimpleGraph.Reachable.refl 4
    · exact ((starGraph5_adj 4 w).mpr ⟨Ne.symm hw, Or.inl rfl⟩).reachable
  · have hdeg : ∀ v : Fin 5, starGraph5.degree v = if v = 4 then 4 else 1 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : starGraph5.neighborFinset v =
          Finset.univ.filter (fun w : Fin 5 => v ≠ w ∧ (v = 4 ∨ w = 4)) := by
        ext w; simp [SimpleGraph.mem_neighborFinset, starGraph5_adj]
      rw [this]
      fin_cases v <;> decide
    simp [Fin.sum_univ_five, hdeg]

private lemma quad_pyramid_index_classify :
    ∀ I : Finset (Fin 5),
      3 ≤ I.card → I.card ≤ 4 →
      (0 ∈ I ∧ 2 ∈ I → 1 ∈ I ∧ 3 ∈ I) →
      (1 ∈ I ∧ 3 ∈ I → 0 ∈ I ∧ 2 ∈ I) →
      I = {0, 1, 4} ∨ I = {1, 2, 4} ∨ I = {2, 3, 4} ∨ I = {3, 0, 4} ∨ I = {0, 1, 2, 3} := by
  decide

set_option maxHeartbeats 1600000 in
private lemma unfold_quad_pyramid (q : Fin 5 → E3)
    (hq_inj : Function.Injective q)
    (hq_irr : ∀ i : Fin 5, q i ∉ convexHull ℝ (q '' {j : Fin 5 | j ≠ i}))
    (hint : (interior (convexHull ℝ (Set.range q))).Nonempty)
    {α₀ α₂ β₁ β₃ : ℝ}
    (hα₀ : 0 < α₀) (hα₂ : 0 < α₂) (hα_sum : α₀ + α₂ = 1)
    (hβ₁ : 0 < β₁) (hβ₃ : 0 < β₃) (hβ_sum : β₁ + β₃ = 1)
    (hrad_q : α₀ • q 0 + α₂ • q 2 = β₁ • q 1 + β₃ • q 3) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (Set.range q)) := by
  classical
  -- Step 1: ![q 1 - q 0, q 2 - q 0, q 4 - q 0] is linearly independent
  have hq3_sub : q 3 - q 0 = (β₃⁻¹ * α₂) • (q 2 - q 0) - (β₃⁻¹ * β₁) • (q 1 - q 0) := by
    have h1 : β₃ • (q 3 - q 0) = α₂ • (q 2 - q 0) - β₁ • (q 1 - q 0) := by
      calc β₃ • (q 3 - q 0)
          = (β₁ • q 1 + β₃ • q 3) - β₁ • q 1 - β₃ • q 0 := by rw [smul_sub]; abel
        _ = (α₀ • q 0 + α₂ • q 2) - β₁ • q 1 - β₃ • q 0 := by rw [← hrad_q]
        _ = α₂ • (q 2 - q 0) - β₁ • (q 1 - q 0) + (α₀ + α₂ - (β₁ + β₃)) • q 0 := by
              simp only [smul_sub, sub_smul, add_smul]; abel
        _ = α₂ • (q 2 - q 0) - β₁ • (q 1 - q 0) := by rw [hα_sum, hβ_sum, sub_self, zero_smul, add_zero]
    rw [← inv_smul_smul₀ (ne_of_gt hβ₃) (q 3 - q 0), h1, smul_sub, smul_smul, smul_smul]
  have hlin_q : LinearIndependent ℝ ![q 1 - q 0, q 2 - q 0, q 4 - q 0] := by
    refine linIndep_three_of_span_fin5 q hint fun i => ?_
    let W := Submodule.span ℝ (Set.range ![q 1 - q 0, q 2 - q 0, q 4 - q 0])
    have hfin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
      fun k => by fin_cases k <;> decide
    rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
    · rw [sub_self]; exact W.zero_mem
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · rw [hq3_sub]
      exact W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
        (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
    · exact Submodule.subset_span ⟨2, rfl⟩
  -- Step 2: Orthonormal frame normalizing q 0, q 1, q 2 into {z = 0} and q 4 into {z > 0}
  obtain ⟨Fr, L, x₂, y₂, x₄, y₄, z₄, _, hL_pos, hy₂_pos, hz₄_pos, hf0, hf1, hf2, hf4⟩ :=
    gram_schmidt_three (q 0) hlin_q
  refine Fr.hasUnfolding_of_image (convexHull ℝ (Set.range q)) ?_
  rw [Fr.image_convexHull, ← Set.range_comp]
  let p : Fin 5 → E3 := Fr.fwd ∘ q
  have hp_inj : Function.Injective p := Fr.fwd_injective.comp hq_inj
  have hp_irr : ∀ i : Fin 5, p i ∉ convexHull ℝ (p '' {j : Fin 5 | j ≠ i}) := by
    intro i hmem
    have himg : p '' {j : Fin 5 | j ≠ i} = Fr.fwd '' (q '' {j : Fin 5 | j ≠ i}) :=
      Set.image_comp Fr.fwd q _
    rw [himg, ← Fr.image_convexHull] at hmem
    exact hq_irr i ((Fr.fwd_injective.mem_set_image).mp hmem)
  have hp0 : p 0 = !₂[0, 0, 0] := hf0
  have hp1 : p 1 = !₂[L, 0, 0] := by
    change Fr.fwd (q 1) = _; rw [show q 1 = q 0 + (q 1 - q 0) by abel]; exact hf1
  have hp2 : p 2 = !₂[x₂, y₂, 0] := by
    change Fr.fwd (q 2) = _; rw [show q 2 = q 0 + (q 2 - q 0) by abel]; exact hf2
  have hp4 : p 4 = !₂[x₄, y₄, z₄] := by
    change Fr.fwd (q 4) = _; rw [show q 4 = q 0 + (q 4 - q 0) by abel]; exact hf4
  have hrad_p : α₀ • p 0 + α₂ • p 2 = β₁ • p 1 + β₃ • p 3 := by
    have hcomb2 : ∀ (a b : ℝ), a + b = 1 → ∀ (x y z : E3),
        (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
      intro a b hab x y z
      calc (a • x + b • y) - z = (a • x + b • y) - (a + b) • z := by rw [hab, one_smul]
        _ = a • (x - z) + b • (y - z) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hp_sub : ∀ i : Fin 5, p i - p 0 = Fr.linFwd (q i - q 0) :=
      fun i => Fr.fwd_sub (q i) (q 0)
    have hsub : (α₀ • p 0 + α₂ • p 2) - p 0 = (β₁ • p 1 + β₃ • p 3) - p 0 := by
      rw [hcomb2 α₀ α₂ hα_sum, hcomb2 β₁ β₃ hβ_sum,
          hp_sub 0, hp_sub 2, hp_sub 1, hp_sub 3,
          ← map_smul, ← map_smul, ← map_add,
          ← map_smul, ← map_smul, ← map_add,
          ← hcomb2 α₀ α₂ hα_sum, ← hcomb2 β₁ β₃ hβ_sum, hrad_q]
    exact sub_left_inj.mp hsub
  have hp3 : p 3 = !₂[β₃⁻¹ * (α₂ * x₂ - β₁ * L), β₃⁻¹ * (α₂ * y₂), 0] := by
    have h1 : β₃ • p 3 = α₀ • p 0 + α₂ • p 2 - β₁ • p 1 := by
      rw [hrad_p]; abel
    have h2 : p 3 = β₃⁻¹ • (α₀ • p 0 + α₂ • p 2 - β₁ • p 1) := by
      rw [← h1, inv_smul_smul₀ (ne_of_gt hβ₃)]
    rw [h2, hp0, hp1, hp2]
    ext i; fin_cases i <;> simp <;> ring
  have hp_z0 : ∀ k : Fin 4, (p k.castSucc) 2 = 0 := by
    intro k; fin_cases k <;> simp [hp0, hp1, hp2, hp3]
  -- Step 3: 2D base vertices A 0, A 1, A 2, A 3 in CCW convex position
  let A : Fin 4 → E2 := fun k => !₂[(p k.castSucc) 0, (p k.castSucc) 1]
  have hA0 : A 0 = !₂[0, 0] := by ext i; fin_cases i <;> simp [A, hp0]
  have hA1 : A 1 = !₂[L, 0] := by ext i; fin_cases i <;> simp [A, hp1]
  have hA2 : A 2 = !₂[x₂, y₂] := by ext i; fin_cases i <;> simp [A, hp2]
  have hA3 : A 3 = !₂[β₃⁻¹ * (α₂ * x₂ - β₁ * L), β₃⁻¹ * (α₂ * y₂)] := by
    ext i; fin_cases i <;> simp [A, hp3]
  have hrad_A : α₀ • A 0 + α₂ • A 2 = β₁ • A 1 + β₃ • A 3 := by
    ext i
    fin_cases i
    · have := congrArg (fun v : E3 => v 0) hrad_p
      simpa [A] using this
    · have := congrArg (fun v : E3 => v 1) hrad_p
      simpa [A] using this
  have hdet_A_pos : ∀ k m : Fin 4, m ≠ k → m ≠ cyc4 k →
      0 < det2 (A (cyc4 k) - A k) (A m - A k) := by
    have hLy : 0 < L * y₂ := mul_pos hL_pos hy₂_pos
    have hβ₃_inv : 0 < β₃⁻¹ := inv_pos.mpr hβ₃
    have hd02 : det2 (A 1 - A 0) (A 2 - A 0) = L * y₂ := by
      simp [hA0, hA1, hA2, det2]
    have hd03 : det2 (A 1 - A 0) (A 3 - A 0) = L * (β₃⁻¹ * (α₂ * y₂)) := by
      simp [hA0, hA1, hA3, det2]
    have hd10 : det2 (A 2 - A 1) (A 0 - A 1) = L * y₂ := by
      rw [det2_cyclic_one, hd02]
    have hA3_sub_A1 : β₃ • (A 3 - A 1) = α₀ • (A 0 - A 1) + α₂ • (A 2 - A 1) := by
      calc β₃ • (A 3 - A 1) = (β₁ • A 1 + β₃ • A 3) - (β₁ + β₃) • A 1 := by
            simp only [smul_sub, add_smul]; abel
        _ = (α₀ • A 0 + α₂ • A 2) - (α₀ + α₂) • A 1 := by rw [hrad_A, hβ_sum, hα_sum]
        _ = α₀ • (A 0 - A 1) + α₂ • (A 2 - A 1) := by simp only [smul_sub, add_smul]; abel
    have hd13 : 0 < det2 (A 2 - A 1) (A 3 - A 1) := by
      have hmul : β₃ * det2 (A 2 - A 1) (A 3 - A 1) = α₀ * (L * y₂) := by
        calc β₃ * det2 (A 2 - A 1) (A 3 - A 1)
            = det2 (A 2 - A 1) (β₃ • (A 3 - A 1)) := by
                simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
          _ = det2 (A 2 - A 1) (α₀ • (A 0 - A 1) + α₂ • (A 2 - A 1)) := by rw [hA3_sub_A1]
          _ = α₀ * det2 (A 2 - A 1) (A 0 - A 1) + α₂ * det2 (A 2 - A 1) (A 2 - A 1) :=
                det2_lin_right _ _ _ _ _
          _ = α₀ * (L * y₂) := by
                have : det2 (A 2 - A 1) (A 2 - A 1) = 0 := by simp [det2]; ring
                rw [hd10, this, mul_zero, add_zero]
      nlinarith
    have hd21 : 0 < det2 (A 3 - A 2) (A 1 - A 2) := by
      have : det2 (A 3 - A 2) (A 1 - A 2) = det2 (A 2 - A 1) (A 3 - A 1) := by
        simp only [det2, PiLp.sub_apply]; ring
      rwa [this]
    have hA0_sub_A2 : α₀ • (A 0 - A 2) = β₁ • (A 1 - A 2) + β₃ • (A 3 - A 2) := by
      calc α₀ • (A 0 - A 2) = (α₀ • A 0 + α₂ • A 2) - (α₀ + α₂) • A 2 := by
            simp only [smul_sub, add_smul]; abel
        _ = (β₁ • A 1 + β₃ • A 3) - (β₁ + β₃) • A 2 := by rw [hrad_A, hα_sum, hβ_sum]
        _ = β₁ • (A 1 - A 2) + β₃ • (A 3 - A 2) := by simp only [smul_sub, add_smul]; abel
    have hd20 : 0 < det2 (A 3 - A 2) (A 0 - A 2) := by
      have hmul : α₀ * det2 (A 3 - A 2) (A 0 - A 2) = β₁ * det2 (A 3 - A 2) (A 1 - A 2) := by
        calc α₀ * det2 (A 3 - A 2) (A 0 - A 2)
            = det2 (A 3 - A 2) (α₀ • (A 0 - A 2)) := by
                simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
          _ = det2 (A 3 - A 2) (β₁ • (A 1 - A 2) + β₃ • (A 3 - A 2)) := by rw [hA0_sub_A2]
          _ = β₁ * det2 (A 3 - A 2) (A 1 - A 2) + β₃ * det2 (A 3 - A 2) (A 3 - A 2) :=
                det2_lin_right _ _ _ _ _
          _ = β₁ * det2 (A 3 - A 2) (A 1 - A 2) := by
                have : det2 (A 3 - A 2) (A 3 - A 2) = 0 := by simp [det2]; ring
                rw [this, mul_zero, add_zero]
      nlinarith
    have hd32 : 0 < det2 (A 0 - A 3) (A 2 - A 3) := by
      have : det2 (A 0 - A 3) (A 2 - A 3) = det2 (A 3 - A 2) (A 0 - A 2) := by
        simp only [det2, PiLp.sub_apply]; ring
      rwa [this]
    have hA1_sub_A3 : β₁ • (A 1 - A 3) = α₀ • (A 0 - A 3) + α₂ • (A 2 - A 3) := by
      calc β₁ • (A 1 - A 3) = (β₁ • A 1 + β₃ • A 3) - (β₁ + β₃) • A 3 := by
            simp only [smul_sub, add_smul]; abel
        _ = (α₀ • A 0 + α₂ • A 2) - (α₀ + α₂) • A 3 := by rw [hrad_A, hβ_sum, hα_sum]
        _ = α₀ • (A 0 - A 3) + α₂ • (A 2 - A 3) := by simp only [smul_sub, add_smul]; abel
    have hd31 : 0 < det2 (A 0 - A 3) (A 1 - A 3) := by
      have hmul : β₁ * det2 (A 0 - A 3) (A 1 - A 3) = α₂ * det2 (A 0 - A 3) (A 2 - A 3) := by
        calc β₁ * det2 (A 0 - A 3) (A 1 - A 3)
            = det2 (A 0 - A 3) (β₁ • (A 1 - A 3)) := by
                simp only [det2, PiLp.smul_apply, smul_eq_mul]; ring
          _ = det2 (A 0 - A 3) (α₀ • (A 0 - A 3) + α₂ • (A 2 - A 3)) := by rw [hA1_sub_A3]
          _ = α₀ * det2 (A 0 - A 3) (A 0 - A 3) + α₂ * det2 (A 0 - A 3) (A 2 - A 3) :=
                det2_lin_right _ _ _ _ _
          _ = α₂ * det2 (A 0 - A 3) (A 2 - A 3) := by
                have : det2 (A 0 - A 3) (A 0 - A 3) = 0 := by simp [det2]; ring
                rw [this, mul_zero, zero_add]
      nlinarith
    intro k m hmk hmc
    have hfin4 : ∀ z : Fin 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := fun z => by fin_cases z <;> decide
    rcases hfin4 k with rfl | rfl | rfl | rfl <;> rcases hfin4 m with rfl | rfl | rfl | rfl
    all_goals dsimp only [cyc4] at hmc ⊢
    all_goals first
      | exact False.elim (hmk rfl)
      | exact False.elim (hmc rfl)
      | (rw [hd02]; exact hLy)
      | (rw [hd03]; positivity)
      | (rw [hd10]; exact hLy)
      | exact hd13
      | exact hd20
      | exact hd21
      | exact hd31
      | exact hd32
  have hL_edge_pos : ∀ k : Fin 4, 0 < ‖A (cyc4 k) - A k‖ := by
    intro k
    refine norm_pos_iff.mpr fun h0 => ?_
    have hpos := hdet_A_pos k (cyc4 (cyc4 k)) (cyc4_cyc4_ne_self k) (cyc4_cyc4_ne_cyc4 k)
    rw [h0] at hpos
    simp [det2] at hpos
  let L_edge : Fin 4 → ℝ := fun k => ‖A (cyc4 k) - A k‖
  let e_edge : Fin 4 → E2 := fun k => (L_edge k)⁻¹ • (A (cyc4 k) - A k)
  let n_edge : Fin 4 → E2 := fun k => !₂[-(e_edge k 1), e_edge k 0]
  have hn_norm : ∀ k : Fin 4, ‖n_edge k‖ = 1 := by
    intro k
    have he_sq : (e_edge k 0) ^ 2 + (e_edge k 1) ^ 2 = 1 := by
      rw [← e2_norm_sq]
      dsimp only [e_edge]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (hL_edge_pos k))),
          inv_mul_cancel₀ (ne_of_gt (hL_edge_pos k)), one_pow]
    have hn_sq : ‖n_edge k‖ ^ 2 = 1 ^ 2 := by
      rw [e2_norm_sq]; dsimp only [n_edge]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (-e_edge k 1) ^ 2 + (e_edge k 0) ^ 2
          = (e_edge k 0) ^ 2 + (e_edge k 1) ^ 2 := by ring
        _ = 1 ^ 2 := by rw [he_sq, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hn_sq
  have hinner_n : ∀ (k : Fin 4) (X : E2),
      ⟪X - A k, n_edge k⟫ = (L_edge k)⁻¹ * det2 (A (cyc4 k) - A k) (X - A k) := by
    intro k X
    rw [e2_inner]
    dsimp only [n_edge, e_edge, det2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hn_on_A_zero : ∀ k : Fin 4,
      ⟪A k - A k, n_edge k⟫ = 0 ∧ ⟪A (cyc4 k) - A k, n_edge k⟫ = 0 := by
    intro k
    refine ⟨by rw [sub_self, inner_zero_left], ?_⟩
    rw [hinner_n]
    have : det2 (A (cyc4 k) - A k) (A (cyc4 k) - A k) = 0 := by simp [det2]; ring
    rw [this, mul_zero]
  have hn_on_A_pos : ∀ k m : Fin 4, m ≠ k → m ≠ cyc4 k →
      0 < ⟪A m - A k, n_edge k⟫ := by
    intro k m hmk hmc
    rw [hinner_n]
    exact mul_pos (inv_pos.mpr (hL_edge_pos k)) (hdet_A_pos k m hmk hmc)
  have hn_on_A_nonneg : ∀ k m : Fin 4, 0 ≤ ⟪A m - A k, n_edge k⟫ := by
    intro k m
    by_cases hmk : m = k
    · subst hmk; exact le_of_eq (hn_on_A_zero m).1.symm
    · by_cases hmc : m = cyc4 k
      · subst hmc; exact le_of_eq (hn_on_A_zero k).2.symm
      · exact le_of_lt (hn_on_A_pos k m hmk hmc)
  have hn_edge_inj : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → n_edge k₁ ≠ n_edge k₂ := by
    intro k₁ k₂ hne heq
    have hsum0 : ⟪A k₂ - A k₁, n_edge k₁⟫ + ⟪A k₁ - A k₂, n_edge k₂⟫ = 0 := by
      rw [heq, ← inner_add_left]
      have : (A k₂ - A k₁) + (A k₁ - A k₂) = 0 := by abel
      rw [this, inner_zero_left]
    have h1_0 : ⟪A k₂ - A k₁, n_edge k₁⟫ = 0 :=
      le_antisymm (by linarith [hn_on_A_nonneg k₂ k₁]) (hn_on_A_nonneg k₁ k₂)
    have h2_0 : ⟪A (cyc4 k₂) - A k₁, n_edge k₁⟫ = 0 := by
      have : A (cyc4 k₂) - A k₁ = (A k₂ - A k₁) + (A (cyc4 k₂) - A k₂) := by abel
      rw [this, inner_add_left, h1_0, zero_add, heq, (hn_on_A_zero k₂).2]
    have hk₂_mem : k₂ = k₁ ∨ k₂ = cyc4 k₁ := by
      by_contra hnot; push Not at hnot
      linarith [hn_on_A_pos k₁ k₂ hnot.1 hnot.2]
    have hck₂_mem : cyc4 k₂ = k₁ ∨ cyc4 k₂ = cyc4 k₁ := by
      by_contra hnot; push Not at hnot
      linarith [hn_on_A_pos k₁ (cyc4 k₂) hnot.1 hnot.2]
    fin_cases k₁ <;> fin_cases k₂
    all_goals dsimp only [cyc4] at hk₂_mem hck₂_mem
    all_goals revert hne hk₂_mem hck₂_mem; decide
  -- Step 4: Unfolded lateral apexes B_lat k and Voronoi bisector identity
  let P₄ : E2 := !₂[x₄, y₄]
  let d_apex : Fin 4 → ℝ := fun k => ⟪P₄ - A k, n_edge k⟫
  let h_lat : Fin 4 → ℝ := fun k => √((d_apex k) ^ 2 + z₄ ^ 2)
  have hh_lat_pos : ∀ k : Fin 4, 0 < h_lat k :=
    fun k => Real.sqrt_pos.mpr (by positivity)
  have hh_lat_sq : ∀ k : Fin 4, (h_lat k) ^ 2 = (d_apex k) ^ 2 + z₄ ^ 2 :=
    fun k => Real.sq_sqrt (by positivity)
  let lam_lat : Fin 4 → ℝ := fun k => d_apex k + h_lat k
  have hlam_pos : ∀ k : Fin 4, 0 < lam_lat k := by
    intro k
    have hlt : (-d_apex k) ^ 2 < (h_lat k) ^ 2 := by
      rw [hh_lat_sq]; nlinarith [sq_pos_of_pos hz₄_pos]
    have habs := abs_lt_of_sq_lt_sq' hlt (le_of_lt (hh_lat_pos k))
    dsimp only [lam_lat]; linarith [habs.2]
  let B_lat : Fin 4 → E2 := fun k => P₄ - lam_lat k • n_edge k
  have hvor_id : ∀ (k : Fin 4) (X : E2),
      ‖X - B_lat k‖ ^ 2 = ‖X - P₄‖ ^ 2 + z₄ ^ 2 + 2 * lam_lat k * ⟪X - A k, n_edge k⟫ := by
    intro k X
    have hsub : X - B_lat k = (X - P₄) + lam_lat k • n_edge k := by dsimp only [B_lat]; abel
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (le_of_lt (hlam_pos k)),
        hn_norm k, mul_one, inner_smul_right]
    have hsplit : ⟪X - P₄, n_edge k⟫ = ⟪X - A k, n_edge k⟫ - d_apex k := by
      dsimp only [d_apex]
      rw [← inner_sub_left]
      congr 1; abel
    have hlam_z : (lam_lat k) ^ 2 - 2 * lam_lat k * d_apex k = z₄ ^ 2 := by
      have : (lam_lat k) ^ 2 - 2 * lam_lat k * d_apex k = (h_lat k) ^ 2 - (d_apex k) ^ 2 := by
        dsimp only [lam_lat]; ring
      rw [this, hh_lat_sq]; ring
    rw [hsplit]
    linarith [hlam_z]
  have hB_lat_inj : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → B_lat k₁ ≠ B_lat k₂ := by
    intro k₁ k₂ hne heq
    have hvec : lam_lat k₁ • n_edge k₁ = lam_lat k₂ • n_edge k₂ := by
      have : (P₄ - B_lat k₁) = (P₄ - B_lat k₂) := by rw [heq]
      dsimp only [B_lat] at this
      have h1 : P₄ - (P₄ - lam_lat k₁ • n_edge k₁) = lam_lat k₁ • n_edge k₁ := by abel
      have h2 : P₄ - (P₄ - lam_lat k₂ • n_edge k₂) = lam_lat k₂ • n_edge k₂ := by abel
      rwa [h1, h2] at this
    have hlam_eq : lam_lat k₁ = lam_lat k₂ := by
      have hnorm := congrArg norm hvec
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt (hlam_pos k₁)),
          Real.norm_of_nonneg (le_of_lt (hlam_pos k₂)), hn_norm k₁, hn_norm k₂,
          mul_one, mul_one] at hnorm
      exact hnorm
    rw [hlam_eq] at hvec
    have hn_eq : n_edge k₁ = n_edge k₂ := by
      rw [← inv_smul_smul₀ (ne_of_gt (hlam_pos k₂)) (n_edge k₁), hvec,
          inv_smul_smul₀ (ne_of_gt (hlam_pos k₂))]
    exact hn_edge_inj k₁ k₂ hne hn_eq
  have h3d_apex_dist : ∀ m : Fin 4, ‖p m.castSucc - p 4‖ ^ 2 = ‖A m - P₄‖ ^ 2 + z₄ ^ 2 := by
    intro m
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, e2_norm_sq]
    simp [A, P₄, hp4, hp_z0 m]
  have hB_dist_eq : ∀ k : Fin 4,
      dist (B_lat k) (A k) = dist (p 4) (p k.castSucc) ∧
      dist (B_lat k) (A (cyc4 k)) = dist (p 4) (p (cyc4 k).castSucc) := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [dist_comm (B_lat k), dist_comm (p 4), dist_eq_norm, dist_eq_norm]
      have hsq : ‖A k - B_lat k‖ ^ 2 = ‖p k.castSucc - p 4‖ ^ 2 := by
        rw [hvor_id k (A k), (hn_on_A_zero k).1, mul_zero, add_zero, h3d_apex_dist]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    · rw [dist_comm (B_lat k), dist_comm (p 4), dist_eq_norm, dist_eq_norm]
      have hsq : ‖A (cyc4 k) - B_lat k‖ ^ 2 = ‖p (cyc4 k).castSucc - p 4‖ ^ 2 := by
        rw [hvor_id k (A (cyc4 k)), (hn_on_A_zero k).2, mul_zero, add_zero, h3d_apex_dist]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hB_vor_le : ∀ k₁ k₂ : Fin 4,
      ‖A k₁ - B_lat k₁‖ ≤ ‖A k₁ - B_lat k₂‖ ∧
      ‖A (cyc4 k₁) - B_lat k₁‖ ≤ ‖A (cyc4 k₁) - B_lat k₂‖ := by
    intro k₁ k₂
    refine ⟨?_, ?_⟩
    · have hsq : ‖A k₁ - B_lat k₁‖ ^ 2 ≤ ‖A k₁ - B_lat k₂‖ ^ 2 := by
        rw [hvor_id k₁ (A k₁), hvor_id k₂ (A k₁), (hn_on_A_zero k₁).1, mul_zero, add_zero]
        have hnn : 0 ≤ 2 * lam_lat k₂ * ⟪A k₁ - A k₂, n_edge k₂⟫ :=
          mul_nonneg (by linarith only [hlam_pos k₂]) (hn_on_A_nonneg k₂ k₁)
        linarith only [hnn]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) hsq
    · have hsq : ‖A (cyc4 k₁) - B_lat k₁‖ ^ 2 ≤ ‖A (cyc4 k₁) - B_lat k₂‖ ^ 2 := by
        rw [hvor_id k₁ (A (cyc4 k₁)), hvor_id k₂ (A (cyc4 k₁)),
            (hn_on_A_zero k₁).2, mul_zero, add_zero]
        have hnn : 0 ≤ 2 * lam_lat k₂ * ⟪A (cyc4 k₁) - A k₂, n_edge k₂⟫ :=
          mul_nonneg (by linarith only [hlam_pos k₂]) (hn_on_A_nonneg k₂ (cyc4 k₁))
        linarith only [hnn]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) hsq
  have hA_dist_3d : ∀ m₁ m₂ : Fin 4, dist (A m₁) (A m₂) = dist (p m₁.castSucc) (p m₂.castSucc) := by
    intro m₁ m₂
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖A m₁ - A m₂‖ ^ 2 = ‖p m₁.castSucc - p m₂.castSucc‖ ^ 2 := by
      rw [e2_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [A, hp_z0 m₁, hp_z0 m₂]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  -- Step 5: Exact facet and uncut-edge classification of P = convexHull ℝ (Set.range p)
  let P : Set E3 := convexHull ℝ (Set.range p)
  let I_f : Fin 5 → Finset (Fin 5)
    | 0 => {0, 1, 4}
    | 1 => {1, 2, 4}
    | 2 => {2, 3, 4}
    | 3 => {3, 0, 4}
    | 4 => {0, 1, 2, 3}
  let F_f : Fin 5 → Set E3 := fun r => face5 p (I_f r)
  let I_e : Fin 4 → Finset (Fin 5) := fun k => {k.castSucc, (cyc4 k).castSucc}
  let E_e : Fin 4 → Set E3 := fun k => face5 p (I_e k)
  let l_f : Fin 5 → StrongDual ℝ E3
    | 0 => mkDual3 (-(n_edge 0 0)) (-(n_edge 0 1)) (d_apex 0 * z₄⁻¹)
    | 1 => mkDual3 (-(n_edge 1 0)) (-(n_edge 1 1)) (d_apex 1 * z₄⁻¹)
    | 2 => mkDual3 (-(n_edge 2 0)) (-(n_edge 2 1)) (d_apex 2 * z₄⁻¹)
    | 3 => mkDual3 (-(n_edge 3 0)) (-(n_edge 3 1)) (d_apex 3 * z₄⁻¹)
    | 4 => mkDual3 0 0 (-1)
  let M_f : Fin 5 → ℝ
    | 0 => -⟪A 0, n_edge 0⟫
    | 1 => -⟪A 1, n_edge 1⟫
    | 2 => -⟪A 2, n_edge 2⟫
    | 3 => -⟪A 3, n_edge 3⟫
    | 4 => 0
  have hl_f_spec : ∀ r : Fin 5,
      (∀ i ∈ I_f r, l_f r (p i) = M_f r) ∧ (∀ i, i ∉ I_f r → l_f r (p i) < M_f r) := by
    have hlat_val : ∀ (k : Fin 4) (m : Fin 4),
        mkDual3 (-(n_edge k 0)) (-(n_edge k 1)) (d_apex k * z₄⁻¹) (p m.castSucc) -
          (-⟪A k, n_edge k⟫) = -⟪A m - A k, n_edge k⟫ := by
      intro k m
      rw [mkDual3_apply, hp_z0 m, mul_zero, add_zero, e2_inner, e2_inner]
      simp only [A, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hlat_eq : ∀ (k m : Fin 4), ⟪A m - A k, n_edge k⟫ = 0 →
        mkDual3 (-(n_edge k 0)) (-(n_edge k 1)) (d_apex k * z₄⁻¹) (p m.castSucc) =
          -⟪A k, n_edge k⟫ := by
      intro k m hz
      exact sub_eq_zero.mp (by rw [hlat_val k m, hz, neg_zero])
    have hlat_lt : ∀ (k m : Fin 4), m ≠ k → m ≠ cyc4 k →
        mkDual3 (-(n_edge k 0)) (-(n_edge k 1)) (d_apex k * z₄⁻¹) (p m.castSucc) <
          -⟪A k, n_edge k⟫ := by
      intro k m h1 h2
      exact sub_neg.mp (by rw [hlat_val k m]; exact neg_lt_zero.mpr (hn_on_A_pos k m h1 h2))
    have hlat_4 : ∀ k : Fin 4,
        mkDual3 (-(n_edge k 0)) (-(n_edge k 1)) (d_apex k * z₄⁻¹) (p 4) = -⟪A k, n_edge k⟫ := by
      intro k
      have hd : d_apex k = ⟪P₄, n_edge k⟫ - ⟪A k, n_edge k⟫ := by
        dsimp only [d_apex]; rw [inner_sub_left]
      have hp4_0 : (p 4) 0 = x₄ := by simp [hp4]
      have hp4_1 : (p 4) 1 = y₄ := by simp [hp4]
      have hp4_2 : (p 4) 2 = z₄ := by simp [hp4]
      rw [mkDual3_apply, hp4_0, hp4_1, hp4_2,
          mul_assoc, inv_mul_cancel₀ (ne_of_gt hz₄_pos), mul_one, hd, e2_inner P₄]
      dsimp only [P₄]; simp; ring
    have hfin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
      fun k => by fin_cases k <;> decide
    intro r
    rcases hfin5 r with rfl | rfl | rfl | rfl | rfl
    · -- r = 0: I_f 0 = {0, 1, 4}, k = 0
      dsimp only [l_f, M_f, I_f]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exact hlat_eq 0 0 (hn_on_A_zero 0).1
        · exact hlat_eq 0 1 (hn_on_A_zero 0).2
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact hlat_4 0
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact hlat_lt 0 2 (by decide) (by decide)
        · exact hlat_lt 0 3 (by decide) (by decide)
        · exfalso; revert hi; decide
    · -- r = 1: I_f 1 = {1, 2, 4}, k = 1
      dsimp only [l_f, M_f, I_f]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hi; decide
        · exact hlat_eq 1 1 (hn_on_A_zero 1).1
        · exact hlat_eq 1 2 (hn_on_A_zero 1).2
        · exfalso; revert hi; decide
        · exact hlat_4 1
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exact hlat_lt 1 0 (by decide) (by decide)
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact hlat_lt 1 3 (by decide) (by decide)
        · exfalso; revert hi; decide
    · -- r = 2: I_f 2 = {2, 3, 4}, k = 2
      dsimp only [l_f, M_f, I_f]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact hlat_eq 2 2 (hn_on_A_zero 2).1
        · exact hlat_eq 2 3 (hn_on_A_zero 2).2
        · exact hlat_4 2
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exact hlat_lt 2 0 (by decide) (by decide)
        · exact hlat_lt 2 1 (by decide) (by decide)
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
    · -- r = 3: I_f 3 = {3, 0, 4}, k = 3
      dsimp only [l_f, M_f, I_f]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exact hlat_eq 3 0 (hn_on_A_zero 3).2
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact hlat_eq 3 3 (hn_on_A_zero 3).1
        · exact hlat_4 3
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hi; decide
        · exact hlat_lt 3 1 (by decide) (by decide)
        · exact hlat_lt 3 2 (by decide) (by decide)
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
    · -- r = 4: I_f 4 = {0, 1, 2, 3}
      dsimp only [l_f, M_f, I_f]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · simp [mkDual3_apply, hp0]
        · simp [mkDual3_apply, hp1]
        · simp [mkDual3_apply, hp2]
        · simp [mkDual3_apply, hp3]
        · exfalso; revert hi; decide
      · rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · simp [mkDual3_apply, hp4]; linarith only [hz₄_pos]
  -- Linear independence of 3D triples for all 4 lateral triangles and base
  have hlin_base_3 : ∀ k : Fin 4,
      LinearIndependent ℝ ![p (cyc4 k).castSucc - p k.castSucc,
        p (cyc4 (cyc4 k)).castSucc - p k.castSucc, p 4 - p k.castSucc] := by
    intro k
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    change g 0 • (p (cyc4 k).castSucc - p k.castSucc) +
      g 1 • (p (cyc4 (cyc4 k)).castSucc - p k.castSucc) +
      g 2 • (p 4 - p k.castSucc) = 0 at hg
    have hz_eq := congrArg (fun v : E3 => v 2) hg
    have hp4_2 : (p 4) 2 = z₄ := by simp [hp4]
    simp only [PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, hp_z0, hp4_2, sub_zero, mul_zero, zero_add] at hz_eq
    have hg2 : g 2 = 0 := (mul_eq_zero.mp hz_eq).resolve_right (ne_of_gt hz₄_pos)
    rw [hg2, zero_smul, add_zero] at hg
    have h2d : g 0 • (A (cyc4 k) - A k) + g 1 • (A (cyc4 (cyc4 k)) - A k) = 0 := by
      ext j; fin_cases j
      · simpa [A] using congrArg (fun v : E3 => v 0) hg
      · simpa [A] using congrArg (fun v : E3 => v 1) hg
    have hdet_pos := hdet_A_pos k (cyc4 (cyc4 k)) (cyc4_cyc4_ne_self k) (cyc4_cyc4_ne_cyc4 k)
    have hd1 := congrArg (det2 (A (cyc4 k) - A k)) h2d
    have hself1 : det2 (A (cyc4 k) - A k) (A (cyc4 k) - A k) = 0 := by simp [det2]; ring
    have hzero1 : det2 (A (cyc4 k) - A k) 0 = 0 := by simp [det2]
    rw [det2_lin_right, hself1, mul_zero, zero_add, hzero1] at hd1
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hd1).resolve_right (ne_of_gt hdet_pos)
    rw [hg1, zero_smul, add_zero] at h2d
    have hg0 : g 0 = 0 := (smul_eq_zero.mp h2d).resolve_right
      (norm_pos_iff.mp (hL_edge_pos k))
    fin_cases i <;> assumption
  have hlin_lat_2 : ∀ k : Fin 4,
      LinearIndependent ℝ ![p (cyc4 k).castSucc - p k.castSucc, p 4 - p k.castSucc] := by
    intro k
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 2], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![p (cyc4 k).castSucc - p k.castSucc, p 4 - p k.castSucc] =
        ![p (cyc4 k).castSucc - p k.castSucc,
          p (cyc4 (cyc4 k)).castSucc - p k.castSucc, p 4 - p k.castSucc] ∘ emb := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact (hlin_base_3 k).comp emb emb.injective
  have hlin_p012 : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0] := by
    let emb : Fin 2 ↪ Fin 3 := ⟨![0, 1], by
      intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | (simp at h)⟩
    have heq : ![p 1 - p 0, p 2 - p 0] =
        ![p (cyc4 0).castSucc - p (0 : Fin 4).castSucc,
          p (cyc4 (cyc4 0)).castSucc - p (0 : Fin 4).castSucc,
          p 4 - p (0 : Fin 4).castSucc] ∘ emb := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact (hlin_base_3 0).comp emb emb.injective
  have hF_mem_faces2 : ∀ G : Set E3, G ∈ faces P 2 ↔ ∃ r : Fin 5, G = F_f r := by
    intro G
    constructor
    · rintro ⟨hexp, hne, hdim⟩
      obtain ⟨l, M, hM_ge, hI_ne, rfl⟩ := exposed_fin5_characterize p hexp hne
      set I := Finset.univ.filter (fun i : Fin 5 => l (p i) = M)
      have hcard_ge3 : 3 ≤ I.card := by
        have := finrank_face5_le_card_sub_one p hI_ne
        omega
      have hcard_le4 : I.card ≤ 4 := by
        by_contra hgt
        have heq5 : I.card = 5 := by
          have := (Finset.card_le_univ I).trans (by simp : (Finset.univ : Finset (Fin 5)).card ≤ 5)
          omega
        have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I heq5
        rw [hI_univ, finrank_face5_univ_eq_three p (hlin_base_3 0)] at hdim
        omega
      have hl_rad : α₀ * l (p 0) + α₂ * l (p 2) = β₁ * l (p 1) + β₃ * l (p 3) := by
        have := congrArg l hrad_p
        simpa [map_add, l.map_smul, smul_eq_mul] using this
      have hexcl02 : 0 ∈ I ∧ 2 ∈ I → 1 ∈ I ∧ 3 ∈ I := by
        rintro ⟨h0, h2⟩
        have hl0 : l (p 0) = M := (Finset.mem_filter.mp h0).2
        have hl2 : l (p 2) = M := (Finset.mem_filter.mp h2).2
        have hl1_le := hM_ge 1
        have hl3_le := hM_ge 3
        have hsumM : β₁ * l (p 1) + β₃ * l (p 3) = M := by
          rw [← hl_rad, hl0, hl2]; calc α₀ * M + α₂ * M = (α₀ + α₂) * M := by ring
            _ = M := by rw [hα_sum, one_mul]
        have hdiff : β₁ * (M - l (p 1)) + β₃ * (M - l (p 3)) = 0 := by
          calc β₁ * (M - l (p 1)) + β₃ * (M - l (p 3))
              = (β₁ + β₃) * M - (β₁ * l (p 1) + β₃ * l (p 3)) := by ring
            _ = 0 := by rw [hβ_sum, one_mul, hsumM, sub_self]
        have hl1 : l (p 1) = M := by nlinarith only [hdiff, hβ₁, hβ₃, hl1_le, hl3_le]
        have hl3 : l (p 3) = M := by nlinarith only [hdiff, hβ₁, hβ₃, hl1_le, hl3_le]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl3⟩⟩
      have hexcl13 : 1 ∈ I ∧ 3 ∈ I → 0 ∈ I ∧ 2 ∈ I := by
        rintro ⟨h1, h3⟩
        have hl1 : l (p 1) = M := (Finset.mem_filter.mp h1).2
        have hl3 : l (p 3) = M := (Finset.mem_filter.mp h3).2
        have hl0_le := hM_ge 0
        have hl2_le := hM_ge 2
        have hsumM : α₀ * l (p 0) + α₂ * l (p 2) = M := by
          rw [hl_rad, hl1, hl3]; calc β₁ * M + β₃ * M = (β₁ + β₃) * M := by ring
            _ = M := by rw [hβ_sum, one_mul]
        have hdiff : α₀ * (M - l (p 0)) + α₂ * (M - l (p 2)) = 0 := by
          calc α₀ * (M - l (p 0)) + α₂ * (M - l (p 2))
              = (α₀ + α₂) * M - (α₀ * l (p 0) + α₂ * l (p 2)) := by ring
            _ = 0 := by rw [hα_sum, one_mul, hsumM, sub_self]
        have hl0 : l (p 0) = M := by nlinarith only [hdiff, hα₀, hα₂, hl0_le, hl2_le]
        have hl2 : l (p 2) = M := by nlinarith only [hdiff, hα₀, hα₂, hl0_le, hl2_le]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl0⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl2⟩⟩
      rcases quad_pyramid_index_classify I hcard_ge3 hcard_le4 hexcl02 hexcl13 with
        hI | hI | hI | hI | hI
      · exact ⟨0, congrArg (face5 p) hI⟩
      · exact ⟨1, congrArg (face5 p) hI⟩
      · exact ⟨2, congrArg (face5 p) hI⟩
      · exact ⟨3, congrArg (face5 p) hI⟩
      · exact ⟨4, congrArg (face5 p) hI⟩
    · rintro ⟨r, rfl⟩
      have hI_ne : (I_f r).Nonempty := by fin_cases r <;> decide
      have hF_ne : (F_f r).Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hI_ne
        exact ⟨p i₀, subset_convexHull ℝ _ ⟨i₀, Finset.mem_coe.mpr hi₀, rfl⟩⟩
      refine ⟨isExposed_face5_of_dual p (I_f r) hI_ne (l_f r) (M_f r)
        (hl_f_spec r).1 (hl_f_spec r).2, hF_ne, ?_⟩
      fin_cases r
      · exact finrank_face5_triple p (hlin_lat_2 0)
      · exact finrank_face5_triple p (hlin_lat_2 1)
      · exact finrank_face5_triple p (hlin_lat_2 2)
      · exact finrank_face5_triple p (hlin_lat_2 3)
      · refine finrank_face5_planar_ge_triple p {0, 1, 2, 3}
          (by decide : (0 : Fin 5) ∈ _) (by decide : (1 : Fin 5) ∈ _) (by decide : (2 : Fin 5) ∈ _)
          hlin_p012 ?_
        intro i hi
        fin_cases i
        · simp [hp0]
        · simp [hp1]
        · simp [hp2]
        · simp [hp3]
        · exfalso; revert hi; decide
  have hF_inj : ∀ r₁ r₂ : Fin 5, F_f r₁ = F_f r₂ → r₁ = r₂ := by
    intro r₁ r₂ h
    have hI : I_f r₁ = I_f r₂ := (face5_eq_iff hp_irr _ _).mp h
    fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (exfalso; revert hI; decide)
  -- Uncut base edges U = {E_e 0, E_e 1, E_e 2, E_e 3}
  let U : Set (Set E3) := {E_e 0, E_e 1, E_e 2, E_e 3}
  have hU_sub_faces1 : U ⊆ faces P 1 := by
    intro E hE
    have hex_k : ∃ k : Fin 4, E = E_e k := by
      rcases hE with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨k, rfl⟩ := hex_k
    let r_k : Fin 5 := k.castSucc
    have hinter_I : I_f 4 ∩ I_f r_k = I_e k := by dsimp only [r_k, I_f, I_e]; fin_cases k <;> decide
    let l_e : StrongDual ℝ E3 := l_f 4 + l_f r_k
    let M_e : ℝ := M_f 4 + M_f r_k
    have hl_e_eq : ∀ i ∈ I_e k, l_e (p i) = M_e := by
      intro i hi; rw [← hinter_I] at hi
      rcases Finset.mem_inter.mp hi with ⟨h1, h2⟩
      change l_f 4 (p i) + l_f r_k (p i) = M_f 4 + M_f r_k
      rw [(hl_f_spec 4).1 i h1, (hl_f_spec r_k).1 i h2]
    have hl_e_lt : ∀ i, i ∉ I_e k → l_e (p i) < M_e := by
      intro i hi; rw [← hinter_I, Finset.mem_inter] at hi
      change l_f 4 (p i) + l_f r_k (p i) < M_f 4 + M_f r_k
      by_cases h1 : i ∈ I_f 4
      · have h2 : i ∉ I_f r_k := fun h => hi ⟨h1, h⟩
        linarith [(hl_f_spec 4).1 i h1, (hl_f_spec r_k).2 i h2]
      · by_cases h2 : i ∈ I_f r_k
        · linarith [(hl_f_spec 4).2 i h1, (hl_f_spec r_k).1 i h2]
        · linarith [(hl_f_spec 4).2 i h1, (hl_f_spec r_k).2 i h2]
    have hIe_ne : (I_e k).Nonempty := ⟨k.castSucc, by simp [I_e]⟩
    have hEe_ne : (E_e k).Nonempty := ⟨p k.castSucc, subset_convexHull ℝ _ ⟨k.castSucc, by simp [I_e], rfl⟩⟩
    refine ⟨isExposed_face5_of_dual p (I_e k) hIe_ne l_e M_e hl_e_eq hl_e_lt, hEe_ne, ?_⟩
    exact finrank_face5_pair p (fun h => cyc4_castSucc_ne k (hp_inj h))
  have hinter_mem_U : ∀ r₁ r₂ : Fin 5,
      F_f r₁ ∩ F_f r₂ ∈ U ↔ r₁ ≠ r₂ ∧ (r₁ = 4 ∨ r₂ = 4) := by
    intro r₁ r₂
    have hinter_eq : F_f r₁ ∩ F_f r₂ = face5 p (I_f r₁ ∩ I_f r₂) :=
      face5_inter_of_duals p (I_f r₁) (I_f r₂) (l_f r₁) (l_f r₂) (M_f r₁) (M_f r₂)
        (hl_f_spec r₁).1 (hl_f_spec r₁).2 (hl_f_spec r₂).1 (hl_f_spec r₂).2
    rw [hinter_eq]
    dsimp only [U, E_e]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, face5_eq_iff hp_irr]
    fin_cases r₁ <;> fin_cases r₂ <;> decide
  -- Step 6: Unfolding maps φ_base and φ_lat
  let φ_base : E3 → E2 := fun x => !₂[x 0, x 1]
  let φ_lat : Fin 4 → E3 → E2 := fun k x =>
    !₂[x 0, x 1] - (lam_lat k * z₄⁻¹ * x 2) • n_edge k
  let φ_idx : Fin 5 → E3 → E2 := fun r =>
    if h : r.val < 4 then φ_lat ⟨r.val, h⟩ else φ_base
  let φ : Set E3 → E3 → E2 := fun G x =>
    if G = F_f 0 then φ_idx 0 x
    else if G = F_f 1 then φ_idx 1 x
    else if G = F_f 2 then φ_idx 2 x
    else if G = F_f 3 then φ_idx 3 x
    else φ_idx 4 x
  have hφ_F : ∀ (r : Fin 5) (x : E3), φ (F_f r) x = φ_idx r x := by
    intro r x
    have hne : ∀ a b : Fin 5, a ≠ b → F_f a ≠ F_f b := fun a b h heq => h (hF_inj a b heq)
    have hfin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
      fun k => by fin_cases k <;> decide
    rcases hfin5 r with rfl | rfl | rfl | rfl | rfl
    · dsimp only [φ]; rw [if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 1 0 (by decide)), if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 2 0 (by decide)), if_neg (hne 2 1 (by decide)), if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 3 0 (by decide)), if_neg (hne 3 1 (by decide)),
        if_neg (hne 3 2 (by decide)), if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 4 0 (by decide)), if_neg (hne 4 1 (by decide)),
        if_neg (hne 4 2 (by decide)), if_neg (hne 4 3 (by decide))]
  have hbase_z0 : ∀ x ∈ F_f 4, x 2 = 0 := by
    intro x hx
    obtain ⟨c, _, hc_z, _, rfl⟩ := (mem_face5_iff p (I_f 4) x).mp hx
    rw [Fin.sum_univ_five]
    have hc4 : c 4 = 0 := hc_z 4 (by decide)
    simp [hp0, hp1, hp2, hp3, hc4]
  have hφ_lat_lin : ∀ (k : Fin 4) (c₀ c₁ c₂ : ℝ) (x₀ x₁ x₂ : E3),
      φ_lat k (c₀ • x₀ + c₁ • x₁ + c₂ • x₂) =
        c₀ • φ_lat k x₀ + c₁ • φ_lat k x₁ + c₂ • φ_lat k x₂ := by
    intro k c₀ c₁ c₂ x₀ x₁ x₂
    ext j; fin_cases j <;> (dsimp only [φ_lat]; simp; ring)
  have hφ_lat_verts : ∀ k : Fin 4,
      φ_lat k (p k.castSucc) = A k ∧
      φ_lat k (p (cyc4 k).castSucc) = A (cyc4 k) ∧
      φ_lat k (p 4) = B_lat k := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [φ_lat]; rw [hp_z0 k, mul_zero, zero_smul, sub_zero]
    · dsimp only [φ_lat]; rw [hp_z0 (cyc4 k), mul_zero, zero_smul, sub_zero]
    · dsimp only [φ_lat]
      have hz : (p 4) 2 = z₄ := by simp [hp4]
      have hxy : (!₂[(p 4) 0, (p 4) 1] : E2) = P₄ := by
        ext j; fin_cases j <;> simp [hp4, P₄]
      rw [hz, hxy, mul_assoc, inv_mul_cancel₀ (ne_of_gt hz₄_pos), mul_one]
  refine ⟨U, φ, hU_sub_faces1, ?_, ?_, ?_, ?_⟩
  · -- Dual uncut-edge graph is a tree
    let eFac : Fin 5 ≃ faces P 2 :=
      { toFun := fun r => ⟨F_f r, (hF_mem_faces2 _).mpr ⟨r, rfl⟩⟩
        invFun := fun G => Classical.choose ((hF_mem_faces2 G.1).mp G.2)
        left_inv := fun r =>
          (hF_inj _ _ (Classical.choose_spec ((hF_mem_faces2 (F_f r)).mp
            ((hF_mem_faces2 (F_f r)).mpr ⟨r, rfl⟩)))).symm
        right_inv := fun G =>
          Subtype.ext (Classical.choose_spec ((hF_mem_faces2 G.1).mp G.2)).symm }
    let iso : starGraph5 ≃g
        SimpleGraph.fromRel (fun G₁ G₂ : faces P 2 => (G₁ : Set E3) ∩ G₂ ∈ U) :=
      { toEquiv := eFac
        map_rel_iff' := by
          intro r₁ r₂
          rw [SimpleGraph.fromRel_adj, starGraph5_adj, eFac.injective.ne_iff]
          change (r₁ ≠ r₂ ∧ (F_f r₁ ∩ F_f r₂ ∈ U ∨ F_f r₂ ∩ F_f r₁ ∈ U)) ↔ _
          rw [hinter_mem_U r₁ r₂, hinter_mem_U r₂ r₁]
          tauto }
    exact iso.isTree_iff.mp starGraph5_isTree
  · -- Isometry on each facet
    intro G hG x hx y hy
    obtain ⟨r, rfl⟩ := (hF_mem_faces2 G).mp hG
    rw [hφ_F r x, hφ_F r y]
    by_cases hr4 : r.val < 4
    · let k : Fin 4 := ⟨r.val, hr4⟩
      have hφ_eq : φ_idx r = φ_lat k := dif_pos hr4
      rw [hφ_eq]
      have hIf_eq : I_f r = {k.castSucc, (cyc4 k).castSucc, 4} := by
        dsimp only [k]
        fin_cases r
        · rfl
        · rfl
        · rfl
        · rfl
        · exact False.elim (hr4.false)
      rw [show F_f r = face5 p (I_f r) from rfl, hIf_eq] at hx hy
      obtain ⟨tb, h0, h1, h2, _⟩ := mk_tetraBasis
        (by
          let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
          have heq : ![p (cyc4 k).castSucc - p k.castSucc, p 4 - p k.castSucc,
              p (cyc4 (cyc4 k)).castSucc - p k.castSucc] =
            ![p (cyc4 k).castSucc - p k.castSucc,
              p (cyc4 (cyc4 k)).castSucc - p k.castSucc, p 4 - p k.castSucc] ∘ e := by
            funext i; fin_cases i <;> rfl
          rw [heq]; exact (hlin_base_3 k).comp e e.injective)
      rw [face5_triple_eq_facet p h0 h1 h2] at hx hy
      have hcx3 : tb.coord 3 x = 0 :=
        ((mem_faceSet_iff tb (Finset.univ.erase 3) x).mp hx).2 3 (Finset.notMem_erase 3 _)
      have hcy3 : tb.coord 3 y = 0 :=
        ((mem_faceSet_iff tb (Finset.univ.erase 3) y).mp hy).2 3 (Finset.notMem_erase 3 _)
      let Qk : Fin 4 → E2
        | 0 => A k
        | 1 => A (cyc4 k)
        | 2 => B_lat k
        | 3 => 0
      have hφ_bary : ∀ z : E3, tb.coord 3 z = 0 →
          φ_lat k z = ∑ i : Fin 4, tb.coord i z • Qk i := by
        intro z hz3
        have hcomb := tb.linear_combination_coord_eq_self z
        rw [Fin.sum_univ_four, hz3, zero_smul, add_zero, h0, h1, h2] at hcomb
        conv_lhs => rw [← hcomb]
        rw [hφ_lat_lin, (hφ_lat_verts k).1, (hφ_lat_verts k).2.1, (hφ_lat_verts k).2.2,
            Fin.sum_univ_four, hz3]
        dsimp only [Qk]; simp
      rw [hφ_bary x hcx3, hφ_bary y hcy3]
      exact barycentric_triangle_isometry tb 0 1 2 3
        (fun i => by fin_cases i <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        Qk
        (by dsimp only [Qk]; rw [h0, h1]; exact hA_dist_3d (cyc4 k) k)
        (by dsimp only [Qk]; rw [h0, h2]; exact (hB_dist_eq k).1)
        (by dsimp only [Qk]; rw [h1, h2]; exact (hB_dist_eq k).2)
        hcx3 hcy3
    · have hr_eq4 : r = 4 := Fin.ext (by have := r.isLt; omega)
      subst hr_eq4
      dsimp only [φ_idx]
      rw [dif_neg (by decide : ¬ (4 : Fin 5).val < 4)]
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖φ_base x - φ_base y‖ ^ 2 = ‖x - y‖ ^ 2 := by
        rw [e2_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [φ_base, hbase_z0 x hx, hbase_z0 y hy]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · -- Gluing along uncut base edges
    intro G₁ hG₁ G₂ hG₂ hU12 x hx
    obtain ⟨r₁, rfl⟩ := (hF_mem_faces2 G₁).mp hG₁
    obtain ⟨r₂, rfl⟩ := (hF_mem_faces2 G₂).mp hG₂
    rw [hφ_F r₁ x, hφ_F r₂ x]
    have hcond := (hinter_mem_U r₁ r₂).mp hU12
    have hφ_on_z0 : ∀ r : Fin 5, x 2 = 0 → φ_idx r x = φ_base x := by
      intro r hxz0
      dsimp only [φ_idx]
      split_ifs with hr
      · dsimp only [φ_lat]; rw [hxz0, mul_zero, zero_smul, sub_zero]
      · rfl
    rcases hcond.2 with rfl | rfl
    · have hxz0 : x 2 = 0 := hbase_z0 x hx.1
      rw [hφ_on_z0 4 hxz0, hφ_on_z0 r₂ hxz0]
    · have hxz0 : x 2 = 0 := hbase_z0 x hx.2
      rw [hφ_on_z0 r₁ hxz0, hφ_on_z0 4 hxz0]
  · -- Pairwise disjointness of unfolded relative interiors
    intro G₁ hG₁ G₂ hG₂ hne_G
    obtain ⟨r₁, rfl⟩ := (hF_mem_faces2 G₁).mp hG₁
    obtain ⟨r₂, rfl⟩ := (hF_mem_faces2 G₂).mp hG₂
    have hr12 : r₁ ≠ r₂ := fun h => hne_G (congrArg F_f h)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq_rev⟩
    have heq_img : φ_idx r₁ x = φ_idx r₂ y := by
      have h := heq_rev.symm; rwa [hφ_F r₁ x, hφ_F r₂ y] at h
    -- Helper extracting strict positive convex combination for any lateral facet r < 4
    have hlat_int : ∀ (r : Fin 5) (hr : r.val < 4) (z : E3),
        z ∈ intrinsicInterior ℝ (F_f r) →
        let k : Fin 4 := ⟨r.val, hr⟩
        ∃ c₀ c₁ c₂ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ c₀ + c₁ + c₂ = 1 ∧
          φ_idx r z = c₀ • A k + c₁ • A (cyc4 k) + c₂ • B_lat k := by
      intro r hr z hz
      let k : Fin 4 := ⟨r.val, hr⟩
      have hIf_eq : I_f r = {k.castSucc, (cyc4 k).castSucc, 4} := by
        dsimp only [k]; fin_cases r <;> first | rfl | exact False.elim hr.false
      rw [show F_f r = face5 p (I_f r) from rfl, hIf_eq] at hz
      have hlin_k : LinearIndependent ℝ ![p (cyc4 k).castSucc - p k.castSucc,
          p 4 - p k.castSucc, p (cyc4 (cyc4 k)).castSucc - p k.castSucc] := by
        let e : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
        have heq : ![p (cyc4 k).castSucc - p k.castSucc, p 4 - p k.castSucc,
            p (cyc4 (cyc4 k)).castSucc - p k.castSucc] =
          ![p (cyc4 k).castSucc - p k.castSucc,
            p (cyc4 (cyc4 k)).castSucc - p k.castSucc, p 4 - p k.castSucc] ∘ e := by
          funext i; fin_cases i <;> rfl
        rw [heq]; exact (hlin_base_3 k).comp e e.injective
      obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, rfl⟩ :=
        intrinsicInterior_face5_triple p hlin_k hz
      refine ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hcs, ?_⟩
      change φ_idx r _ = _
      dsimp only [φ_idx]; rw [dif_pos hr, hφ_lat_lin,
        (hφ_lat_verts k).1, (hφ_lat_verts k).2.1, (hφ_lat_verts k).2.2]
    -- Helper separating base F_f 4 from any lateral facet k
    have hbase_vs_lat : ∀ (k : Fin 4) (zb : E3), zb ∈ F_f 4 →
        ∀ {c₀ c₁ c₂ : ℝ}, 0 < c₂ → c₀ + c₁ + c₂ = 1 →
        φ_base zb ≠ c₀ • A k + c₁ • A (cyc4 k) + c₂ • B_lat k := by
      intro k zb hzb c₀ c₁ c₂ hc₂ hcs heq_bl
      obtain ⟨cb, hcb_nn, hcb_z, hcb_s, rfl⟩ := (mem_face5_iff p (I_f 4) zb).mp hzb
      have hcb4 : cb 4 = 0 := hcb_z 4 (by decide)
      have hφb_eq : φ_base (∑ i : Fin 5, cb i • p i) - A k =
          ∑ m : Fin 4, cb m.castSucc • (A m - A k) := by
        have hc0 : cb 0 = 1 - cb 1 - cb 2 - cb 3 := by
          rw [Fin.sum_univ_five, hcb4, add_zero] at hcb_s
          linarith only [hcb_s]
        ext j
        rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl
        · rw [Fin.sum_univ_five, Fin.sum_univ_four]
          simp only [φ_base, A, hcb4, zero_smul, add_zero, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          change (cb 0 * (p 0) 0 + cb 1 * (p 1) 0 + cb 2 * (p 2) 0 + cb 3 * (p 3) 0) -
              (p k.castSucc) 0 =
            cb 0 * ((p 0) 0 - (p k.castSucc) 0) + cb 1 * ((p 1) 0 - (p k.castSucc) 0) +
            cb 2 * ((p 2) 0 - (p k.castSucc) 0) + cb 3 * ((p 3) 0 - (p k.castSucc) 0)
          rw [hc0]; ring
        · rw [Fin.sum_univ_five, Fin.sum_univ_four]
          simp only [φ_base, A, hcb4, zero_smul, add_zero, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
          change (cb 0 * (p 0) 1 + cb 1 * (p 1) 1 + cb 2 * (p 2) 1 + cb 3 * (p 3) 1) -
              (p k.castSucc) 1 =
            cb 0 * ((p 0) 1 - (p k.castSucc) 1) + cb 1 * ((p 1) 1 - (p k.castSucc) 1) +
            cb 2 * ((p 2) 1 - (p k.castSucc) 1) + cb 3 * ((p 3) 1 - (p k.castSucc) 1)
          rw [hc0]; ring
      have hlhs_nn : 0 ≤ ⟪φ_base (∑ i : Fin 5, cb i • p i) - A k, n_edge k⟫ := by
        rw [hφb_eq, sum_inner]
        refine Finset.sum_nonneg fun m _ => ?_
        rw [inner_smul_left]
        exact mul_nonneg (hcb_nn m.castSucc) (hn_on_A_nonneg k m)
      have hB_n : ⟪B_lat k - A k, n_edge k⟫ = -h_lat k := by
        have hsub : B_lat k - A k = (P₄ - A k) - lam_lat k • n_edge k := by
          dsimp only [B_lat]; abel
        have hn1 : ⟪n_edge k, n_edge k⟫ = 1 := by
          rw [real_inner_self_eq_norm_sq, hn_norm k, one_pow]
        rw [hsub, inner_sub_left, inner_smul_left, hn1]
        dsimp only [lam_lat, d_apex]; simp
      have hrhs_neg : ⟪(c₀ • A k + c₁ • A (cyc4 k) + c₂ • B_lat k) - A k, n_edge k⟫ < 0 := by
        have hsub : (c₀ • A k + c₁ • A (cyc4 k) + c₂ • B_lat k) - A k =
            c₁ • (A (cyc4 k) - A k) + c₂ • (B_lat k - A k) := by
          have hc₀ : c₀ = 1 - c₁ - c₂ := by linarith only [hcs]
          rw [hc₀, sub_smul, sub_smul, one_smul,
              smul_sub c₁ (A (cyc4 k)) (A k), smul_sub c₂ (B_lat k) (A k)]
          abel
        rw [hsub, inner_add_left, inner_smul_left, inner_smul_left,
            (hn_on_A_zero k).2, hB_n]
        simp only [conj_trivial, mul_zero, zero_add]
        nlinarith only [hc₂, hh_lat_pos k]
      rw [heq_bl] at hlhs_nn
      linarith only [hlhs_nn, hrhs_neg]
    by_cases hr₁ : r₁.val < 4 <;> by_cases hr₂ : r₂.val < 4
    · -- Lateral k₁ vs Lateral k₂: Voronoi bisector separation!
      let k₁ : Fin 4 := ⟨r₁.val, hr₁⟩
      let k₂ : Fin 4 := ⟨r₂.val, hr₂⟩
      have hk12 : k₁ ≠ k₂ := fun h =>
        hr12 (Fin.ext (congrArg (fun z : Fin 4 => z.val) h))
      obtain ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, has, hx_eq⟩ := hlat_int r₁ hr₁ x hx
      obtain ⟨b₀, b₁, b₂, hb₀, hb₁, hb₂, hbs, hy_eq⟩ := hlat_int r₂ hr₂ y hy
      rw [hx_eq, hy_eq] at heq_img
      exact voronoi_triangles_disjoint (hB_lat_inj k₁ k₂ hk12)
        (hB_vor_le k₁ k₂).1 (hB_vor_le k₁ k₂).2
        (hB_vor_le k₂ k₁).1 (hB_vor_le k₂ k₁).2
        ha₀ ha₁ ha₂ has hb₀ hb₁ hb₂ hbs heq_img
    · -- Lateral k₁ vs Base 4
      have hr₂_eq : r₂ = 4 := Fin.ext (by have := r₂.isLt; omega)
      subst hr₂_eq
      obtain ⟨a₀, a₁, a₂, _, _, ha₂, has, hx_eq⟩ := hlat_int r₁ hr₁ x hx
      have hy_eq : φ_idx 4 y = φ_base y := by
        dsimp only [φ_idx]; rw [dif_neg (by decide : ¬ (4 : Fin 5).val < 4)]
      rw [hx_eq, hy_eq] at heq_img
      exact hbase_vs_lat ⟨r₁.val, hr₁⟩ y (intrinsicInterior_subset hy) ha₂ has heq_img.symm
    · -- Base 4 vs Lateral k₂
      have hr₁_eq : r₁ = 4 := Fin.ext (by have := r₁.isLt; omega)
      subst hr₁_eq
      obtain ⟨b₀, b₁, b₂, _, _, hb₂, hbs, hy_eq⟩ := hlat_int r₂ hr₂ y hy
      have hx_eq : φ_idx 4 x = φ_base x := by
        dsimp only [φ_idx]; rw [dif_neg (by decide : ¬ (4 : Fin 5).val < 4)]
      rw [hx_eq, hy_eq] at heq_img
      exact hbase_vs_lat ⟨r₂.val, hr₂⟩ x (intrinsicInterior_subset hx) hb₂ hbs heq_img
    · -- Base 4 vs Base 4 (impossible since r₁ ≠ r₂)
      have hr₁_eq : r₁ = 4 := Fin.ext (by have := r₁.isLt; omega)
      have hr₂_eq : r₂ = 4 := Fin.ext (by have := r₂.isLt; omega)
      exact hr12 (hr₁_eq.trans hr₂_eq.symm)

/-! ### Part 7: Case 2 (Triangular Bipyramid) and main theorem -/

private def flipY (z : E2) : E2 := !₂[z 0, -(z 1)]

private lemma flipY_sub (a b : E2) : flipY (a - b) = flipY a - flipY b := by
  ext i
  fin_cases i
  · simp [flipY]
  · simp [flipY]; ring

private lemma flipY_norm (z : E2) : ‖flipY z‖ = ‖z‖ := by
  have hsq : ‖flipY z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [e2_norm_sq, e2_norm_sq]; dsimp only [flipY]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma flipY_inner (a b : E2) : ⟪flipY a, flipY b⟫ = ⟪a, b⟫ := by
  rw [e2_inner, e2_inner]; dsimp only [flipY]; simp

private lemma flipY_det2 (a b : E2) : det2 (flipY a) (flipY b) = -det2 a b := by
  dsimp only [flipY, det2]; simp; ring

private lemma flipY_lin (Q₀ : E2) (a₁ a₂ : ℝ) (U₁ U₂ : E2) :
    flipY (Q₀ + a₁ • U₁ + a₂ • U₂) = flipY Q₀ + a₁ • flipY U₁ + a₂ • flipY U₂ := by
  ext i
  fin_cases i
  · simp [flipY]
  · simp [flipY]; ring

private lemma wing_base_disjoint
    {Q₀ V₁ V₃ V₄ W : E2}
    (h13 : 0 < det2 V₁ V₃) (h14 : det2 V₁ V₄ < 0) (h3W : 0 < det2 V₃ W)
    (hsep : 0 ≤ det2 V₁ W ∨ 0 < det2 W V₄)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    Q₀ + a₁ • V₃ + a₂ • W ≠ Q₀ + b₁ • V₁ + b₂ • V₄ := by
  intro heq
  have hsub : a₁ • V₃ + a₂ • W = b₁ • V₁ + b₂ • V₄ := by
    have h1 : (Q₀ + a₁ • V₃ + a₂ • W) - Q₀ = a₁ • V₃ + a₂ • W := by abel
    have h2 : (Q₀ + b₁ • V₁ + b₂ • V₄) - Q₀ = b₁ • V₁ + b₂ • V₄ := by abel
    rw [← h1, heq, h2]
  by_cases h1W : 0 ≤ det2 V₁ W
  · have hd := congrArg (det2 V₁) hsub
    have hV11 : det2 V₁ V₁ = 0 := by simp [det2]; ring
    rw [det2_lin_right, det2_lin_right, hV11, mul_zero, zero_add] at hd
    have hlhs : 0 < a₁ * det2 V₁ V₃ + a₂ * det2 V₁ W :=
      add_pos_of_pos_of_nonneg (mul_pos ha₁ h13) (mul_nonneg (le_of_lt ha₂) h1W)
    have hrhs : b₂ * det2 V₁ V₄ < 0 := mul_neg_of_pos_of_neg hb₂ h14
    linarith
  · push Not at h1W
    have hWV4 : 0 < det2 W V₄ := hsep.resolve_left (not_le_of_gt h1W)
    have hd := congrArg (det2 W) hsub
    have hWW : det2 W W = 0 := by simp [det2]; ring
    have hWV3 : det2 W V₃ = -det2 V₃ W := det2_antisymm V₃ W
    have hWV1 : det2 W V₁ = -det2 V₁ W := det2_antisymm V₁ W
    rw [det2_lin_right, det2_lin_right, hWW, mul_zero, add_zero, hWV3, hWV1] at hd
    have hlhs : a₁ * -det2 V₃ W < 0 := mul_neg_of_pos_of_neg ha₁ (neg_lt_zero.mpr h3W)
    have hrhs : 0 < b₁ * -det2 V₁ W + b₂ * det2 W V₄ :=
      add_pos (mul_pos hb₁ (neg_pos.mpr h1W)) (mul_pos hb₂ hWV4)
    linarith

private def doubleStarAdjB (a b : Fin 6) : Bool :=
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (b == 0 && (a == 1 || a == 2 || a == 3)) ||
  (a == 3 && (b == 4 || b == 5)) ||
  (b == 3 && (a == 4 || a == 5))

private abbrev doubleStarAdj (a b : Fin 6) : Prop := doubleStarAdjB a b = true

private lemma doubleStarAdj_symm (a b : Fin 6) : doubleStarAdj a b ↔ doubleStarAdj b a := by
  fin_cases a <;> fin_cases b <;> decide

private def doubleStarGraph6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel doubleStarAdj

private lemma doubleStarGraph6_adj (a b : Fin 6) :
    doubleStarGraph6.Adj a b ↔ a ≠ b ∧ doubleStarAdj a b := by
  rw [doubleStarGraph6, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

private lemma doubleStarGraph6_isTree : doubleStarGraph6.IsTree := by
  classical
  refine isTree_of_connected_and_sum_deg doubleStarGraph6 ?_ ?_
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun w => ?_⟩
    have h01 : doubleStarGraph6.Adj 0 1 := by rw [doubleStarGraph6_adj]; decide
    have h02 : doubleStarGraph6.Adj 0 2 := by rw [doubleStarGraph6_adj]; decide
    have h03 : doubleStarGraph6.Adj 0 3 := by rw [doubleStarGraph6_adj]; decide
    have h34 : doubleStarGraph6.Adj 3 4 := by rw [doubleStarGraph6_adj]; decide
    have h35 : doubleStarGraph6.Adj 3 5 := by rw [doubleStarGraph6_adj]; decide
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
    · exact h03.reachable.trans h34.reachable
    · exact h03.reachable.trans h35.reachable
  · have hdeg : ∀ v : Fin 6, doubleStarGraph6.degree v =
        if v = 0 ∨ v = 3 then 3 else 1 := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : doubleStarGraph6.neighborFinset v =
          Finset.univ.filter (fun w : Fin 6 => v ≠ w ∧ doubleStarAdj v w) := by
        ext w; simp [SimpleGraph.mem_neighborFinset, doubleStarGraph6_adj]
      rw [this]
      fin_cases v <;> decide
    have hsum : (∑ v : Fin 6, doubleStarGraph6.degree v) =
        ∑ v : Fin 6, (if v = 0 ∨ v = 3 then 3 else 1) :=
      Finset.sum_congr rfl (fun v _ => hdeg v)
    rw [hsum]
    decide

private lemma tri_bipyramid_index_classify :
    ∀ I : Finset (Fin 5),
      3 ≤ I.card → I.card ≤ 4 →
      ¬ (0 ∈ I ∧ 1 ∈ I ∧ 2 ∈ I) →
      ¬ (3 ∈ I ∧ 4 ∈ I) →
      I = {0, 1, 3} ∨ I = {0, 2, 3} ∨ I = {1, 2, 3} ∨
      I = {0, 1, 4} ∨ I = {0, 2, 4} ∨ I = {1, 2, 4} := by
  decide

set_option maxHeartbeats 1600000 in
private lemma unfold_tri_bipyramid (q : Fin 5 → E3)
    (hq_inj : Function.Injective q)
    (hq_irr : ∀ i : Fin 5, q i ∉ convexHull ℝ (q '' {j : Fin 5 | j ≠ i}))
    (hint : (interior (convexHull ℝ (Set.range q))).Nonempty)
    {α₀ α₁ α₂ β₃ β₄ : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα_sum : α₀ + α₁ + α₂ = 1)
    (hβ₃ : 0 < β₃) (hβ₄ : 0 < β₄) (hβ_sum : β₃ + β₄ = 1)
    (hrad_q : α₀ • q 0 + α₁ • q 1 + α₂ • q 2 = β₃ • q 3 + β₄ • q 4) :
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (Set.range q)) := by
  classical
  -- Step 1: ![q 1 - q 0, q 2 - q 0, q 3 - q 0] is linearly independent
  have hq4_sub : q 4 - q 0 =
      (β₄⁻¹ * α₁) • (q 1 - q 0) + (β₄⁻¹ * α₂) • (q 2 - q 0) - (β₄⁻¹ * β₃) • (q 3 - q 0) := by
    have h1 : β₄ • (q 4 - q 0) =
        α₁ • (q 1 - q 0) + α₂ • (q 2 - q 0) - β₃ • (q 3 - q 0) := by
      calc β₄ • (q 4 - q 0)
          = (β₃ • q 3 + β₄ • q 4) - β₃ • q 3 - β₄ • q 0 := by rw [smul_sub]; abel
        _ = (α₀ • q 0 + α₁ • q 1 + α₂ • q 2) - β₃ • q 3 - β₄ • q 0 := by rw [← hrad_q]
        _ = α₁ • (q 1 - q 0) + α₂ • (q 2 - q 0) - β₃ • (q 3 - q 0) +
            (α₀ + α₁ + α₂ - (β₃ + β₄)) • q 0 := by
              simp only [smul_sub, sub_smul, add_smul]; abel
        _ = α₁ • (q 1 - q 0) + α₂ • (q 2 - q 0) - β₃ • (q 3 - q 0) := by
              rw [hα_sum, hβ_sum, sub_self, zero_smul, add_zero]
    rw [← inv_smul_smul₀ (ne_of_gt hβ₄) (q 4 - q 0), h1,
        smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  have hlin_q : LinearIndependent ℝ ![q 1 - q 0, q 2 - q 0, q 3 - q 0] := by
    refine linIndep_three_of_span_fin5 q hint fun i => ?_
    let W := Submodule.span ℝ (Set.range ![q 1 - q 0, q 2 - q 0, q 3 - q 0])
    have hfin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
      fun k => by fin_cases k <;> decide
    rcases hfin5 i with rfl | rfl | rfl | rfl | rfl
    · rw [sub_self]; exact W.zero_mem
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · rw [hq4_sub]
      exact W.sub_mem
        (W.add_mem (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩)))
        (W.smul_mem _ (Submodule.subset_span ⟨2, rfl⟩))
  -- Step 2: Orthonormal frame placing q 0, q 1, q 2 in {z = 0}, q 3 in {z > 0}, q 4 in {z < 0}
  obtain ⟨Fr, L, x₂, y₂, x₃, y₃, z₃, _, hL_pos, hy₂_pos, hz₃_pos, hf0, hf1, hf2, hf3⟩ :=
    gram_schmidt_three (q 0) hlin_q
  refine Fr.hasUnfolding_of_image (convexHull ℝ (Set.range q)) ?_
  rw [Fr.image_convexHull, ← Set.range_comp]
  let p : Fin 5 → E3 := Fr.fwd ∘ q
  have hp_inj : Function.Injective p := Fr.fwd_injective.comp hq_inj
  have hp_irr : ∀ i : Fin 5, p i ∉ convexHull ℝ (p '' {j : Fin 5 | j ≠ i}) := by
    intro i hmem
    have himg : p '' {j : Fin 5 | j ≠ i} = Fr.fwd '' (q '' {j : Fin 5 | j ≠ i}) :=
      Set.image_comp Fr.fwd q _
    rw [himg, ← Fr.image_convexHull] at hmem
    exact hq_irr i ((Fr.fwd_injective.mem_set_image).mp hmem)
  have hp0 : p 0 = !₂[0, 0, 0] := hf0
  have hp1 : p 1 = !₂[L, 0, 0] := by
    change Fr.fwd (q 1) = _; rw [show q 1 = q 0 + (q 1 - q 0) by abel]; exact hf1
  have hp2 : p 2 = !₂[x₂, y₂, 0] := by
    change Fr.fwd (q 2) = _; rw [show q 2 = q 0 + (q 2 - q 0) by abel]; exact hf2
  have hp3 : p 3 = !₂[x₃, y₃, z₃] := by
    change Fr.fwd (q 3) = _; rw [show q 3 = q 0 + (q 3 - q 0) by abel]; exact hf3
  have hrad_p : α₀ • p 0 + α₁ • p 1 + α₂ • p 2 = β₃ • p 3 + β₄ • p 4 := by
    have hcomb3 : ∀ (a b c : ℝ), a + b + c = 1 → ∀ (x y w z : E3),
        (a • x + b • y + c • w) - z = a • (x - z) + b • (y - z) + c • (w - z) := by
      intro a b c habc x y w z
      calc (a • x + b • y + c • w) - z
          = (a • x + b • y + c • w) - (a + b + c) • z := by rw [habc, one_smul]
        _ = a • (x - z) + b • (y - z) + c • (w - z) := by simp only [add_smul, smul_sub]; abel
    have hcomb2 : ∀ (a b : ℝ), a + b = 1 → ∀ (x y z : E3),
        (a • x + b • y) - z = a • (x - z) + b • (y - z) := by
      intro a b hab x y z
      calc (a • x + b • y) - z = (a • x + b • y) - (a + b) • z := by rw [hab, one_smul]
        _ = a • (x - z) + b • (y - z) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hp_sub : ∀ i : Fin 5, p i - p 0 = Fr.linFwd (q i - q 0) :=
      fun i => Fr.fwd_sub (q i) (q 0)
    have hsub : (α₀ • p 0 + α₁ • p 1 + α₂ • p 2) - p 0 = (β₃ • p 3 + β₄ • p 4) - p 0 := by
      rw [hcomb3 α₀ α₁ α₂ hα_sum, hcomb2 β₃ β₄ hβ_sum,
          hp_sub 0, hp_sub 1, hp_sub 2, hp_sub 3, hp_sub 4,
          ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add,
          ← map_smul, ← map_smul, ← map_add,
          ← hcomb3 α₀ α₁ α₂ hα_sum, ← hcomb2 β₃ β₄ hβ_sum, hrad_q]
    exact sub_left_inj.mp hsub
  let x₄ : ℝ := β₄⁻¹ * (α₁ * L + α₂ * x₂ - β₃ * x₃)
  let y₄ : ℝ := β₄⁻¹ * (α₂ * y₂ - β₃ * y₃)
  let z₄ : ℝ := -(β₄⁻¹ * β₃ * z₃)
  have hz₄_neg : z₄ < 0 := by
    dsimp only [z₄]
    have : 0 < β₄⁻¹ * β₃ * z₃ := by positivity
    linarith
  have hp4 : p 4 = !₂[x₄, y₄, z₄] := by
    have h1 : β₄ • p 4 = α₀ • p 0 + α₁ • p 1 + α₂ • p 2 - β₃ • p 3 := by
      rw [hrad_p]; abel
    have h2 : p 4 = β₄⁻¹ • (α₀ • p 0 + α₁ • p 1 + α₂ • p 2 - β₃ • p 3) := by
      rw [← h1, inv_smul_smul₀ (ne_of_gt hβ₄)]
    rw [h2, hp0, hp1, hp2, hp3]
    ext i
    fin_cases i
    · dsimp only [x₄]; simp
    · dsimp only [y₄]; simp
    · dsimp only [z₄]; simp; ring
  -- Step 3: North and South 3-simplex bases bN = (p 0, p 1, p 2, p 3) and bS = (p 0, p 1, p 2, p 4)
  have hlin_N : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0, p 3 - p 0] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    change g 0 • (p 1 - p 0) + g 1 • (p 2 - p 0) + g 2 • (p 3 - p 0) = 0 at hg
    have hz := congrArg (fun v : E3 => v 2) hg
    simp [hp0, hp1, hp2, hp3, ne_of_gt hz₃_pos] at hz
    have hy := congrArg (fun v : E3 => v 1) hg
    simp [hp0, hp1, hp2, hp3, hz, ne_of_gt hy₂_pos] at hy
    have hx := congrArg (fun v : E3 => v 0) hg
    simp [hp0, hp1, hp2, hp3, hz, hy, ne_of_gt hL_pos] at hx
    fin_cases i <;> assumption
  have hlin_S : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0, p 4 - p 0] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_three] at hg
    change g 0 • (p 1 - p 0) + g 1 • (p 2 - p 0) + g 2 • (p 4 - p 0) = 0 at hg
    have hz := congrArg (fun v : E3 => v 2) hg
    simp [hp0, hp1, hp2, hp4, ne_of_lt hz₄_neg] at hz
    have hy := congrArg (fun v : E3 => v 1) hg
    simp [hp0, hp1, hp2, hp4, hz, ne_of_gt hy₂_pos] at hy
    have hx := congrArg (fun v : E3 => v 0) hg
    simp [hp0, hp1, hp2, hp4, hz, hy, ne_of_gt hL_pos] at hx
    fin_cases i <;> assumption
  obtain ⟨bN, hbN0, hbN1, hbN2, hbN3⟩ := mk_tetraBasis hlin_N
  obtain ⟨bS, hbS0, hbS1, hbS2, hbS3⟩ := mk_tetraBasis hlin_S
  -- Step 4: Facets F_b (Fin 6) and uncut edges U (5 edges of double-star tree)
  let P : Set E3 := convexHull ℝ (Set.range p)
  let I_b : Fin 6 → Finset (Fin 5)
    | 0 => {0, 1, 3}
    | 1 => {0, 2, 3}
    | 2 => {1, 2, 3}
    | 3 => {0, 1, 4}
    | 4 => {0, 2, 4}
    | 5 => {1, 2, 4}
  let F_b : Fin 6 → Set E3 := fun r => face5 p (I_b r)
  have hFb_eq_facet :
      F_b 0 = facet bN 2 ∧ F_b 1 = facet bN 1 ∧ F_b 2 = facet bN 0 ∧
      F_b 3 = facet bS 2 ∧ F_b 4 = facet bS 1 ∧ F_b 5 = facet bS 0 := by
    have haux : ∀ (tb : AffineBasis (Fin 4) ℝ E3) (a : Fin 5) (ht0 : tb 0 = p 0)
        (ht1 : tb 1 = p 1) (ht2 : tb 2 = p 2) (ht3 : tb 3 = p a),
        face5 p {0, 1, a} = facet tb 2 ∧
        face5 p {0, 2, a} = facet tb 1 ∧
        face5 p {1, 2, a} = facet tb 0 := by
      intro tb a ht0 ht1 ht2 ht3
      refine ⟨?_, ?_, ?_⟩ <;>
        (dsimp only [face5, facet, faceSet]; congr 1; ext x;
         simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
           Finset.mem_erase, Finset.mem_univ, and_true];
         constructor)
      · rintro ⟨j, rfl | rfl | rfl, rfl⟩
        · exact ⟨0, by decide, ht0⟩
        · exact ⟨1, by decide, ht1⟩
        · exact ⟨3, by decide, ht3⟩
      · rintro ⟨k, hk, rfl⟩
        fin_cases k
        · exact ⟨0, Or.inl rfl, ht0.symm⟩
        · exact ⟨1, Or.inr (Or.inl rfl), ht1.symm⟩
        · exact False.elim (hk rfl)
        · exact ⟨a, Or.inr (Or.inr rfl), ht3.symm⟩
      · rintro ⟨j, rfl | rfl | rfl, rfl⟩
        · exact ⟨0, by decide, ht0⟩
        · exact ⟨2, by decide, ht2⟩
        · exact ⟨3, by decide, ht3⟩
      · rintro ⟨k, hk, rfl⟩
        fin_cases k
        · exact ⟨0, Or.inl rfl, ht0.symm⟩
        · exact False.elim (hk rfl)
        · exact ⟨2, Or.inr (Or.inl rfl), ht2.symm⟩
        · exact ⟨a, Or.inr (Or.inr rfl), ht3.symm⟩
      · rintro ⟨j, rfl | rfl | rfl, rfl⟩
        · exact ⟨1, by decide, ht1⟩
        · exact ⟨2, by decide, ht2⟩
        · exact ⟨3, by decide, ht3⟩
      · rintro ⟨k, hk, rfl⟩
        fin_cases k
        · exact False.elim (hk rfl)
        · exact ⟨1, Or.inl rfl, ht1.symm⟩
        · exact ⟨2, Or.inr (Or.inl rfl), ht2.symm⟩
        · exact ⟨a, Or.inr (Or.inr rfl), ht3.symm⟩
    have hN := haux bN 3 hbN0 hbN1 hbN2 hbN3
    have hS := haux bS 4 hbS0 hbS1 hbS2 hbS3
    exact ⟨hN.1, hN.2.1, hN.2.2, hS.1, hS.2.1, hS.2.2⟩
  let l_b : Fin 6 → StrongDual ℝ E3
    | 0 => mkDual3 0 (-1) (y₃ * z₃⁻¹)
    | 1 => mkDual3 (-y₂) x₂ ((y₂ * x₃ - x₂ * y₃) * z₃⁻¹)
    | 2 => mkDual3 y₂ (L - x₂) ((y₂ * L - y₂ * x₃ - (L - x₂) * y₃) * z₃⁻¹)
    | 3 => mkDual3 0 (-1) (y₄ * z₄⁻¹)
    | 4 => mkDual3 (-y₂) x₂ ((y₂ * x₄ - x₂ * y₄) * z₄⁻¹)
    | 5 => mkDual3 y₂ (L - x₂) ((y₂ * L - y₂ * x₄ - (L - x₂) * y₄) * z₄⁻¹)
  let M_b : Fin 6 → ℝ
    | 0 => 0 | 1 => 0 | 2 => y₂ * L
    | 3 => 0 | 4 => 0 | 5 => y₂ * L
  have hl_b_spec : ∀ r : Fin 6,
      (∀ i ∈ I_b r, l_b r (p i) = M_b r) ∧ (∀ i, i ∉ I_b r → l_b r (p i) < M_b r) := by
    have hLy : 0 < y₂ * L := mul_pos hy₂_pos hL_pos
    have hz₃_ne : z₃ ≠ 0 := ne_of_gt hz₃_pos
    have hz₄_ne : z₄ ≠ 0 := ne_of_lt hz₄_neg
    have hrad_dual : ∀ l : StrongDual ℝ E3,
        α₀ * l (p 0) + α₁ * l (p 1) + α₂ * l (p 2) = β₃ * l (p 3) + β₄ * l (p 4) := by
      intro l
      have := congrArg l hrad_p
      simpa [map_add, l.map_smul, smul_eq_mul] using this
    have hp3_0 : (p 3) 0 = x₃ := by simp [hp3]
    have hp3_1 : (p 3) 1 = y₃ := by simp [hp3]
    have hp3_2 : (p 3) 2 = z₃ := by simp [hp3]
    have hp4_0 : (p 4) 0 = x₄ := by simp [hp4]
    have hp4_1 : (p 4) 1 = y₄ := by simp [hp4]
    have hp4_2 : (p 4) 2 = z₄ := by simp [hp4]
    have hfin5 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
      fun k => by fin_cases k <;> decide
    intro r
    fin_cases r
    · -- r = 0: {0, 1, 3}, M = 0
      have h0 : l_b 0 (p 0) = 0 := by simp [l_b, mkDual3_apply, hp0]
      have h1 : l_b 0 (p 1) = 0 := by simp [l_b, mkDual3_apply, hp1]
      have h2 : l_b 0 (p 2) = -y₂ := by simp [l_b, mkDual3_apply, hp2]
      have h3 : l_b 0 (p 3) = 0 := by
        dsimp only [l_b]; rw [mkDual3_apply, hp3_0, hp3_1, hp3_2]; field_simp [hz₃_ne]; ring
      have h4 : l_b 0 (p 4) < 0 := by
        have hr := hrad_dual (l_b 0); rw [h0, h1, h2, h3] at hr
        have hneg : β₄ * l_b 0 (p 4) < 0 := by linarith only [hr, mul_pos hα₂ hy₂_pos]
        exact neg_of_mul_neg_right hneg (le_of_lt hβ₄)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h0 | exact h1 | exact h3 | (rw [h2]; dsimp only [M_b]; linarith only [hy₂_pos]) | exact h4 | (exfalso; revert hi; decide)
    · -- r = 1: {0, 2, 3}, M = 0
      have h0 : l_b 1 (p 0) = 0 := by simp [l_b, mkDual3_apply, hp0]
      have h1 : l_b 1 (p 1) = -(y₂ * L) := by simp [l_b, mkDual3_apply, hp1]
      have h2 : l_b 1 (p 2) = 0 := by simp [l_b, mkDual3_apply, hp2]; ring
      have h3 : l_b 1 (p 3) = 0 := by
        dsimp only [l_b]; rw [mkDual3_apply, hp3_0, hp3_1, hp3_2]; field_simp [hz₃_ne]; ring
      have h4 : l_b 1 (p 4) < 0 := by
        have hr := hrad_dual (l_b 1); rw [h0, h1, h2, h3] at hr
        have hneg : β₄ * l_b 1 (p 4) < 0 := by linarith only [hr, mul_pos hα₁ hLy]
        exact neg_of_mul_neg_right hneg (le_of_lt hβ₄)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h0 | exact h2 | exact h3 | (rw [h1]; dsimp only [M_b]; linarith only [hLy]) | exact h4 | (exfalso; revert hi; decide)
    · -- r = 2: {1, 2, 3}, M = y₂ * L
      have h0 : l_b 2 (p 0) = 0 := by simp [l_b, mkDual3_apply, hp0]
      have h1 : l_b 2 (p 1) = y₂ * L := by simp [l_b, mkDual3_apply, hp1]
      have h2 : l_b 2 (p 2) = y₂ * L := by simp [l_b, mkDual3_apply, hp2]; ring
      have h3 : l_b 2 (p 3) = y₂ * L := by
        dsimp only [l_b]; rw [mkDual3_apply, hp3_0, hp3_1, hp3_2]; field_simp [hz₃_ne]; ring
      have h4 : l_b 2 (p 4) < y₂ * L := by
        have hr := hrad_dual (l_b 2); rw [h0, h1, h2, h3] at hr
        have hdiff : β₄ * (y₂ * L - l_b 2 (p 4)) = α₀ * (y₂ * L) := by
          calc β₄ * (y₂ * L - l_b 2 (p 4))
              = (β₃ + β₄) * (y₂ * L) - (β₃ * (y₂ * L) + β₄ * l_b 2 (p 4)) := by ring
            _ = (α₀ + α₁ + α₂) * (y₂ * L) - (α₀ * 0 + α₁ * (y₂ * L) + α₂ * (y₂ * L)) := by
                  rw [hβ_sum, hα_sum, ← hr]
            _ = α₀ * (y₂ * L) := by ring
        have hpos : 0 < β₄ * (y₂ * L - l_b 2 (p 4)) := by rw [hdiff]; exact mul_pos hα₀ hLy
        linarith only [pos_of_mul_pos_right hpos (le_of_lt hβ₄)]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 | exact h2 | exact h3 | (rw [h0]; dsimp only [M_b]; exact hLy) | exact h4 | (exfalso; revert hi; decide)
    · -- r = 3: {0, 1, 4}, M = 0
      have h0 : l_b 3 (p 0) = 0 := by simp [l_b, mkDual3_apply, hp0]
      have h1 : l_b 3 (p 1) = 0 := by simp [l_b, mkDual3_apply, hp1]
      have h2 : l_b 3 (p 2) = -y₂ := by simp [l_b, mkDual3_apply, hp2]
      have h4 : l_b 3 (p 4) = 0 := by
        dsimp only [l_b]; rw [mkDual3_apply, hp4_0, hp4_1, hp4_2]; field_simp [hz₄_ne]; ring
      have h3 : l_b 3 (p 3) < 0 := by
        have hr := hrad_dual (l_b 3); rw [h0, h1, h2, h4] at hr
        have hneg : β₃ * l_b 3 (p 3) < 0 := by linarith only [hr, mul_pos hα₂ hy₂_pos]
        exact neg_of_mul_neg_right hneg (le_of_lt hβ₃)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h0 | exact h1 | exact h4 | (rw [h2]; dsimp only [M_b]; linarith only [hy₂_pos]) | exact h3 | (exfalso; revert hi; decide)
    · -- r = 4: {0, 2, 4}, M = 0
      have h0 : l_b 4 (p 0) = 0 := by simp [l_b, mkDual3_apply, hp0]
      have h1 : l_b 4 (p 1) = -(y₂ * L) := by simp [l_b, mkDual3_apply, hp1]
      have h2 : l_b 4 (p 2) = 0 := by simp [l_b, mkDual3_apply, hp2]; ring
      have h4 : l_b 4 (p 4) = 0 := by
        dsimp only [l_b]; rw [mkDual3_apply, hp4_0, hp4_1, hp4_2]; field_simp [hz₄_ne]; ring
      have h3 : l_b 4 (p 3) < 0 := by
        have hr := hrad_dual (l_b 4); rw [h0, h1, h2, h4] at hr
        have hneg : β₃ * l_b 4 (p 3) < 0 := by linarith only [hr, mul_pos hα₁ hLy]
        exact neg_of_mul_neg_right hneg (le_of_lt hβ₃)
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h0 | exact h2 | exact h4 | (rw [h1]; dsimp only [M_b]; linarith only [hLy]) | exact h3 | (exfalso; revert hi; decide)
    · -- r = 5: {1, 2, 4}, M = y₂ * L
      have h0 : l_b 5 (p 0) = 0 := by simp [l_b, mkDual3_apply, hp0]
      have h1 : l_b 5 (p 1) = y₂ * L := by simp [l_b, mkDual3_apply, hp1]
      have h2 : l_b 5 (p 2) = y₂ * L := by simp [l_b, mkDual3_apply, hp2]; ring
      have h4 : l_b 5 (p 4) = y₂ * L := by
        dsimp only [l_b]; rw [mkDual3_apply, hp4_0, hp4_1, hp4_2]; field_simp [hz₄_ne]; ring
      have h3 : l_b 5 (p 3) < y₂ * L := by
        have hr := hrad_dual (l_b 5); rw [h0, h1, h2, h4] at hr
        have hdiff : β₃ * (y₂ * L - l_b 5 (p 3)) = α₀ * (y₂ * L) := by
          calc β₃ * (y₂ * L - l_b 5 (p 3))
              = (β₃ + β₄) * (y₂ * L) - (β₃ * l_b 5 (p 3) + β₄ * (y₂ * L)) := by ring
            _ = (α₀ + α₁ + α₂) * (y₂ * L) - (α₀ * 0 + α₁ * (y₂ * L) + α₂ * (y₂ * L)) := by
                  rw [hβ_sum, hα_sum, ← hr]
            _ = α₀ * (y₂ * L) := by ring
        have hpos : 0 < β₃ * (y₂ * L - l_b 5 (p 3)) := by rw [hdiff]; exact mul_pos hα₀ hLy
        linarith only [pos_of_mul_pos_right hpos (le_of_lt hβ₃)]
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> rcases hfin5 i with rfl | rfl | rfl | rfl | rfl <;>
        first | exact h1 | exact h2 | exact h4 | (rw [h0]; dsimp only [M_b]; exact hLy) | exact h3 | (exfalso; revert hi; decide)
  have hFb_mem_faces2 : ∀ G : Set E3, G ∈ faces P 2 ↔ ∃ r : Fin 6, G = F_b r := by
    intro G
    constructor
    · rintro ⟨hexp, hne, hdim⟩
      obtain ⟨l, M, hM_ge, hI_ne, rfl⟩ := exposed_fin5_characterize p hexp hne
      set I := Finset.univ.filter (fun i : Fin 5 => l (p i) = M)
      have hcard_ge3 : 3 ≤ I.card := by
        have := finrank_face5_le_card_sub_one p hI_ne; omega
      have hcard_le4 : I.card ≤ 4 := by
        by_contra hgt
        have heq5 : I.card = 5 := by
          have := (Finset.card_le_univ I).trans (by simp : (Finset.univ : Finset (Fin 5)).card ≤ 5)
          omega
        have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I heq5
        rw [hI_univ, finrank_face5_univ_eq_three p hlin_N] at hdim
        omega
      have hl_rad : α₀ * l (p 0) + α₁ * l (p 1) + α₂ * l (p 2) = β₃ * l (p 3) + β₄ * l (p 4) := by
        have := congrArg l hrad_p; simpa [map_add, l.map_smul, smul_eq_mul] using this
      have hno012 : ¬ (0 ∈ I ∧ 1 ∈ I ∧ 2 ∈ I) := by
        rintro ⟨h0, h1, h2⟩
        have hl0 : l (p 0) = M := (Finset.mem_filter.mp h0).2
        have hl1 : l (p 1) = M := (Finset.mem_filter.mp h1).2
        have hl2 : l (p 2) = M := (Finset.mem_filter.mp h2).2
        have hl3_le := hM_ge 3
        have hl4_le := hM_ge 4
        have hsumM : β₃ * l (p 3) + β₄ * l (p 4) = M := by
          rw [← hl_rad, hl0, hl1, hl2]
          calc α₀ * M + α₁ * M + α₂ * M = (α₀ + α₁ + α₂) * M := by ring
            _ = M := by rw [hα_sum, one_mul]
        have hdiff : β₃ * (M - l (p 3)) + β₄ * (M - l (p 4)) = 0 := by
          calc β₃ * (M - l (p 3)) + β₄ * (M - l (p 4))
              = (β₃ + β₄) * M - (β₃ * l (p 3) + β₄ * l (p 4)) := by ring
            _ = 0 := by rw [hβ_sum, one_mul, hsumM, sub_self]
        have hl3 : l (p 3) = M := by nlinarith only [hdiff, hβ₃, hβ₄, hl3_le, hl4_le]
        have hl4 : l (p 4) = M := by nlinarith only [hdiff, hβ₃, hβ₄, hl3_le, hl4_le]
        have hI_univ : I = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true, I, Finset.mem_filter, true_and]
          fin_cases j <;> assumption
        rw [hI_univ] at hcard_le4; simp at hcard_le4
      have hno34 : ¬ (3 ∈ I ∧ 4 ∈ I) := by
        rintro ⟨h3, h4⟩
        have hl3 : l (p 3) = M := (Finset.mem_filter.mp h3).2
        have hl4 : l (p 4) = M := (Finset.mem_filter.mp h4).2
        have hl0_le := hM_ge 0
        have hl1_le := hM_ge 1
        have hl2_le := hM_ge 2
        have hsumM : α₀ * l (p 0) + α₁ * l (p 1) + α₂ * l (p 2) = M := by
          rw [hl_rad, hl3, hl4]
          calc β₃ * M + β₄ * M = (β₃ + β₄) * M := by ring
            _ = M := by rw [hβ_sum, one_mul]
        have hdiff : α₀ * (M - l (p 0)) + α₁ * (M - l (p 1)) + α₂ * (M - l (p 2)) = 0 := by
          calc α₀ * (M - l (p 0)) + α₁ * (M - l (p 1)) + α₂ * (M - l (p 2))
              = (α₀ + α₁ + α₂) * M - (α₀ * l (p 0) + α₁ * l (p 1) + α₂ * l (p 2)) := by ring
            _ = 0 := by rw [hα_sum, one_mul, hsumM, sub_self]
        have hl0 : l (p 0) = M := by nlinarith only [hdiff, hα₀, hα₁, hα₂, hl0_le, hl1_le, hl2_le]
        have hl1 : l (p 1) = M := by nlinarith only [hdiff, hα₀, hα₁, hα₂, hl0_le, hl1_le, hl2_le]
        have hl2 : l (p 2) = M := by nlinarith only [hdiff, hα₀, hα₁, hα₂, hl0_le, hl1_le, hl2_le]
        have hI_univ : I = Finset.univ := by
          ext j; simp only [Finset.mem_univ, iff_true, I, Finset.mem_filter, true_and]
          fin_cases j <;> assumption
        rw [hI_univ] at hcard_le4; simp at hcard_le4
      rcases tri_bipyramid_index_classify I hcard_ge3 hcard_le4 hno012 hno34 with
        hI | hI | hI | hI | hI | hI
      · exact ⟨0, congrArg (face5 p) hI⟩
      · exact ⟨1, congrArg (face5 p) hI⟩
      · exact ⟨2, congrArg (face5 p) hI⟩
      · exact ⟨3, congrArg (face5 p) hI⟩
      · exact ⟨4, congrArg (face5 p) hI⟩
      · exact ⟨5, congrArg (face5 p) hI⟩
    · rintro ⟨r, rfl⟩
      have hI_ne : (I_b r).Nonempty := by fin_cases r <;> decide
      have hF_ne : (F_b r).Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hI_ne
        exact ⟨p i₀, subset_convexHull ℝ _ ⟨i₀, Finset.mem_coe.mpr hi₀, rfl⟩⟩
      refine ⟨isExposed_face5_of_dual p (I_b r) hI_ne (l_b r) (M_b r)
        (hl_b_spec r).1 (hl_b_spec r).2, hF_ne, ?_⟩
      fin_cases r
      · change Module.finrank ℝ (vectorSpan ℝ (F_b 0)) = 2
        rw [hFb_eq_facet.1]; exact finrank_vectorSpan_faceSet bN (by decide)
      · change Module.finrank ℝ (vectorSpan ℝ (F_b 1)) = 2
        rw [hFb_eq_facet.2.1]; exact finrank_vectorSpan_faceSet bN (by decide)
      · change Module.finrank ℝ (vectorSpan ℝ (F_b 2)) = 2
        rw [hFb_eq_facet.2.2.1]; exact finrank_vectorSpan_faceSet bN (by decide)
      · change Module.finrank ℝ (vectorSpan ℝ (F_b 3)) = 2
        rw [hFb_eq_facet.2.2.2.1]; exact finrank_vectorSpan_faceSet bS (by decide)
      · change Module.finrank ℝ (vectorSpan ℝ (F_b 4)) = 2
        rw [hFb_eq_facet.2.2.2.2.1]; exact finrank_vectorSpan_faceSet bS (by decide)
      · change Module.finrank ℝ (vectorSpan ℝ (F_b 5)) = 2
        rw [hFb_eq_facet.2.2.2.2.2]; exact finrank_vectorSpan_faceSet bS (by decide)
  have hFb_inj : ∀ r₁ r₂ : Fin 6, F_b r₁ = F_b r₂ → r₁ = r₂ := by
    intro r₁ r₂ h
    have hI : I_b r₁ = I_b r₂ := (face5_eq_iff hp_irr _ _).mp h
    fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (exfalso; revert hI; decide)
  -- The 5 uncut edges of the Double-Star Unfolding
  let E_ds : Fin 5 → Set E3
    | 0 => face5 p {0, 3}
    | 1 => face5 p {1, 3}
    | 2 => face5 p {0, 1}
    | 3 => face5 p {0, 4}
    | 4 => face5 p {1, 4}
  let U : Set (Set E3) := {E_ds 0, E_ds 1, E_ds 2, E_ds 3, E_ds 4}
  have hU_sub_faces1 : U ⊆ faces P 1 := by
    have hexpose_inter : ∀ (r₁ r₂ : Fin 6) (a b : Fin 5),
        a ≠ b → I_b r₁ ∩ I_b r₂ = {a, b} → face5 p {a, b} ∈ faces P 1 := by
      intro r₁ r₂ a b hab hinter_I
      let l_e : StrongDual ℝ E3 := l_b r₁ + l_b r₂
      let M_e : ℝ := M_b r₁ + M_b r₂
      have hl_eq : ∀ i ∈ ({a, b} : Finset (Fin 5)), l_e (p i) = M_e := by
        intro i hi; rw [← hinter_I] at hi
        rcases Finset.mem_inter.mp hi with ⟨h1, h2⟩
        change l_b r₁ (p i) + l_b r₂ (p i) = M_b r₁ + M_b r₂
        rw [(hl_b_spec r₁).1 i h1, (hl_b_spec r₂).1 i h2]
      have hl_lt : ∀ i, i ∉ ({a, b} : Finset (Fin 5)) → l_e (p i) < M_e := by
        intro i hi; rw [← hinter_I, Finset.mem_inter] at hi
        change l_b r₁ (p i) + l_b r₂ (p i) < M_b r₁ + M_b r₂
        by_cases h1 : i ∈ I_b r₁
        · have h2 : i ∉ I_b r₂ := fun h => hi ⟨h1, h⟩
          linarith [(hl_b_spec r₁).1 i h1, (hl_b_spec r₂).2 i h2]
        · by_cases h2 : i ∈ I_b r₂
          · linarith [(hl_b_spec r₁).2 i h1, (hl_b_spec r₂).1 i h2]
          · linarith [(hl_b_spec r₁).2 i h1, (hl_b_spec r₂).2 i h2]
      have hne_I : ({a, b} : Finset (Fin 5)).Nonempty := ⟨a, by simp⟩
      have hne_E : (face5 p {a, b}).Nonempty := ⟨p a, subset_convexHull ℝ _ ⟨a, by simp, rfl⟩⟩
      exact ⟨isExposed_face5_of_dual p {a, b} hne_I l_e M_e hl_eq hl_lt, hne_E,
        finrank_face5_pair p (fun h => hab (hp_inj h))⟩
    intro E hE
    rcases hE with rfl | rfl | rfl | rfl | rfl
    · exact hexpose_inter 0 1 0 3 (by decide) (by decide)
    · exact hexpose_inter 0 2 1 3 (by decide) (by decide)
    · exact hexpose_inter 0 3 0 1 (by decide) (by decide)
    · exact hexpose_inter 3 4 0 4 (by decide) (by decide)
    · exact hexpose_inter 3 5 1 4 (by decide) (by decide)
  have hinter_mem_U : ∀ r₁ r₂ : Fin 6,
      F_b r₁ ∩ F_b r₂ ∈ U ↔ r₁ ≠ r₂ ∧ doubleStarAdj r₁ r₂ := by
    intro r₁ r₂
    have hinter_eq : F_b r₁ ∩ F_b r₂ = face5 p (I_b r₁ ∩ I_b r₂) :=
      face5_inter_of_duals p (I_b r₁) (I_b r₂) (l_b r₁) (l_b r₂) (M_b r₁) (M_b r₂)
        (hl_b_spec r₁).1 (hl_b_spec r₁).2 (hl_b_spec r₂).1 (hl_b_spec r₂).2
    rw [hinter_eq]
    dsimp only [U, E_ds, doubleStarAdj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, face5_eq_iff hp_irr]
    fin_cases r₁ <;> fin_cases r₂ <;> decide
  -- Step 5: 2D Double-Star vertex placement and barycentric unfolding maps
  let A₀ : E2 := !₂[0, 0]
  let A₁ : E2 := !₂[L, 0]
  have hdA10 : dist A₁ A₀ = dist (p 1) (p 0) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖A₁ - A₀‖ ^ 2 = ‖p 1 - p 0‖ ^ 2 := by
      rw [e2_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [A₀, A₁, hp0, hp1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hlin_bN : ∀ (i₀ i₁ i₂ : Fin 4), i₁ ≠ i₀ → i₂ ≠ i₀ → i₁ ≠ i₂ →
      LinearIndependent ℝ ![bN i₁ - bN i₀, bN i₂ - bN i₀] :=
    fun i₀ i₁ i₂ h10 h20 h12 => linIndep_two_of_basis bN i₀ i₁ i₂ h10 h20 h12
  have hlin_bS : ∀ (i₀ i₁ i₂ : Fin 4), i₁ ≠ i₀ → i₂ ≠ i₀ → i₁ ≠ i₂ →
      LinearIndependent ℝ ![bS i₁ - bS i₀, bS i₂ - bS i₀] :=
    fun i₀ i₁ i₂ h10 h20 h12 => linIndep_two_of_basis bS i₀ i₁ i₂ h10 h20 h12
  let PN : E2 := placePt (p 0) (p 1) (p 3) A₀ A₁ 1
  have hPN_props := placePt_props 1
    (by simpa [hbN0, hbN1, hbN3] using hlin_bN 0 1 3 (by decide) (by decide) (by decide))
    hdA10 (by norm_num)
  have hdPN0 : dist PN A₀ = dist (p 3) (p 0) := hPN_props.1
  have hdPN1 : dist PN A₁ = dist (p 3) (p 1) := hPN_props.2.1
  have hdetPN_pos : 0 < det2 (A₁ - A₀) (PN - A₀) := hPN_props.2.2.1 (by norm_num)
  let PS : E2 := placePt (p 0) (p 1) (p 4) A₀ A₁ (-1)
  have hPS_props := placePt_props (-1)
    (by simpa [hbS0, hbS1, hbS3] using hlin_bS 0 1 3 (by decide) (by decide) (by decide))
    hdA10 (by norm_num)
  have hdPS0 : dist PS A₀ = dist (p 4) (p 0) := hPS_props.1
  have hdPS1 : dist PS A₁ = dist (p 4) (p 1) := hPS_props.2.1
  have hdetPS_neg : det2 (A₁ - A₀) (PS - A₀) < 0 := hPS_props.2.2.2 (by norm_num)
  let CN0 : E2 := placePt (p 0) (p 3) (p 2) A₀ PN 1
  have hCN0_props := placePt_props 1
    (by simpa [hbN0, hbN3, hbN2] using hlin_bN 0 3 2 (by decide) (by decide) (by decide))
    hdPN0 (by norm_num)
  have hdCN0_0 : dist CN0 A₀ = dist (p 2) (p 0) := hCN0_props.1
  have hdCN0_N : dist CN0 PN = dist (p 2) (p 3) := hCN0_props.2.1
  have hdetCN0_pos : 0 < det2 (PN - A₀) (CN0 - A₀) := hCN0_props.2.2.1 (by norm_num)
  let CN1 : E2 := placePt (p 1) (p 3) (p 2) A₁ PN (-1)
  have hCN1_props := placePt_props (-1)
    (by simpa [hbN1, hbN3, hbN2] using hlin_bN 1 3 2 (by decide) (by decide) (by decide))
    hdPN1 (by norm_num)
  have hdCN1_1 : dist CN1 A₁ = dist (p 2) (p 1) := hCN1_props.1
  have hdCN1_N : dist CN1 PN = dist (p 2) (p 3) := hCN1_props.2.1
  have hdetCN1_neg : det2 (PN - A₁) (CN1 - A₁) < 0 := hCN1_props.2.2.2 (by norm_num)
  let CS0 : E2 := placePt (p 0) (p 4) (p 2) A₀ PS (-1)
  have hCS0_props := placePt_props (-1)
    (by simpa [hbS0, hbS3, hbS2] using hlin_bS 0 3 2 (by decide) (by decide) (by decide))
    hdPS0 (by norm_num)
  have hdCS0_0 : dist CS0 A₀ = dist (p 2) (p 0) := hCS0_props.1
  have hdCS0_S : dist CS0 PS = dist (p 2) (p 4) := hCS0_props.2.1
  have hdetCS0_neg : det2 (PS - A₀) (CS0 - A₀) < 0 := hCS0_props.2.2.2 (by norm_num)
  let CS1 : E2 := placePt (p 1) (p 4) (p 2) A₁ PS 1
  have hCS1_props := placePt_props 1
    (by simpa [hbS1, hbS3, hbS2] using hlin_bS 1 3 2 (by decide) (by decide) (by decide))
    hdPS1 (by norm_num)
  have hdCS1_1 : dist CS1 A₁ = dist (p 2) (p 1) := hCS1_props.1
  have hdCS1_S : dist CS1 PS = dist (p 2) (p 4) := hCS1_props.2.1
  have hdetCS1_pos : 0 < det2 (PS - A₁) (CS1 - A₁) := hCS1_props.2.2.1 (by norm_num)
  -- Vertex tables for North (0, 1, 2 via bN) and South (3, 4, 5 via bS)
  let QN : Fin 3 → Fin 4 → E2 := fun k i =>
    match k, i with
    | 0, 0 => A₀ | 0, 1 => A₁ | 0, 2 => 0   | 0, 3 => PN
    | 1, 0 => A₀ | 1, 1 => 0  | 1, 2 => CN0 | 1, 3 => PN
    | 2, 0 => 0  | 2, 1 => A₁ | 2, 2 => CN1 | 2, 3 => PN
  let QS : Fin 3 → Fin 4 → E2 := fun k i =>
    match k, i with
    | 0, 0 => A₀ | 0, 1 => A₁ | 0, 2 => 0   | 0, 3 => PS
    | 1, 0 => A₀ | 1, 1 => 0  | 1, 2 => CS0 | 1, 3 => PS
    | 2, 0 => 0  | 2, 1 => A₁ | 2, 2 => CS1 | 2, 3 => PS
  let φ_idx : Fin 6 → E3 → E2
    | 0 => fun x => ∑ i : Fin 4, bN.coord i x • QN 0 i
    | 1 => fun x => ∑ i : Fin 4, bN.coord i x • QN 1 i
    | 2 => fun x => ∑ i : Fin 4, bN.coord i x • QN 2 i
    | 3 => fun x => ∑ i : Fin 4, bS.coord i x • QS 0 i
    | 4 => fun x => ∑ i : Fin 4, bS.coord i x • QS 1 i
    | 5 => fun x => ∑ i : Fin 4, bS.coord i x • QS 2 i
  let φ : Set E3 → E3 → E2 := fun G x =>
    if G = F_b 0 then φ_idx 0 x
    else if G = F_b 1 then φ_idx 1 x
    else if G = F_b 2 then φ_idx 2 x
    else if G = F_b 3 then φ_idx 3 x
    else if G = F_b 4 then φ_idx 4 x
    else φ_idx 5 x
  have hφ_Fb : ∀ (r : Fin 6) (x : E3), φ (F_b r) x = φ_idx r x := by
    intro r x
    have hne : ∀ a b : Fin 6, a ≠ b → F_b a ≠ F_b b := fun a b h heq => h (hFb_inj a b heq)
    have hfin6 : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
      fun k => by fin_cases k <;> decide
    rcases hfin6 r with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [φ]; rw [if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 1 0 (by decide)), if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 2 0 (by decide)), if_neg (hne 2 1 (by decide)), if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 3 0 (by decide)), if_neg (hne 3 1 (by decide)),
        if_neg (hne 3 2 (by decide)), if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 4 0 (by decide)), if_neg (hne 4 1 (by decide)),
        if_neg (hne 4 2 (by decide)), if_neg (hne 4 3 (by decide)), if_pos rfl]
    · dsimp only [φ]; rw [if_neg (hne 5 0 (by decide)), if_neg (hne 5 1 (by decide)),
        if_neg (hne 5 2 (by decide)), if_neg (hne 5 3 (by decide)), if_neg (hne 5 4 (by decide))]
  refine ⟨U, φ, hU_sub_faces1, ?_, ?_, ?_, ?_⟩
  · -- 1. Dual uncut-edge graph is a tree
    let eFac : Fin 6 ≃ faces P 2 :=
      { toFun := fun r => ⟨F_b r, (hFb_mem_faces2 _).mpr ⟨r, rfl⟩⟩
        invFun := fun G => Classical.choose ((hFb_mem_faces2 G.1).mp G.2)
        left_inv := fun r =>
          (hFb_inj _ _ (Classical.choose_spec ((hFb_mem_faces2 (F_b r)).mp
            ((hFb_mem_faces2 (F_b r)).mpr ⟨r, rfl⟩)))).symm
        right_inv := fun G =>
          Subtype.ext (Classical.choose_spec ((hFb_mem_faces2 G.1).mp G.2)).symm }
    let iso : doubleStarGraph6 ≃g
        SimpleGraph.fromRel (fun G₁ G₂ : faces P 2 => (G₁ : Set E3) ∩ G₂ ∈ U) :=
      { toEquiv := eFac
        map_rel_iff' := by
          intro r₁ r₂
          rw [SimpleGraph.fromRel_adj, doubleStarGraph6_adj, eFac.injective.ne_iff]
          change (r₁ ≠ r₂ ∧ (F_b r₁ ∩ F_b r₂ ∈ U ∨ F_b r₂ ∩ F_b r₁ ∈ U)) ↔ _
          rw [hinter_mem_U r₁ r₂, hinter_mem_U r₂ r₁]
          constructor
          · rintro ⟨hne, ⟨_, h⟩ | ⟨_, h⟩⟩
            · exact ⟨hne, h⟩
            · exact ⟨hne, (doubleStarAdj_symm r₂ r₁).mp h⟩
          · rintro ⟨hne, h⟩
            exact ⟨hne, Or.inl ⟨hne, h⟩⟩ }
    exact iso.isTree_iff.mp doubleStarGraph6_isTree
  · -- 2. Isometry on each of the 6 facets
    intro G hG x hx y hy
    obtain ⟨r, rfl⟩ := (hFb_mem_faces2 G).mp hG
    rw [hφ_Fb r x, hφ_Fb r y]
    have hfin4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := fun i => by fin_cases i <;> decide
    fin_cases r
    · rw [hFb_eq_facet.1] at hx hy
      have hcx := ((mem_faceSet_iff bN (Finset.univ.erase 2) x).mp hx).2 2 (Finset.notMem_erase 2 _)
      have hcy := ((mem_faceSet_iff bN (Finset.univ.erase 2) y).mp hy).2 2 (Finset.notMem_erase 2 _)
      exact barycentric_triangle_isometry bN 0 1 3 2
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (QN 0) (by simpa [QN, hbN0, hbN1] using hdA10)
        (by simpa [QN, hbN0, hbN3] using hdPN0) (by simpa [QN, hbN1, hbN3] using hdPN1) hcx hcy
    · rw [hFb_eq_facet.2.1] at hx hy
      have hcx := ((mem_faceSet_iff bN (Finset.univ.erase 1) x).mp hx).2 1 (Finset.notMem_erase 1 _)
      have hcy := ((mem_faceSet_iff bN (Finset.univ.erase 1) y).mp hy).2 1 (Finset.notMem_erase 1 _)
      exact barycentric_triangle_isometry bN 0 3 2 1
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (QN 1) (by simpa [QN, hbN0, hbN3] using hdPN0)
        (by simpa [QN, hbN0, hbN2] using hdCN0_0) (by simpa [QN, hbN3, hbN2] using hdCN0_N) hcx hcy
    · rw [hFb_eq_facet.2.2.1] at hx hy
      have hcx := ((mem_faceSet_iff bN (Finset.univ.erase 0) x).mp hx).2 0 (Finset.notMem_erase 0 _)
      have hcy := ((mem_faceSet_iff bN (Finset.univ.erase 0) y).mp hy).2 0 (Finset.notMem_erase 0 _)
      exact barycentric_triangle_isometry bN 1 3 2 0
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (QN 2) (by simpa [QN, hbN1, hbN3] using hdPN1)
        (by simpa [QN, hbN1, hbN2] using hdCN1_1) (by simpa [QN, hbN3, hbN2] using hdCN1_N) hcx hcy
    · rw [hFb_eq_facet.2.2.2.1] at hx hy
      have hcx := ((mem_faceSet_iff bS (Finset.univ.erase 2) x).mp hx).2 2 (Finset.notMem_erase 2 _)
      have hcy := ((mem_faceSet_iff bS (Finset.univ.erase 2) y).mp hy).2 2 (Finset.notMem_erase 2 _)
      exact barycentric_triangle_isometry bS 0 1 3 2
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (QS 0) (by simpa [QS, hbS0, hbS1] using hdA10)
        (by simpa [QS, hbS0, hbS3] using hdPS0) (by simpa [QS, hbS1, hbS3] using hdPS1) hcx hcy
    · rw [hFb_eq_facet.2.2.2.2.1] at hx hy
      have hcx := ((mem_faceSet_iff bS (Finset.univ.erase 1) x).mp hx).2 1 (Finset.notMem_erase 1 _)
      have hcy := ((mem_faceSet_iff bS (Finset.univ.erase 1) y).mp hy).2 1 (Finset.notMem_erase 1 _)
      exact barycentric_triangle_isometry bS 0 3 2 1
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (QS 1) (by simpa [QS, hbS0, hbS3] using hdPS0)
        (by simpa [QS, hbS0, hbS2] using hdCS0_0) (by simpa [QS, hbS3, hbS2] using hdCS0_S) hcx hcy
    · rw [hFb_eq_facet.2.2.2.2.2] at hx hy
      have hcx := ((mem_faceSet_iff bS (Finset.univ.erase 0) x).mp hx).2 0 (Finset.notMem_erase 0 _)
      have hcy := ((mem_faceSet_iff bS (Finset.univ.erase 0) y).mp hy).2 0 (Finset.notMem_erase 0 _)
      exact barycentric_triangle_isometry bS 1 3 2 0
        (fun i => by rcases hfin4 i with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (QS 2) (by simpa [QS, hbS1, hbS3] using hdPS1)
        (by simpa [QS, hbS1, hbS2] using hdCS1_1) (by simpa [QS, hbS3, hbS2] using hdCS1_S) hcx hcy
  · -- 3. Gluing along the 5 uncut edges
    intro G₁ hG₁ G₂ hG₂ hU12 x hx
    obtain ⟨r₁, rfl⟩ := (hFb_mem_faces2 G₁).mp hG₁
    obtain ⟨r₂, rfl⟩ := (hFb_mem_faces2 G₂).mp hG₂
    rw [hφ_Fb r₁ x, hφ_Fb r₂ x]
    have hadj := (hinter_mem_U r₁ r₂).mp hU12
    -- Helper on equatorial edge F_b 0 ∩ F_b 3 = face5 p {0, 1}
    have heq_03 : x ∈ F_b 0 ∩ F_b 3 → φ_idx 0 x = φ_idx 3 x := by
      intro hx03
      have hinter03 : F_b 0 ∩ F_b 3 = face5 p {0, 1} := by
        rw [face5_inter_of_duals p (I_b 0) (I_b 3) (l_b 0) (l_b 3) (M_b 0) (M_b 3)
          (hl_b_spec 0).1 (hl_b_spec 0).2 (hl_b_spec 3).1 (hl_b_spec 3).2]
        rfl
      rw [hinter03] at hx03
      obtain ⟨c, _, hc_z, hc_s, hcomb⟩ := (mem_face5_iff p {0, 1} x).mp hx03
      have hc2 : c 2 = 0 := hc_z 2 (by decide)
      have hc3 : c 3 = 0 := hc_z 3 (by decide)
      have hc4 : c 4 = 0 := hc_z 4 (by decide)
      rw [Fin.sum_univ_five, hc2, hc3, hc4, add_zero, add_zero, add_zero] at hc_s
      rw [Fin.sum_univ_five, hc2, hc3, hc4, zero_smul, zero_smul, zero_smul,
          add_zero, add_zero, add_zero] at hcomb
      have hcoord_eq : ∀ (tb : AffineBasis (Fin 4) ℝ E3),
          tb 0 = p 0 → tb 1 = p 1 →
          tb.coord 0 x = c 0 ∧ tb.coord 1 x = c 1 ∧ tb.coord 2 x = 0 ∧ tb.coord 3 x = 0 := by
        intro tb ht0 ht1
        rw [← hcomb, ← ht0, ← ht1]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [affineMap_convex_comb (tb.coord 0) _ _ _ _ hc_s,
              tb.coord_apply_eq, tb.coord_apply_ne (by decide)]; ring
        · rw [affineMap_convex_comb (tb.coord 1) _ _ _ _ hc_s,
              tb.coord_apply_ne (by decide), tb.coord_apply_eq]; ring
        · rw [affineMap_convex_comb (tb.coord 2) _ _ _ _ hc_s,
              tb.coord_apply_ne (by decide), tb.coord_apply_ne (by decide)]; ring
        · rw [affineMap_convex_comb (tb.coord 3) _ _ _ _ hc_s,
              tb.coord_apply_ne (by decide), tb.coord_apply_ne (by decide)]; ring
      have hcN := hcoord_eq bN hbN0 hbN1
      have hcS := hcoord_eq bS hbS0 hbS1
      dsimp only [φ_idx]
      rw [Fin.sum_univ_four, Fin.sum_univ_four,
          hcN.1, hcN.2.1, hcN.2.2.1, hcN.2.2.2,
          hcS.1, hcS.2.1, hcS.2.2.1, hcS.2.2.2]
      dsimp only [QN, QS]
      simp only [zero_smul]
    have hN_zero : ∀ (k : Fin 4) (y : E3), y ∈ facet bN k → bN.coord k y = 0 :=
      fun k y hy => ((mem_faceSet_iff bN (Finset.univ.erase k) y).mp hy).2 k (Finset.notMem_erase k _)
    have hS_zero : ∀ (k : Fin 4) (y : E3), y ∈ facet bS k → bS.coord k y = 0 :=
      fun k y hy => ((mem_faceSet_iff bS (Finset.univ.erase k) y).mp hy).2 k (Finset.notMem_erase k _)
    fin_cases r₁ <;> fin_cases r₂
    all_goals first
      | (exfalso; revert hadj; decide)
      | exact heq_03 hx
      | exact (heq_03 ⟨hx.2, hx.1⟩).symm
      | (have h1 := hN_zero 2 x (hFb_eq_facet.1 ▸ hx.1);
         have h2 := hN_zero 1 x (hFb_eq_facet.2.1 ▸ hx.2);
         dsimp only [φ_idx, QN]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, add_zero])
      | (have h1 := hN_zero 1 x (hFb_eq_facet.2.1 ▸ hx.1);
         have h2 := hN_zero 2 x (hFb_eq_facet.1 ▸ hx.2);
         dsimp only [φ_idx, QN]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, add_zero])
      | (have h1 := hN_zero 2 x (hFb_eq_facet.1 ▸ hx.1);
         have h2 := hN_zero 0 x (hFb_eq_facet.2.2.1 ▸ hx.2);
         dsimp only [φ_idx, QN]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, zero_add, add_zero])
      | (have h1 := hN_zero 0 x (hFb_eq_facet.2.2.1 ▸ hx.1);
         have h2 := hN_zero 2 x (hFb_eq_facet.1 ▸ hx.2);
         dsimp only [φ_idx, QN]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, zero_add, add_zero])
      | (have h1 := hS_zero 2 x (hFb_eq_facet.2.2.2.1 ▸ hx.1);
         have h2 := hS_zero 1 x (hFb_eq_facet.2.2.2.2.1 ▸ hx.2);
         dsimp only [φ_idx, QS]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, add_zero])
      | (have h1 := hS_zero 1 x (hFb_eq_facet.2.2.2.2.1 ▸ hx.1);
         have h2 := hS_zero 2 x (hFb_eq_facet.2.2.2.1 ▸ hx.2);
         dsimp only [φ_idx, QS]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, add_zero])
      | (have h1 := hS_zero 2 x (hFb_eq_facet.2.2.2.1 ▸ hx.1);
         have h2 := hS_zero 0 x (hFb_eq_facet.2.2.2.2.2 ▸ hx.2);
         dsimp only [φ_idx, QS]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, zero_add, add_zero])
      | (have h1 := hS_zero 0 x (hFb_eq_facet.2.2.2.2.2 ▸ hx.1);
         have h2 := hS_zero 2 x (hFb_eq_facet.2.2.2.1 ▸ hx.2);
         dsimp only [φ_idx, QS]; rw [Fin.sum_univ_four, Fin.sum_univ_four, h1, h2];
         simp only [zero_smul, zero_add, add_zero])
  · -- 4. Non-overlap of all 15 pairs of unfolded facets
    -- First establish the 4 single-hinge and 4 degree-4 vertex distance/angle inequalities!
    have hdetPN_01 : det2 (PN - A₀) (A₁ - A₀) < 0 := by
      rw [det2_antisymm]; exact neg_lt_zero.mpr hdetPN_pos
    have hdetPN_10 : 0 < det2 (PN - A₁) (A₀ - A₁) := by
      have : det2 (PN - A₁) (A₀ - A₁) = det2 (A₁ - A₀) (PN - A₀) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [this]; exact hdetPN_pos
    have hdetPS_01 : 0 < det2 (PS - A₀) (A₁ - A₀) := by
      rw [det2_antisymm]; exact neg_pos.mpr hdetPS_neg
    have hdetPS_10 : det2 (PS - A₁) (A₀ - A₁) < 0 := by
      have : det2 (PS - A₁) (A₀ - A₁) = det2 (A₁ - A₀) (PS - A₀) := by
        simp only [det2, PiLp.sub_apply]; ring
      rw [this]; exact hdetPS_neg
    have hdet_A01_PS0 : 0 < det2 (A₀ - A₁) (PS - A₁) := by
      rw [det2_antisymm]; exact neg_pos.mpr hdetPS_10
    have hdet_A01_PN0 : det2 (A₀ - A₁) (PN - A₁) < 0 := by
      rw [det2_antisymm]; exact neg_lt_zero.mpr hdetPN_10
    -- 4 single-hinge strict distance expansions
    have hhinge_A1_CN0 : ‖p 2 - p 1‖ < ‖CN0 - A₁‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hinge_dist_strict
        (by simpa [hbN0, hbN3, hbN1, hbN2] using
          linIndep_three_of_basis bN 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdPN0 hdA10 (by rw [dist_comm A₁ PN, dist_comm (p 1) (p 3)]; exact hdPN1)
        hdCN0_0 hdCN0_N (mul_neg_of_neg_of_pos hdetPN_01 hdetCN0_pos)
    have hhinge_A0_CN1 : ‖p 2 - p 0‖ < ‖CN1 - A₀‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hinge_dist_strict
        (by simpa [hbN1, hbN3, hbN0, hbN2] using
          linIndep_three_of_basis bN 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdPN1 (by rw [dist_comm A₀ A₁, dist_comm (p 0) (p 1)]; exact hdA10)
        (by rw [dist_comm A₀ PN, dist_comm (p 0) (p 3)]; exact hdPN0)
        hdCN1_1 hdCN1_N (mul_neg_of_pos_of_neg hdetPN_10 hdetCN1_neg)
    have hhinge_A1_CS0 : ‖p 2 - p 1‖ < ‖CS0 - A₁‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hinge_dist_strict
        (by simpa [hbS0, hbS3, hbS1, hbS2] using
          linIndep_three_of_basis bS 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdPS0 hdA10 (by rw [dist_comm A₁ PS, dist_comm (p 1) (p 4)]; exact hdPS1)
        hdCS0_0 hdCS0_S (mul_neg_of_pos_of_neg hdetPS_01 hdetCS0_neg)
    have hhinge_A0_CS1 : ‖p 2 - p 0‖ < ‖CS1 - A₀‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact hinge_dist_strict
        (by simpa [hbS1, hbS3, hbS0, hbS2] using
          linIndep_three_of_basis bS 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        hdPS1 (by rw [dist_comm A₀ A₁, dist_comm (p 0) (p 1)]; exact hdA10)
        (by rw [dist_comm A₀ PS, dist_comm (p 0) (p 4)]; exact hdPS0)
        hdCS1_1 hdCS1_S (mul_neg_of_neg_of_pos hdetPS_10 hdetCS1_pos)
    -- Radon equations shifted to p 0 and p 1
    have hrad_at_p0 :
        β₃ • (p 3 - p 0) + β₄ • (p 4 - p 0) = α₁ • (p 1 - p 0) + α₂ • (p 2 - p 0) := by
      calc β₃ • (p 3 - p 0) + β₄ • (p 4 - p 0)
          = (β₃ • p 3 + β₄ • p 4) - (β₃ + β₄) • p 0 := by simp only [smul_sub, add_smul]; abel
        _ = (α₀ • p 0 + α₁ • p 1 + α₂ • p 2) - (α₀ + α₁ + α₂) • p 0 := by
              rw [← hrad_p, hβ_sum, hα_sum]
        _ = α₁ • (p 1 - p 0) + α₂ • (p 2 - p 0) := by simp only [smul_sub, add_smul]; abel
    have hrad_at_p1 :
        β₃ • (p 3 - p 1) + β₄ • (p 4 - p 1) = α₀ • (p 0 - p 1) + α₂ • (p 2 - p 1) := by
      calc β₃ • (p 3 - p 1) + β₄ • (p 4 - p 1)
          = (β₃ • p 3 + β₄ • p 4) - (β₃ + β₄) • p 1 := by simp only [smul_sub, add_smul]; abel
        _ = (α₀ • p 0 + α₁ • p 1 + α₂ • p 2) - (α₀ + α₁ + α₂) • p 1 := by
              rw [← hrad_p, hβ_sum, hα_sum]
        _ = α₀ • (p 0 - p 1) + α₂ • (p 2 - p 1) := by simp only [smul_sub, add_smul]; abel
    -- Helper deriving ⟪P - Q₀, Q - Q₀⟫ = ⟪u, v⟫ from dists
    have hdot_of_dists : ∀ {Q₀ P Q : E2} {q₀ q₁ q₂ : E3},
        dist P Q₀ = dist q₁ q₀ → dist Q Q₀ = dist q₂ q₀ → dist Q P = dist q₂ q₁ →
        ⟪P - Q₀, Q - Q₀⟫ = ⟪q₁ - q₀, q₂ - q₀⟫ := by
      intro Q₀ P Q q₀ q₁ q₂ h1 h2 h3
      refine pair_inner_from_dists (by simpa [dist_eq_norm] using h1)
        (by simpa [dist_eq_norm] using h2) ?_
      have hs1 : (Q - Q₀) - (P - Q₀) = Q - P := by abel
      have hs2 : (q₂ - q₀) - (q₁ - q₀) = q₂ - q₁ := by abel
      rw [hs1, hs2]; simpa [dist_eq_norm] using h3
    -- 4 degree-4 convex vertex calls:
    -- (a) at p 0 for CN0 vs PS / S_2
    have hdeg4_CN0 := deg4_convex_unfold_props hlin_N hα₁ hα₂ hβ₃ hβ₄ hrad_at_p0
      (by simpa [dist_eq_norm] using hdA10)
      (by simpa [dist_eq_norm] using hdPN0)
      (by simpa [dist_eq_norm] using hdPS0)
      (by simpa [dist_eq_norm] using hdCN0_0)
      (hdot_of_dists hdA10 hdPN0 hdPN1)
      (hdot_of_dists hdA10 hdPS0 hdPS1)
      (hdot_of_dists hdPN0 hdCN0_0 hdCN0_N)
      hdetPN_pos hdetPS_neg hdetCN0_pos
    -- (b) at p 0 (flipped) for CS0 vs PN / N_2
    have hdeg4_CS0 := deg4_convex_unfold_props hlin_S hα₁ hα₂ hβ₄ hβ₃
      (by rw [add_comm (β₄ • _)]; exact hrad_at_p0)
      (by rw [flipY_norm]; simpa [dist_eq_norm] using hdA10)
      (by rw [flipY_norm]; simpa [dist_eq_norm] using hdPS0)
      (by rw [flipY_norm]; simpa [dist_eq_norm] using hdPN0)
      (by rw [flipY_norm]; simpa [dist_eq_norm] using hdCS0_0)
      (by rw [flipY_inner]; exact hdot_of_dists hdA10 hdPS0 hdPS1)
      (by rw [flipY_inner]; exact hdot_of_dists hdA10 hdPN0 hdPN1)
      (by rw [flipY_inner]; exact hdot_of_dists hdPS0 hdCS0_0 hdCS0_S)
      (by rw [flipY_det2]; exact neg_pos.mpr hdetPS_neg)
      (by rw [flipY_det2]; exact neg_lt_zero.mpr hdetPN_pos)
      (by rw [flipY_det2]; exact neg_pos.mpr hdetCS0_neg)
    -- (c) at p 1 for CS1 vs PN / N_2
    have hlin_S_at1 : LinearIndependent ℝ ![p 0 - p 1, p 2 - p 1, p 4 - p 1] := by
      simpa [hbS1, hbS0, hbS2, hbS3] using
        linIndep_three_of_basis bS 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hlin_N_at1 : LinearIndependent ℝ ![p 0 - p 1, p 2 - p 1, p 3 - p 1] := by
      simpa [hbN1, hbN0, hbN2, hbN3] using
        linIndep_three_of_basis bN 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hdeg4_CS1 := deg4_convex_unfold_props hlin_S_at1 hα₀ hα₂ hβ₄ hβ₃
      (by rw [add_comm (β₄ • _)]; exact hrad_at_p1)
      (by rw [← dist_eq_norm, ← dist_eq_norm, dist_comm A₀ A₁, dist_comm (p 0) (p 1)]; exact hdA10)
      (by simpa [dist_eq_norm] using hdPS1)
      (by simpa [dist_eq_norm] using hdPN1)
      (by simpa [dist_eq_norm] using hdCS1_1)
      (hdot_of_dists (by rw [dist_comm A₀, dist_comm (p 0)]; exact hdA10) hdPS1 hdPS0)
      (hdot_of_dists (by rw [dist_comm A₀, dist_comm (p 0)]; exact hdA10) hdPN1 hdPN0)
      (hdot_of_dists hdPS1 hdCS1_1 hdCS1_S)
      hdet_A01_PS0 hdet_A01_PN0 hdetCS1_pos
    -- (d) at p 1 (flipped) for CN1 vs PS / S_2
    have hdeg4_CN1 := deg4_convex_unfold_props hlin_N_at1 hα₀ hα₂ hβ₃ hβ₄ hrad_at_p1
      (by rw [flipY_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm A₀ A₁, dist_comm (p 0) (p 1)]; exact hdA10)
      (by rw [flipY_norm]; simpa [dist_eq_norm] using hdPN1)
      (by rw [flipY_norm]; simpa [dist_eq_norm] using hdPS1)
      (by rw [flipY_norm]; simpa [dist_eq_norm] using hdCN1_1)
      (by rw [flipY_inner]; exact hdot_of_dists (by rw [dist_comm A₀, dist_comm (p 0)]; exact hdA10) hdPN1 hdPN0)
      (by rw [flipY_inner]; exact hdot_of_dists (by rw [dist_comm A₀, dist_comm (p 0)]; exact hdA10) hdPS1 hdPS0)
      (by rw [flipY_inner]; exact hdot_of_dists hdPN1 hdCN1_1 hdCN1_N)
      (by rw [flipY_det2]; exact neg_pos.mpr hdet_A01_PN0)
      (by rw [flipY_det2]; exact neg_lt_zero.mpr hdet_A01_PS0)
      (by rw [flipY_det2]; exact neg_pos.mpr hdetCN1_neg)
    -- Clean 2D cross-distance strict inequalities extracted from the 4 calls
    have hdist_PS_CN0 : ‖p 4 - p 2‖ < ‖PS - CN0‖ := by
      have h := hdeg4_CN0.1
      have hs1 : (p 4 - p 0) - (p 2 - p 0) = p 4 - p 2 := by abel
      have hs2 : (PS - A₀) - (CN0 - A₀) = PS - CN0 := by abel
      rwa [hs1, hs2] at h
    have hdist_PN_CS0 : ‖p 3 - p 2‖ < ‖PN - CS0‖ := by
      have h := hdeg4_CS0.1
      have hs1 : (p 3 - p 0) - (p 2 - p 0) = p 3 - p 2 := by abel
      have hs2 : flipY (PN - A₀) - flipY (CS0 - A₀) = flipY (PN - CS0) := by
        rw [← flipY_sub]; congr 1; abel
      rwa [hs1, hs2, flipY_norm] at h
    have hdist_PN_CS1 : ‖p 3 - p 2‖ < ‖PN - CS1‖ := by
      have h := hdeg4_CS1.1
      have hs1 : (p 3 - p 1) - (p 2 - p 1) = p 3 - p 2 := by abel
      have hs2 : (PN - A₁) - (CS1 - A₁) = PN - CS1 := by abel
      rwa [hs1, hs2] at h
    have hdist_PS_CN1 : ‖p 4 - p 2‖ < ‖PS - CN1‖ := by
      have h := hdeg4_CN1.1
      have hs1 : (p 4 - p 1) - (p 2 - p 1) = p 4 - p 2 := by abel
      have hs2 : flipY (PS - A₁) - flipY (CN1 - A₁) = flipY (PS - CN1) := by
        rw [← flipY_sub]; congr 1; abel
      rwa [hs1, hs2, flipY_norm] at h
    -- Uniform Voronoi table for the 4 outer wing facets:
    -- idx 0 -> r=1 (A₀, PN, CN0); idx 1 -> r=2 (A₁, PN, CN1);
    -- idx 2 -> r=4 (A₀, PS, CS0); idx 3 -> r=5 (A₁, PS, CS1)
    let wU₀ : Fin 4 → E2 | 0 => A₀ | 1 => A₁ | 2 => A₀ | 3 => A₁
    let wU₁ : Fin 4 → E2 | 0 => PN | 1 => PN | 2 => PS | 3 => PS
    let wC  : Fin 4 → E2 | 0 => CN0 | 1 => CN1 | 2 => CS0 | 3 => CS1
    have hw_vor_U₀ : ∀ i j : Fin 4, ‖wU₀ i - wC i‖ ≤ ‖wU₀ i - wC j‖ := by
      have hn0_CN0 : ‖A₀ - CN0‖ = ‖p 2 - p 0‖ := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hdCN0_0
      have hn0_CS0 : ‖A₀ - CS0‖ = ‖p 2 - p 0‖ := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hdCS0_0
      have hn1_CN1 : ‖A₁ - CN1‖ = ‖p 2 - p 1‖ := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hdCN1_1
      have hn1_CS1 : ‖A₁ - CS1‖ = ‖p 2 - p 1‖ := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hdCS1_1
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp only [wU₀, wC]
      all_goals first
        | exact le_rfl
        | (rw [hn0_CN0, hn0_CS0])
        | (rw [hn0_CN0, norm_sub_rev A₀]; exact le_of_lt hhinge_A0_CN1)
        | (rw [hn0_CN0, norm_sub_rev A₀]; exact le_of_lt hhinge_A0_CS1)
        | (rw [hn0_CS0, norm_sub_rev A₀]; exact le_of_lt hhinge_A0_CN1)
        | (rw [hn0_CS0, norm_sub_rev A₀]; exact le_of_lt hhinge_A0_CS1)
        | (rw [hn1_CN1, hn1_CS1])
        | (rw [hn1_CN1, norm_sub_rev A₁]; exact le_of_lt hhinge_A1_CN0)
        | (rw [hn1_CN1, norm_sub_rev A₁]; exact le_of_lt hhinge_A1_CS0)
        | (rw [hn1_CS1, norm_sub_rev A₁]; exact le_of_lt hhinge_A1_CN0)
        | (rw [hn1_CS1, norm_sub_rev A₁]; exact le_of_lt hhinge_A1_CS0)
    have hw_vor_U₁ : ∀ i j : Fin 4, ‖wU₁ i - wC i‖ ≤ ‖wU₁ i - wC j‖ := by
      have hnN_CN0 : ‖PN - CN0‖ = ‖p 3 - p 2‖ := by
        rw [norm_sub_rev, norm_sub_rev (p 3)]; simpa [dist_eq_norm] using hdCN0_N
      have hnN_CN1 : ‖PN - CN1‖ = ‖p 3 - p 2‖ := by
        rw [norm_sub_rev, norm_sub_rev (p 3)]; simpa [dist_eq_norm] using hdCN1_N
      have hnS_CS0 : ‖PS - CS0‖ = ‖p 4 - p 2‖ := by
        rw [norm_sub_rev, norm_sub_rev (p 4)]; simpa [dist_eq_norm] using hdCS0_S
      have hnS_CS1 : ‖PS - CS1‖ = ‖p 4 - p 2‖ := by
        rw [norm_sub_rev, norm_sub_rev (p 4)]; simpa [dist_eq_norm] using hdCS1_S
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp only [wU₁, wC]
      all_goals first
        | exact le_rfl
        | (rw [hnN_CN0, hnN_CN1])
        | (rw [hnN_CN0]; exact le_of_lt hdist_PN_CS0)
        | (rw [hnN_CN0]; exact le_of_lt hdist_PN_CS1)
        | (rw [hnN_CN1]; exact le_of_lt hdist_PN_CS0)
        | (rw [hnN_CN1]; exact le_of_lt hdist_PN_CS1)
        | (rw [hnS_CS0, hnS_CS1])
        | (rw [hnS_CS0]; exact le_of_lt hdist_PS_CN0)
        | (rw [hnS_CS0]; exact le_of_lt hdist_PS_CN1)
        | (rw [hnS_CS1]; exact le_of_lt hdist_PS_CN0)
        | (rw [hnS_CS1]; exact le_of_lt hdist_PS_CN1)
    have hwC_inj : ∀ i j : Fin 4, i ≠ j → wC i ≠ wC j := by
      have hn0_CN0 : ‖A₀ - CN0‖ = ‖p 2 - p 0‖ := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hdCN0_0
      have hn0_CS0 : ‖A₀ - CS0‖ = ‖p 2 - p 0‖ := by rw [norm_sub_rev]; simpa [dist_eq_norm] using hdCS0_0
      have hnN_CN0 : ‖PN - CN0‖ = ‖p 3 - p 2‖ := by
        rw [norm_sub_rev, norm_sub_rev (p 3)]; simpa [dist_eq_norm] using hdCN0_N
      have hnN_CN1 : ‖PN - CN1‖ = ‖p 3 - p 2‖ := by
        rw [norm_sub_rev, norm_sub_rev (p 3)]; simpa [dist_eq_norm] using hdCN1_N
      intro i j hij heq
      fin_cases i <;> fin_cases j <;>
        dsimp only [wC] at heq
      · exact hij rfl
      · have := hhinge_A0_CN1; rw [← heq, norm_sub_rev CN0, hn0_CN0] at this; exact lt_irrefl _ this
      · have := hdist_PN_CS0; rw [← heq, hnN_CN0] at this; exact lt_irrefl _ this
      · have := hdist_PN_CS1; rw [← heq, hnN_CN0] at this; exact lt_irrefl _ this
      · have := hhinge_A0_CN1; rw [heq, norm_sub_rev CN0, hn0_CN0] at this; exact lt_irrefl _ this
      · exact hij rfl
      · have := hdist_PN_CS0; rw [← heq, hnN_CN1] at this; exact lt_irrefl _ this
      · have := hdist_PN_CS1; rw [← heq, hnN_CN1] at this; exact lt_irrefl _ this
      · have := hdist_PN_CS0; rw [heq, hnN_CN0] at this; exact lt_irrefl _ this
      · have := hdist_PN_CS0; rw [heq, hnN_CN1] at this; exact lt_irrefl _ this
      · exact hij rfl
      · have := hhinge_A0_CS1; rw [← heq, norm_sub_rev CS0, hn0_CS0] at this; exact lt_irrefl _ this
      · have := hdist_PN_CS1; rw [heq, hnN_CN0] at this; exact lt_irrefl _ this
      · have := hdist_PN_CS1; rw [heq, hnN_CN1] at this; exact lt_irrefl _ this
      · have := hhinge_A0_CS1; rw [heq, norm_sub_rev CS0, hn0_CS0] at this; exact lt_irrefl _ this
      · exact hij rfl
    have hwing_disj : ∀ (i j : Fin 4), i ≠ j →
        ∀ {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ},
        0 < a₀ → 0 < a₁ → 0 < a₂ → a₀ + a₁ + a₂ = 1 →
        0 < b₀ → 0 < b₁ → 0 < b₂ → b₀ + b₁ + b₂ = 1 →
        a₀ • wU₀ i + a₁ • wU₁ i + a₂ • wC i ≠ b₀ • wU₀ j + b₁ • wU₁ j + b₂ • wC j := by
      intro i j hij a₀ a₁ a₂ b₀ b₁ b₂ ha₀ ha₁ ha₂ has hb₀ hb₁ hb₂ hbs
      exact voronoi_triangles_disjoint (hwC_inj i j hij)
        (hw_vor_U₀ i j) (hw_vor_U₁ i j) (hw_vor_U₀ j i) (hw_vor_U₁ j i)
        ha₀ ha₁ ha₂ has hb₀ hb₁ hb₂ hbs
    -- Helper rewriting a 3-point barycentric combination around the first point
    have haff3 : ∀ {a₀ a₁ a₂ : ℝ}, a₀ + a₁ + a₂ = 1 → ∀ (P₀ P₁ P₂ : E2),
        a₀ • P₀ + a₁ • P₁ + a₂ • P₂ = P₀ + a₁ • (P₁ - P₀) + a₂ • (P₂ - P₀) := by
      intro a₀ a₁ a₂ h1 P₀ P₁ P₂
      have ha₀ : a₀ = 1 - a₁ - a₂ := by linarith
      rw [ha₀, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]; abel
    -- Symmetrize Pairwise Disjointness on (r₁, r₂)
    suffices hpair : ∀ (r₁ r₂ : Fin 6), r₁ < r₂ →
        ∀ x ∈ intrinsicInterior ℝ (F_b r₁), ∀ y ∈ intrinsicInterior ℝ (F_b r₂),
          φ_idx r₁ x ≠ φ_idx r₂ y by
      intro G₁ hG₁ G₂ hG₂ hne_G
      obtain ⟨r₁, rfl⟩ := (hFb_mem_faces2 G₁).mp hG₁
      obtain ⟨r₂, rfl⟩ := (hFb_mem_faces2 G₂).mp hG₂
      have hr12 : r₁ ≠ r₂ := fun h => hne_G (congrArg F_b h)
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq_rev⟩
      have heq_img : φ_idx r₁ x = φ_idx r₂ y := by
        have h := heq_rev.symm; rwa [hφ_Fb r₁ x, hφ_Fb r₂ y] at h
      rcases lt_or_gt_of_ne hr12 with hlt | hgt
      · exact hpair r₁ r₂ hlt x hx y hy heq_img
      · exact hpair r₂ r₁ hgt y hy x hx heq_img.symm
    -- Now prove only the 15 ordered pairs r₁ < r₂!
    intro r₁ r₂ hlt x hx y hy heq_img
    -- Extract barycentric expansion for each of r = 0..5
    have hexp0 : ∀ z ∈ intrinsicInterior ℝ (F_b 0),
        ∃ c₀ c₁ c₃ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₃ ∧ c₀ + c₁ + c₃ = 1 ∧
          φ_idx 0 z = c₀ • A₀ + c₁ • A₁ + c₃ • PN := by
      intro z hz; rw [hFb_eq_facet.1] at hz
      have hi := intrinsicInterior_facet_subset bN 2 hz
      have hs := bN.sum_coord_apply_eq_one z; rw [Fin.sum_univ_four] at hs
      have hz2 : bN.coord 2 z = 0 := hi.1
      refine ⟨bN.coord 0 z, bN.coord 1 z, bN.coord 3 z,
        hi.2 0 (by decide), hi.2 1 (by decide), hi.2 3 (by decide), by linarith, ?_⟩
      dsimp only [φ_idx, QN]; rw [Fin.sum_univ_four, hz2]; simp
    have hexp1 : ∀ z ∈ intrinsicInterior ℝ (F_b 1),
        ∃ c₀ c₃ c₂ : ℝ, 0 < c₀ ∧ 0 < c₃ ∧ 0 < c₂ ∧ c₀ + c₃ + c₂ = 1 ∧
          φ_idx 1 z = c₀ • A₀ + c₃ • PN + c₂ • CN0 := by
      intro z hz; rw [hFb_eq_facet.2.1] at hz
      have hi := intrinsicInterior_facet_subset bN 1 hz
      have hs := bN.sum_coord_apply_eq_one z; rw [Fin.sum_univ_four] at hs
      have hz1 : bN.coord 1 z = 0 := hi.1
      refine ⟨bN.coord 0 z, bN.coord 3 z, bN.coord 2 z,
        hi.2 0 (by decide), hi.2 3 (by decide), hi.2 2 (by decide), by linarith, ?_⟩
      dsimp only [φ_idx, QN]; rw [Fin.sum_univ_four, hz1]; simp; abel
    have hexp2 : ∀ z ∈ intrinsicInterior ℝ (F_b 2),
        ∃ c₁ c₃ c₂ : ℝ, 0 < c₁ ∧ 0 < c₃ ∧ 0 < c₂ ∧ c₁ + c₃ + c₂ = 1 ∧
          φ_idx 2 z = c₁ • A₁ + c₃ • PN + c₂ • CN1 := by
      intro z hz; rw [hFb_eq_facet.2.2.1] at hz
      have hi := intrinsicInterior_facet_subset bN 0 hz
      have hs := bN.sum_coord_apply_eq_one z; rw [Fin.sum_univ_four] at hs
      have hz0 : bN.coord 0 z = 0 := hi.1
      refine ⟨bN.coord 1 z, bN.coord 3 z, bN.coord 2 z,
        hi.2 1 (by decide), hi.2 3 (by decide), hi.2 2 (by decide), by linarith, ?_⟩
      dsimp only [φ_idx, QN]; rw [Fin.sum_univ_four, hz0]; simp; abel
    have hexp3 : ∀ z ∈ intrinsicInterior ℝ (F_b 3),
        ∃ c₀ c₁ c₃ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < c₃ ∧ c₀ + c₁ + c₃ = 1 ∧
          φ_idx 3 z = c₀ • A₀ + c₁ • A₁ + c₃ • PS := by
      intro z hz; rw [hFb_eq_facet.2.2.2.1] at hz
      have hi := intrinsicInterior_facet_subset bS 2 hz
      have hs := bS.sum_coord_apply_eq_one z; rw [Fin.sum_univ_four] at hs
      have hz2 : bS.coord 2 z = 0 := hi.1
      refine ⟨bS.coord 0 z, bS.coord 1 z, bS.coord 3 z,
        hi.2 0 (by decide), hi.2 1 (by decide), hi.2 3 (by decide), by linarith, ?_⟩
      dsimp only [φ_idx, QS]; rw [Fin.sum_univ_four, hz2]; simp
    have hexp4 : ∀ z ∈ intrinsicInterior ℝ (F_b 4),
        ∃ c₀ c₃ c₂ : ℝ, 0 < c₀ ∧ 0 < c₃ ∧ 0 < c₂ ∧ c₀ + c₃ + c₂ = 1 ∧
          φ_idx 4 z = c₀ • A₀ + c₃ • PS + c₂ • CS0 := by
      intro z hz; rw [hFb_eq_facet.2.2.2.2.1] at hz
      have hi := intrinsicInterior_facet_subset bS 1 hz
      have hs := bS.sum_coord_apply_eq_one z; rw [Fin.sum_univ_four] at hs
      have hz1 : bS.coord 1 z = 0 := hi.1
      refine ⟨bS.coord 0 z, bS.coord 3 z, bS.coord 2 z,
        hi.2 0 (by decide), hi.2 3 (by decide), hi.2 2 (by decide), by linarith, ?_⟩
      dsimp only [φ_idx, QS]; rw [Fin.sum_univ_four, hz1]; simp; abel
    have hexp5 : ∀ z ∈ intrinsicInterior ℝ (F_b 5),
        ∃ c₁ c₃ c₂ : ℝ, 0 < c₁ ∧ 0 < c₃ ∧ 0 < c₂ ∧ c₁ + c₃ + c₂ = 1 ∧
          φ_idx 5 z = c₁ • A₁ + c₃ • PS + c₂ • CS1 := by
      intro z hz; rw [hFb_eq_facet.2.2.2.2.2] at hz
      have hi := intrinsicInterior_facet_subset bS 0 hz
      have hs := bS.sum_coord_apply_eq_one z; rw [Fin.sum_univ_four] at hs
      have hz0 : bS.coord 0 z = 0 := hi.1
      refine ⟨bS.coord 1 z, bS.coord 3 z, bS.coord 2 z,
        hi.2 1 (by decide), hi.2 3 (by decide), hi.2 2 (by decide), by linarith, ?_⟩
      dsimp only [φ_idx, QS]; rw [Fin.sum_univ_four, hz0]; simp; abel
    fin_cases r₁ <;> fin_cases r₂
    all_goals try (exfalso; revert hlt; decide)
    · -- (0, 1): N_2 vs N_1 across [A₀, PN]
      obtain ⟨a₀, a₁, a₃, _, ha₁, _, has, hxe⟩ := hexp0 x hx
      obtain ⟨b₀, b₃, b₂, _, _, hb₂, hbs, hye⟩ := hexp1 y hy
      rw [hxe, show a₀ • A₀ + a₁ • A₁ + a₃ • PN = a₀ • A₀ + a₃ • PN + a₁ • A₁ by abel,
          haff3 (by linarith) A₀ PN A₁, hye, haff3 hbs A₀ PN CN0] at heq_img
      exact base_lateral_disjoint (mul_neg_of_neg_of_pos hdetPN_01 hdetCN0_pos) ha₁ hb₂ heq_img
    · -- (0, 2): N_2 vs N_0 across [A₁, PN]
      obtain ⟨a₀, a₁, a₃, ha₀, _, _, has, hxe⟩ := hexp0 x hx
      obtain ⟨b₁, b₃, b₂, _, _, hb₂, hbs, hye⟩ := hexp2 y hy
      rw [hxe, show a₀ • A₀ + a₁ • A₁ + a₃ • PN = a₁ • A₁ + a₃ • PN + a₀ • A₀ by abel,
          haff3 (by linarith) A₁ PN A₀, hye, haff3 hbs A₁ PN CN1] at heq_img
      exact base_lateral_disjoint (mul_neg_of_pos_of_neg hdetPN_10 hdetCN1_neg) ha₀ hb₂ heq_img
    · -- (0, 3): N_2 vs S_2 across [A₀, A₁]
      obtain ⟨a₀, a₁, a₃, _, _, ha₃, has, hxe⟩ := hexp0 x hx
      obtain ⟨b₀, b₁, b₃, _, _, hb₃, hbs, hye⟩ := hexp3 y hy
      rw [hxe, haff3 has A₀ A₁ PN, hye, haff3 hbs A₀ A₁ PS] at heq_img
      exact base_lateral_disjoint (mul_neg_of_pos_of_neg hdetPN_pos hdetPS_neg) ha₃ hb₃ heq_img
    · -- (0, 4): N_2 vs S_1 at A₀ (flipped wing_base_disjoint)
      obtain ⟨a₀, a₁, a₃, _, ha₁, ha₃, has, hxe⟩ := hexp0 x hx
      obtain ⟨b₀, b₃, b₂, _, hb₃, hb₂, hbs, hye⟩ := hexp4 y hy
      rw [hxe, haff3 has A₀ A₁ PN, hye, haff3 hbs A₀ PS CS0] at heq_img
      have hf_eq := congrArg flipY heq_img.symm
      rw [flipY_lin, flipY_lin] at hf_eq
      exact wing_base_disjoint
        (by rw [flipY_det2]; exact neg_pos.mpr hdetPS_neg)
        (by rw [flipY_det2]; exact neg_lt_zero.mpr hdetPN_pos)
        (by rw [flipY_det2]; exact neg_pos.mpr hdetCS0_neg)
        hdeg4_CS0.2 hb₃ hb₂ ha₁ ha₃ hf_eq
    · -- (0, 5): N_2 vs S_0 at A₁ (wing_base_disjoint)
      obtain ⟨a₀, a₁, a₃, ha₀, _, ha₃, has, hxe⟩ := hexp0 x hx
      obtain ⟨b₁, b₃, b₂, _, hb₃, hb₂, hbs, hye⟩ := hexp5 y hy
      rw [hxe, show a₀ • A₀ + a₁ • A₁ + a₃ • PN = a₁ • A₁ + a₀ • A₀ + a₃ • PN by abel,
          haff3 (by linarith) A₁ A₀ PN, hye, haff3 hbs A₁ PS CS1] at heq_img
      exact wing_base_disjoint hdet_A01_PS0 hdet_A01_PN0 hdetCS1_pos
        hdeg4_CS1.2 hb₃ hb₂ ha₀ ha₃ heq_img.symm
    · -- (1, 2): N_1 vs N_0 (Voronoi wing 0 vs 1)
      obtain ⟨a₀, a₃, a₂, ha₀, ha₃, ha₂, has, hxe⟩ := hexp1 x hx
      obtain ⟨b₁, b₃, b₂, hb₁, hb₃, hb₂, hbs, hye⟩ := hexp2 y hy
      rw [hxe, hye] at heq_img
      exact hwing_disj 0 1 (by decide) ha₀ ha₃ ha₂ has hb₁ hb₃ hb₂ hbs heq_img
    · -- (1, 3): N_1 vs S_2 at A₀ (wing_base_disjoint)
      obtain ⟨a₀, a₃, a₂, _, ha₃, ha₂, has, hxe⟩ := hexp1 x hx
      obtain ⟨b₀, b₁, b₃, _, hb₁, hb₃, hbs, hye⟩ := hexp3 y hy
      rw [hxe, haff3 has A₀ PN CN0, hye, haff3 hbs A₀ A₁ PS] at heq_img
      exact wing_base_disjoint hdetPN_pos hdetPS_neg hdetCN0_pos
        hdeg4_CN0.2 ha₃ ha₂ hb₁ hb₃ heq_img
    · -- (1, 4): N_1 vs S_1 (Voronoi wing 0 vs 2)
      obtain ⟨a₀, a₃, a₂, ha₀, ha₃, ha₂, has, hxe⟩ := hexp1 x hx
      obtain ⟨b₀, b₃, b₂, hb₀, hb₃, hb₂, hbs, hye⟩ := hexp4 y hy
      rw [hxe, hye] at heq_img
      exact hwing_disj 0 2 (by decide) ha₀ ha₃ ha₂ has hb₀ hb₃ hb₂ hbs heq_img
    · -- (1, 5): N_1 vs S_0 (Voronoi wing 0 vs 3)
      obtain ⟨a₀, a₃, a₂, ha₀, ha₃, ha₂, has, hxe⟩ := hexp1 x hx
      obtain ⟨b₁, b₃, b₂, hb₁, hb₃, hb₂, hbs, hye⟩ := hexp5 y hy
      rw [hxe, hye] at heq_img
      exact hwing_disj 0 3 (by decide) ha₀ ha₃ ha₂ has hb₁ hb₃ hb₂ hbs heq_img
    · -- (2, 3): N_0 vs S_2 at A₁ (flipped wing_base_disjoint)
      obtain ⟨a₁, a₃, a₂, _, ha₃, ha₂, has, hxe⟩ := hexp2 x hx
      obtain ⟨b₀, b₁, b₃, hb₀, _, hb₃, hbs, hye⟩ := hexp3 y hy
      rw [hxe, haff3 has A₁ PN CN1, hye,
          show b₀ • A₀ + b₁ • A₁ + b₃ • PS = b₁ • A₁ + b₀ • A₀ + b₃ • PS by abel,
          haff3 (by linarith) A₁ A₀ PS] at heq_img
      have hf_eq := congrArg flipY heq_img
      rw [flipY_lin, flipY_lin] at hf_eq
      exact wing_base_disjoint
        (by rw [flipY_det2]; exact neg_pos.mpr hdet_A01_PN0)
        (by rw [flipY_det2]; exact neg_lt_zero.mpr hdet_A01_PS0)
        (by rw [flipY_det2]; exact neg_pos.mpr hdetCN1_neg)
        hdeg4_CN1.2 ha₃ ha₂ hb₀ hb₃ hf_eq
    · -- (2, 4): N_0 vs S_1 (Voronoi wing 1 vs 2)
      obtain ⟨a₁, a₃, a₂, ha₁, ha₃, ha₂, has, hxe⟩ := hexp2 x hx
      obtain ⟨b₀, b₃, b₂, hb₀, hb₃, hb₂, hbs, hye⟩ := hexp4 y hy
      rw [hxe, hye] at heq_img
      exact hwing_disj 1 2 (by decide) ha₁ ha₃ ha₂ has hb₀ hb₃ hb₂ hbs heq_img
    · -- (2, 5): N_0 vs S_0 (Voronoi wing 1 vs 3)
      obtain ⟨a₁, a₃, a₂, ha₁, ha₃, ha₂, has, hxe⟩ := hexp2 x hx
      obtain ⟨b₁, b₃, b₂, hb₁, hb₃, hb₂, hbs, hye⟩ := hexp5 y hy
      rw [hxe, hye] at heq_img
      exact hwing_disj 1 3 (by decide) ha₁ ha₃ ha₂ has hb₁ hb₃ hb₂ hbs heq_img
    · -- (3, 4): S_2 vs S_1 across [A₀, PS]
      obtain ⟨a₀, a₁, a₃, _, ha₁, _, has, hxe⟩ := hexp3 x hx
      obtain ⟨b₀, b₃, b₂, _, _, hb₂, hbs, hye⟩ := hexp4 y hy
      rw [hxe, show a₀ • A₀ + a₁ • A₁ + a₃ • PS = a₀ • A₀ + a₃ • PS + a₁ • A₁ by abel,
          haff3 (by linarith) A₀ PS A₁, hye, haff3 hbs A₀ PS CS0] at heq_img
      exact base_lateral_disjoint (mul_neg_of_pos_of_neg hdetPS_01 hdetCS0_neg) ha₁ hb₂ heq_img
    · -- (3, 5): S_2 vs S_0 across [A₁, PS]
      obtain ⟨a₀, a₁, a₃, ha₀, _, _, has, hxe⟩ := hexp3 x hx
      obtain ⟨b₁, b₃, b₂, _, _, hb₂, hbs, hye⟩ := hexp5 y hy
      rw [hxe, show a₀ • A₀ + a₁ • A₁ + a₃ • PS = a₁ • A₁ + a₃ • PS + a₀ • A₀ by abel,
          haff3 (by linarith) A₁ PS A₀, hye, haff3 hbs A₁ PS CS1] at heq_img
      exact base_lateral_disjoint (mul_neg_of_neg_of_pos hdetPS_10 hdetCS1_pos) ha₀ hb₂ heq_img
    · -- (4, 5): S_1 vs S_0 (Voronoi wing 2 vs 3)
      obtain ⟨a₀, a₃, a₂, ha₀, ha₃, ha₂, has, hxe⟩ := hexp4 x hx
      obtain ⟨b₁, b₃, b₂, hb₁, hb₃, hb₂, hbs, hye⟩ := hexp5 y hy
      rw [hxe, hye] at heq_img
      exact hwing_disj 2 3 (by decide) ha₀ ha₃ ha₂ has hb₁ hb₃ hb₂ hbs heq_img

end Proof

theorem OMA.solution :
    OMA.R_opg_d_urers_conjecture_R1.H1 := by
  intro S h4 h5 hint hirr
  rcases (by omega : S.card = 4 ∨ S.card = 5) with hc4 | hc5
  · exact unfold_tetrahedron_any S hc4 hint
  · obtain ⟨q, hq_inj, hq_range, hq_irr, hsplit⟩ := radon_split_five S hc5 hirr
    rw [← hq_range] at hint ⊢
    rcases hsplit with
      ⟨α₀, α₂, β₁, β₃, hα₀, hα₂, hαs, hβ₁, hβ₃, hβs, hrad⟩ |
      ⟨α₀, α₁, α₂, β₃, β₄, hα₀, hα₁, hα₂, hαs, hβ₃, hβ₄, hβs, hrad⟩
    · exact unfold_quad_pyramid q hq_inj hq_irr hint hα₀ hα₂ hαs hβ₁ hβ₃ hβs hrad
    · exact unfold_tri_bipyramid q hq_inj hq_irr hint hα₀ hα₁ hα₂ hαs hβ₃ hβ₄ hβs hrad
