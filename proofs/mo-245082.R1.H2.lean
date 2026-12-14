import OMAReductions.R_mo_245082_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-245082.lean (author @evnsnclr)
-- The proof below is that merged proof of the full statement, unchanged except that its final
-- theorem is renamed; H2 is the first half of its conclusion, under extra hypotheses.

/- Crux. For every type G, every group structure on G, and every x, w in
   ℓ²(G, ℂ), let Γ be the closed complex linear span in
   ℓ²(G, ℂ) ⊕ (ℓ²(G, ℂ) ⊕ ℓ²(G, ℂ)) of the vectors
   (δ_s, (λ(s)x, λ(s)w)) for s in G. For every (h, (a, b)) in Γ,
   if h = 0 then a = 0 and b = 0. -/

open scoped lp InnerProductSpace ComplexOrder

namespace OMA.Mo245082

noncomputable section

section Hilbert

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem adjointIntertwines (T : E →L[ℂ] F) (U : E ≃ₗᵢ[ℂ] E)
    (V : F ≃ₗᵢ[ℂ] F) (h : ∀ a, T (U a) = V (T a)) (b : F) :
    T.adjoint (V b) = U (T.adjoint b) := by
  apply ext_inner_left ℂ
  intro a
  obtain ⟨c, rfl⟩ := U.surjective a
  rw [T.adjoint_inner_right, h, V.inner_map_map, U.inner_map_map, T.adjoint_inner_right]

private theorem dense_of_adjoint_injective (T : E →L[ℂ] F)
    (h : Function.Injective T.adjoint) : DenseRange T := by
  have hk : T.rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, LinearMap.ker_eq_bot]
    exact h
  have htop : T.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hk]
    simp
  rw [denseRange_iff_closure_range]
  change closure (T.range : Set F) = Set.univ
  rw [← Submodule.topologicalClosure_coe, htop]
  rfl

private theorem equivariantPolar {ι : Type} (T : E →L[ℂ] F)
    (hT : Function.Injective T)
    (U : ι → E ≃ₗᵢ[ℂ] E) (V : ι → F ≃ₗᵢ[ℂ] F)
    (h : ∀ i a, T (U i a) = V i (T a)) :
    ∃ J : E →ₗᵢ[ℂ] F, ∀ i a, J (U i a) = V i (J a) := by
  let A : E →L[ℂ] E := T.adjoint.comp T
  have hA : 0 ≤ A := (ContinuousLinearMap.nonneg_iff_isPositive A).mpr
    T.isPositive_adjoint_comp_self
  let R := CFC.sqrt A
  have hRa : R.adjoint = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  have hRR (a : E) : R (R a) = T.adjoint (T a) :=
    DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self A hA) a
  have hn (a : E) : ‖R a‖ = ‖T a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [← R.adjoint_inner_right, hRa, hRR, T.adjoint_inner_right]
  have hRi : Function.Injective R := by
    intro a b hab
    apply hT
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_eq_zero, ← hn, map_sub, hab, sub_self, norm_zero]
  have hd : DenseRange R := dense_of_adjoint_injective R (hRa.symm ▸ hRi)
  -- The norm identity extends the rule sending R a to T a from a dense range.
  let J := T.toLinearMap.extendOfNorm R.toLinearMap
  have hJ (a : E) : J (R a) = T a := by
    apply LinearMap.extendOfNorm_eq hd
    exact ⟨1, fun b => by
      change ‖T b‖ ≤ 1 * ‖R b‖
      rw [one_mul, hn]⟩
  have hJn (a : E) : ‖J a‖ = ‖a‖ := by
    refine hd.induction_on (p := fun b => ‖J b‖ = ‖b‖) a
      (isClosed_eq J.continuous.norm continuous_norm) ?_
    intro b
    exact (congrArg norm (hJ b)).trans (hn b).symm
  refine ⟨⟨J.toLinearMap, hJn⟩, ?_⟩
  intro i a
  change J (U i a) = V i (J a)
  have hAU : Commute A (U i).toContinuousLinearEquiv.toContinuousLinearMap := by
    ext b
    change T.adjoint (T (U i b)) = U i (T.adjoint (T b))
    rw [h]
    exact adjointIntertwines T (U i) (V i) (h i) (T b)
  have hRU : Commute R (U i).toContinuousLinearEquiv.toContinuousLinearMap := by
    change Commute (CFC.sqrt A) _
    rw [CFC.sqrt_eq_cfc]
    exact hAU.cfc_nnreal NNReal.sqrt
  have hRUi (b : E) : R (U i b) = U i (R b) :=
    DFunLike.congr_fun hRU.eq b
  refine hd.induction_on (p := fun b => J (U i b) = V i (J b)) a
    (isClosed_eq (J.continuous.comp (U i).continuous) ((V i).continuous.comp J.continuous)) ?_
  intro b
  change J (U i (R b)) = V i (J (R b))
  rw [← hRUi, hJ, hJ, h]

end Hilbert

private abbrev H (G : Type) := ℓ²(G, ℂ)
private abbrev K (G : Type) := WithLp 2 (H G × H G)
private abbrev D (G : Type) := WithLp 2 (H G × K G)

private def rearrange {G : Type} (e : G ≃ G) (c : ℂ → ℂ)
    (hc : ∀ z, ‖c z‖ = ‖z‖) (x : H G) : H G := by
  refine ⟨fun t => c (x (e t)), memℓp_gen ?_⟩
  simp only [hc]
  exact e.summable_iff.mpr ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp x))

private def reindex {G : Type} (e : G ≃ G) : H G ≃ₗᵢ[ℂ] H G where
  toFun := rearrange e id (fun _ => rfl)
  invFun := rearrange e.symm id (fun _ => rfl)
  left_inv x := lp.ext (funext fun t => by
    change x (e (e.symm t)) = x t
    rw [e.apply_symm_apply])
  right_inv x := lp.ext (funext fun t => by
    change x (e.symm (e t)) = x t
    rw [e.symm_apply_apply])
  map_add' x y := lp.ext (funext fun t => rfl)
  map_smul' c x := lp.ext (funext fun t => rfl)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖rearrange e id (fun _ => rfl) x‖ ^ 2 = ‖x‖ ^ 2
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have h := (lp.norm_rpow_eq_tsum hp (rearrange e id (fun _ => rfl) x)).trans
      ((e.tsum_eq (fun t => ‖x t‖ ^ (2 : ENNReal).toReal)).trans
        (lp.norm_rpow_eq_tsum hp x).symm)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private def shift {G : Type} [Group G] (s : G) : H G ≃ₗᵢ[ℂ] H G :=
  reindex (Equiv.mulLeft s⁻¹)

private theorem shift_apply {G : Type} [Group G] (s : G) (x : H G) (t : G) :
    shift s x t = x (s⁻¹ * t) := rfl

private theorem shift_mul {G : Type} [Group G] (s r : G) (x : H G) :
    shift s (shift r x) = shift (s * r) x := by
  apply lp.ext
  funext t
  simp [shift_apply, mul_assoc]

private theorem shift_one {G : Type} [Group G] (x : H G) : shift (1 : G) x = x := by
  apply lp.ext
  funext t
  simp [shift_apply]

private def pairShift {G : Type} [Group G] (s : G) : K G ≃ₗᵢ[ℂ] K G :=
  (shift s).withLpProdCongr 2 (shift s)

private def graphShift {G : Type} [Group G] (s : G) : D G ≃ₗᵢ[ℂ] D G :=
  (shift s).withLpProdCongr 2 (pairShift s)

private def point {G : Type} (s : G) : H G := by
  classical
  exact lp.single 2 s (1 : ℂ)

private theorem shift_point {G : Type} [Group G] (s r : G) :
    shift s (point r) = point (s * r) := by
  classical
  apply lp.ext
  funext t
  rw [shift_apply]
  simp only [point, lp.single_apply, Pi.single_apply]
  rw [inv_mul_eq_iff_eq_mul]

private def row {G : Type} [Group G] (x : H G) (t : G) : H G :=
  rearrange ((Equiv.inv G).trans (Equiv.mulRight t)) star norm_star x

private theorem inner_point {G : Type} (t : G) (x : H G) :
    ⟪point t, x⟫_ℂ = x t := by
  classical
  rw [point, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

private theorem row_inner_point {G : Type} [Group G] (x : H G) (t s : G) :
    ⟪row x t, point s⟫_ℂ = shift s x t := by
  classical
  rw [point, lp.inner_single_right]
  change 1 * star (star (x (s⁻¹ * t))) = x (s⁻¹ * t)
  simp

private theorem coefficient_inner {G : Type} [Group G] (x y : H G) (s : G) :
    OMA.S_mo_245082.coefficient x y s = ⟪y, shift s x⟫_ℂ := by
  rw [← (lp.hasSum_inner y (shift s x)).tsum_eq]
  unfold OMA.S_mo_245082.coefficient
  congr 1
  funext t
  rw [RCLike.inner_apply, shift_apply, mul_comm]
  rfl

private theorem shift_symm {G : Type} [Group G] (s : G) (x : H G) :
    (shift s).symm x = shift s⁻¹ x := by
  apply (shift s).injective
  rw [LinearIsometryEquiv.apply_symm_apply, shift_mul, mul_inv_cancel, shift_one]

private theorem pairShift_symm {G : Type} [Group G] (s : G) (x : K G) :
    (pairShift s).symm x = pairShift s⁻¹ x := by
  change WithLp.toLp 2 ((shift s).symm x.fst, (shift s).symm x.snd) =
    WithLp.toLp 2 (shift s⁻¹ x.fst, shift s⁻¹ x.snd)
  rw [shift_symm, shift_symm]

private theorem graphShift_symm {G : Type} [Group G] (s : G) (x : D G) :
    (graphShift s).symm x = graphShift s⁻¹ x := by
  change WithLp.toLp 2 ((shift s).symm x.fst, (pairShift s).symm x.snd) =
    WithLp.toLp 2 (shift s⁻¹ x.fst, pairShift s⁻¹ x.snd)
  rw [shift_symm, pairShift_symm]

private def fstL (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : WithLp 2 (E × F) →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

private def sndL (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] : WithLp 2 (E × F) →L[ℂ] F :=
  (ContinuousLinearMap.snd ℂ E F).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E F).toContinuousLinearMap

private def restrictIso {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) (U : E ≃ₗᵢ[ℂ] E)
    (h : Set.MapsTo U (W : Set E) (W : Set E))
    (h' : Set.MapsTo U.symm (W : Set E) (W : Set E)) : W ≃ₗᵢ[ℂ] W where
  toFun a := ⟨U a, h a.property⟩
  invFun a := ⟨U.symm a, h' a.property⟩
  left_inv a := Subtype.ext (U.symm_apply_apply a)
  right_inv a := Subtype.ext (U.apply_symm_apply a)
  map_add' a b := Subtype.ext (U.map_add a b)
  map_smul' c a := Subtype.ext (U.map_smul c a)
  norm_map' a := U.norm_map a

section RangeEmbedding

variable {E F M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

private theorem equivariantRangeEmbedding {ι : Type} (A : M →L[ℂ] E) (B : M →L[ℂ] F)
    (hAi : Function.Injective A) (S : ι → M ≃ₗᵢ[ℂ] M)
    (P : ι → E ≃ₗᵢ[ℂ] E) (V : ι → F ≃ₗᵢ[ℂ] F)
    (hA : ∀ i a, A (S i a) = P i (A a)) (hB : ∀ i a, B (S i a) = V i (B a)) :
    let W := B.range.topologicalClosure
    ∃ (U : ι → W ≃ₗᵢ[ℂ] W) (J : W →ₗᵢ[ℂ] E),
      (∀ i (b : W), (U i b : F) = V i b) ∧ ∀ i b, J (U i b) = P i (J b) := by
  let W := B.range.topologicalClosure
  letI : CompleteSpace W := (Submodule.isClosed_topologicalClosure B.range).completeSpace_coe
  have hW (i : ι) : Set.MapsTo (V i) (W : Set F) (W : Set F) := by
    change Set.MapsTo (V i) (B.range.topologicalClosure : Set F)
      (B.range.topologicalClosure : Set F)
    rw [Submodule.topologicalClosure_coe]
    refine Set.MapsTo.closure ?_ (V i).continuous
    rintro _ ⟨a, rfl⟩
    exact ⟨S i a, hB i a⟩
  have hW' (i : ι) : Set.MapsTo (V i).symm (W : Set F) (W : Set F) := by
    change Set.MapsTo (V i).symm (B.range.topologicalClosure : Set F)
      (B.range.topologicalClosure : Set F)
    rw [Submodule.topologicalClosure_coe]
    refine Set.MapsTo.closure ?_ (V i).symm.continuous
    rintro _ ⟨a, rfl⟩
    refine ⟨(S i).symm a, (V i).injective ?_⟩
    change V i (B ((S i).symm a)) = V i ((V i).symm (B a))
    rw [← hB i ((S i).symm a), (S i).apply_symm_apply, (V i).apply_symm_apply]
  let U (i : ι) : W ≃ₗᵢ[ℂ] W := restrictIso W (V i) (hW i) (hW' i)
  -- The adjoint of B is injective on the closure of the range of B.
  let T : W →L[ℂ] E := (A.comp B.adjoint).comp W.subtypeL
  have hTzero (b : W) (hb : T b = 0) : b = 0 := by
    have hBa : B.adjoint (b : F) = 0 := by
      apply hAi
      change T b = A 0
      rw [map_zero, hb]
    have horth : (b : F) ∈ B.rangeᗮ := by
      rw [B.orthogonal_range]
      exact hBa
    have horthorth : (b : F) ∈ B.rangeᗮᗮ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      exact b.property
    have hinner : ⟪(b : F), (b : F)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp horthorth _ horth
    exact Subtype.ext (inner_self_eq_zero.mp hinner)
  have hTi : Function.Injective T := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hTzero
    rw [map_sub, hab, sub_self]
  have hT (i : ι) (b : W) : T (U i b) = P i (T b) := by
    change A (B.adjoint (V i (b : F))) = P i (A (B.adjoint (b : F)))
    rw [adjointIntertwines B (S i) (V i) (hB i), hA]
  obtain ⟨J, hJ⟩ := equivariantPolar T hTi U P hT
  exact ⟨U, J, fun _ _ => rfl, hJ⟩

end RangeEmbedding

section Graph

variable {G : Type} [Group G]

private def pair (x w : H G) : K G :=
  WithLp.toLp 2 (x, w)

private def column (x w : H G) (s : G) : D G :=
  WithLp.toLp 2 (point s, pair (shift s x) (shift s w))

private def graphSpace (x w : H G) : Submodule ℂ (D G) :=
  (Submodule.span ℂ (Set.range (column x w))).topologicalClosure

private theorem column_mem (x w : H G) (s : G) : column x w s ∈ graphSpace x w :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, rfl⟩)

private theorem graphShift_column (x w : H G) (s r : G) :
    graphShift s (column x w r) = column x w (s * r) := by
  change WithLp.toLp 2 (shift s (point r), pair (shift s (shift r x)) (shift s (shift r w))) =
    column x w (s * r)
  rw [shift_point, shift_mul, shift_mul]
  rfl

private theorem graphShift_mem (x w : H G) (s : G) :
    Set.MapsTo (graphShift s) (graphSpace x w : Set (D G)) (graphSpace x w : Set (D G)) := by
  rw [graphSpace, Submodule.topologicalClosure_coe]
  refine Set.MapsTo.closure ?_ (graphShift s).continuous
  change Submodule.span ℂ (Set.range (column x w)) ≤
    (Submodule.span ℂ (Set.range (column x w))).comap (graphShift s).toLinearEquiv.toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  change graphShift s (column x w r) ∈ Submodule.span ℂ (Set.range (column x w))
  rw [graphShift_column]
  exact Submodule.subset_span ⟨s * r, rfl⟩

private theorem graph_first_zero (x w : H G) (a : graphSpace x w) (ha : a.val.fst = 0) :
    a = 0 := by
  have coordinate (r : H G) (P : K G →L[ℂ] H G)
      (hP : ∀ s, P (pair (shift s x) (shift s w)) = shift s r) (t : G) :
      P a.val.snd t = 0 := by
    let L : D G →L[ℂ] ℂ :=
      (innerSL ℂ (point t)).comp (P.comp (sndL (H G) (K G))) -
        (innerSL ℂ (row r t)).comp (fstL (H G) (K G))
    have hL : graphSpace x w ≤ L.toLinearMap.ker := by
      apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
      apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      change ⟪point t, P (pair (shift s x) (shift s w))⟫_ℂ - ⟪row r t, point s⟫_ℂ = 0
      rw [hP, inner_point, row_inner_point, sub_self]
    have hLa := hL a.property
    change ⟪point t, P a.val.snd⟫_ℂ - ⟪row r t, a.val.fst⟫_ℂ = 0 at hLa
    simpa only [ha, inner_zero_right, sub_zero, inner_point] using hLa
  have hx : a.val.snd.fst = 0 := lp.ext (funext (coordinate x (fstL _ _) (fun _ => rfl)))
  have hw : a.val.snd.snd = 0 := lp.ext (funext (coordinate w (sndL _ _) (fun _ => rfl)))
  apply Subtype.ext
  change WithLp.toLp 2 (a.val.fst, pair a.val.snd.fst a.val.snd.snd) =
    WithLp.toLp 2 ((0 : H G), pair 0 0)
  rw [ha, hx, hw]

end Graph

end

end OMA.Mo245082

open OMA.Mo245082 in
open OMA.S_mo_245082 in
theorem A245082Full.solution : type_of% @OMA.S_mo_245082.main := by
  classical
  intro G _ x w
  let Γ := graphSpace x w
  letI : CompleteSpace Γ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let S (s : G) : Γ ≃ₗᵢ[ℂ] Γ :=
    restrictIso Γ (graphShift s) (graphShift_mem x w s) (by
      intro a ha
      rw [graphShift_symm]
      exact graphShift_mem x w s⁻¹ ha)
  let A : Γ →L[ℂ] H G := (fstL _ _).comp Γ.subtypeL
  let B : Γ →L[ℂ] K G := (sndL _ _).comp Γ.subtypeL
  have hB (s : G) (a : Γ) : B (S s a) = pairShift s (B a) := rfl
  have hAi : Function.Injective A := by
    intro a b hab
    apply sub_eq_zero.mp
    apply graph_first_zero x w
    change A (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hA (s : G) (a : Γ) : A (S s a) = shift s (A a) := rfl
  obtain ⟨U, J, hU, hJ⟩ :=
    equivariantRangeEmbedding (E := H G) (F := K G) (M := Γ) (ι := G)
      A B hAi S shift pairShift hA hB
  let W := B.range.topologicalClosure
  letI : CompleteSpace W := (Submodule.isClosed_topologicalClosure B.range).completeSpace_coe
  have hX : pair x w ∈ W := by
    apply B.range.le_topologicalClosure
    refine ⟨⟨column x w 1, column_mem x w 1⟩, ?_⟩
    change pair (shift 1 x) (shift 1 w) = pair x w
    rw [shift_one, shift_one]
  let X : W := ⟨pair x w, hX⟩
  have hcoef (s : G) (b : K G) :
      coefficient (J X) (J (W.orthogonalProjectionOnto b)) s =
        ⟪b, pairShift s (pair x w)⟫_ℂ := by
    rw [coefficient_inner, ← hJ, J.inner_map_map]
    rw [W.inner_orthogonalProjectionOnto_eq_of_mem_right, hU]
  refine ⟨J X, ?_, ?_⟩
  · intro s
    have hs := hcoef s (pair x w)
    change coefficient (J X) (J (W.orthogonalProjectionOnto (X : K G))) s = _ at hs
    rw [W.orthogonalProjectionOnto_mem_subspace_eq_self X] at hs
    rw [hs, coefficient_inner, coefficient_inner, WithLp.prod_inner_apply]
    rfl
  · intro y z
    let b := pair y (-z)
    refine ⟨J (W.orthogonalProjectionOnto b), ?_, ?_⟩
    · rw [J.norm_map]
      have hn : ‖W.orthogonalProjectionOnto b‖ ≤ ‖b‖ := calc
        _ ≤ ‖W.orthogonalProjectionOnto‖ * ‖b‖ := W.orthogonalProjectionOnto.le_opNorm b
        _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right W.orthogonalProjectionOnto_norm_le (norm_nonneg _)
        _ = _ := one_mul _
      calc
        _ ≤ ‖b‖ ^ 2 := by gcongr
        _ = _ := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          change ‖y‖ ^ 2 + ‖-z‖ ^ 2 = _
          rw [norm_neg]
    · intro s
      rw [hcoef, coefficient_inner, coefficient_inner, WithLp.prod_inner_apply]
      change ⟪y, shift s x⟫_ℂ + ⟪-z, shift s w⟫_ℂ = _
      rw [inner_neg_left, sub_eq_add_neg]

theorem OMA.solution : OMA.R_mo_245082_R1.H2 := by
  intro G _ x w _ _
  obtain ⟨u, hu, _⟩ := A245082Full.solution G x w
  exact ⟨u, hu⟩
