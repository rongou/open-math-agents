import OMAStatements.S_mo_421110
import Mathlib

-- Problem: mo-421110
-- Upstream: https://mathoverflow.net/questions/421110
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_421110
open OMA.S_mo_421110 Bundle Filter Manifold Module
open scoped BigOperators ContDiff Topology

lemma sign_mul_aux (a b : ℝ) :
    (if 0 < a * b then 1 else if a * b < 0 then -1 else 0 : ℤ) =
      (if 0 < a then 1 else if a < 0 then -1 else 0) *
        (if 0 < b then 1 else if b < 0 then -1 else 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [not_lt.mpr ha.le, not_lt.mpr hb.le, ha, hb, mul_pos_of_neg_of_neg ha hb]
  · simp
  · have h := mul_neg_of_neg_of_pos ha hb
    simp [not_lt.mpr ha.le, ha, hb, not_lt.mpr h.le, h]
  · simp
  · simp
  · simp
  · have h := mul_neg_of_pos_of_neg ha hb
    simp [ha, not_lt.mpr hb.le, hb, not_lt.mpr h.le, h]
  · simp
  · simp [ha, hb, mul_pos ha hb]

lemma localSign_coprod {V W U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
    (b : Basis (Fin 2) ℝ V) (c : Basis (Fin 2) ℝ W) (d : Basis (Fin 4) ℝ U)
    (A : V →ₗ[ℝ] U) (B : W →ₗ[ℝ] U) (D : V →ₗ[ℝ] W) :
    localSign ((b.prod b).reindex finSumFinEquiv) d (A.coprod (A + B.comp D)) =
    localSign ((b.prod c).reindex finSumFinEquiv) d (A.coprod B) * localSign b c D := by
  classical
  let L : V × V →ₗ[ℝ] V × W :=
    ((LinearMap.id : V →ₗ[ℝ] V).coprod LinearMap.id).prod
      (D.comp (LinearMap.snd ℝ V V))
  have hL : A.coprod (A + B.comp D) = (A.coprod B).comp L := by
    apply LinearMap.ext
    intro z
    simp [L, map_add, LinearMap.coprod_apply, add_assoc]
  have hM : LinearMap.toMatrix (b.prod b) (b.prod c) L =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 (LinearMap.toMatrix b c D) := by
    ext i j
    cases i <;> cases j <;>
      simp [L, LinearMap.toMatrix_apply, LinearMap.coprod_apply, Basis.prod_apply,
        Matrix.one_apply, Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hre : LinearMap.toMatrix ((b.prod b).reindex finSumFinEquiv)
      ((b.prod c).reindex finSumFinEquiv) L =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (LinearMap.toMatrix (b.prod b) (b.prod c) L) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.reindex_apply]
  have hd : (LinearMap.toMatrix ((b.prod b).reindex finSumFinEquiv)
      ((b.prod c).reindex finSumFinEquiv) L).det = (LinearMap.toMatrix b c D).det := by
    rw [hre, Matrix.det_reindex_self, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  unfold localSign
  rw [hL, LinearMap.toMatrix_comp _ ((b.prod c).reindex finSumFinEquiv) _, Matrix.det_mul, hd]
  exact sign_mul_aux _ _

section Surface

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace Plane S] [ChartedSpace (EuclideanHalfSpace 4) X]
variable {N : S → Type*} [∀ x, AddCommGroup (N x)] [∀ x, Module ℝ (N x)]
  [TopologicalSpace (TotalSpace Plane N)] [∀ x, TopologicalSpace (N x)]
  [FiberBundle Plane N] [VectorBundle ℝ Plane N]
  [ContMDiffVectorBundle ∞ Plane N (𝓡 2)]

lemma derivative_relation
    (f : S → X) (tube : OpenPartialHomeomorph (TotalSpace Plane N) X)
    (htube_smooth : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ tube tube.source)
    (htube_zero : ∀ x, TotalSpace.mk' Plane x (0 : N x) ∈ tube.source ∧
      tube (TotalSpace.mk' Plane x (0 : N x)) = f x)
    (s : (x : S) → N x)
    (hs_smooth : ContMDiff (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (fun x ↦ TotalSpace.mk' Plane x (s x)))
    (x : S) (hx : s x = 0) :
    ((mfderiv (𝓡 2) (𝓡∂ 4) (fun y ↦ tube (TotalSpace.mk' Plane y (s y))) x).toLinearMap :
      Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      @Add.add (Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) inferInstance
      ((mfderiv (𝓡 2) (𝓡∂ 4) f x).toLinearMap)
      (((mfderiv (𝓡 2) (𝓡∂ 4)
        (fun v : Plane ↦ tube (TotalSpace.mk' Plane x
          ((trivializationAt Plane N x).symmL ℝ x v))) 0).toLinearMap :
          Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).comp
          ((sectionDerivative s x).toLinearMap : Plane →ₗ[ℝ] Plane)) := by
  let e := trivializationAt Plane N x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt Plane N x
  have hsym (y : S) (hy : y ∈ e.baseSet) (z : Plane) :
      e.toOpenPartialHomeomorph.symm (y, z) =
        TotalSpace.mk' Plane y (e.symmL ℝ y z) := by
    rw [e.symmL_apply hy]
    exact (e.mk_symm hy z).symm
  let T : S × Plane → X := tube ∘ e.toOpenPartialHomeomorph.symm
  have htarget : (x, (0 : Plane)) ∈ e.target := e.mem_target.mpr he
  have h0 : e.toOpenPartialHomeomorph.symm (x, (0 : Plane)) =
      TotalSpace.mk' Plane x (0 : N x) := by
    rw [hsym x he, map_zero]
  have hTs : ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ T (x, 0) := by
    apply ContMDiffAt.comp (x, (0 : Plane)) (I' := (𝓡 2).prod (𝓡 2))
    · apply htube_smooth.contMDiffAt
      rw [h0]
      exact tube.open_source.mem_nhds (htube_zero x).1
    · exact (e.contMDiffOn_symm (IB := 𝓡 2) (n := ∞)).contMDiffAt
        (e.open_target.mem_nhds htarget)
  have hT := hTs.mdifferentiableAt (by simp)
  let v : S → Plane := fun y ↦ (e (TotalSpace.mk' Plane y (s y))).2
  have hv : ContMDiffAt (𝓡 2) (𝓡 2) ∞ v x :=
    (Bundle.contMDiffAt_section x).mp (hs_smooth x)
  have hv0 : v x = 0 := by
    change (e (TotalSpace.mk' Plane x (s x))).2 = 0
    rw [hx]
    exact congrArg Prod.snd (e.zeroSection ℝ he)
  have hf_eq : (fun y : S ↦ T (y, 0)) =ᶠ[𝓝 x] f := by
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    change tube (e.toOpenPartialHomeomorph.symm (y, (0 : Plane))) = f y
    rw [hsym y hy, map_zero, (htube_zero y).2]
  have hg_eq : (T ∘ fun y ↦ (y, v y)) =ᶠ[𝓝 x]
      (fun y ↦ tube (TotalSpace.mk' Plane y (s y))) := by
    filter_upwards [e.open_baseSet.mem_nhds he] with y hy
    have hmem : TotalSpace.mk' Plane y (s y) ∈ e.source := e.mem_source.mpr hy
    change tube (e.toOpenPartialHomeomorph.symm (y, v y)) =
      tube (TotalSpace.mk' Plane y (s y))
    have hp : e (TotalSpace.mk' Plane y (s y)) = (y, v y) :=
      (e.mk_proj_snd hmem).symm
    rw [← hp]
    exact congrArg tube (e.symm_apply_apply hmem)
  have hV : (fun z : Plane ↦ T (x, z)) =
      (fun z : Plane ↦ tube (TotalSpace.mk' Plane x (e.symmL ℝ x z))) := by
    funext z
    exact congrArg tube (hsym x he z)
  have hpair : MDifferentiableAt (𝓡 2) ((𝓡 2).prod (𝓡 2)) (fun y ↦ (y, v y)) x :=
    mdifferentiableAt_id.prodMk (hv.mdifferentiableAt (by simp))
  have hpd : (mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 2)) (fun y ↦ (y, v y)) x :
      Plane →L[ℝ] Plane × Plane) =
      ((mfderiv (𝓡 2) (𝓡 2) id x : Plane →L[ℝ] Plane).prod
        (mfderiv (𝓡 2) (𝓡 2) v x : Plane →L[ℝ] Plane)) :=
    mfderiv_prodMk (f := id) mdifferentiableAt_id (hv.mdifferentiableAt (by simp))
  have hpd' : ∀ w : Plane,
      mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 2)) (fun y ↦ (y, v y)) x w =
        (w, mfderiv (𝓡 2) (𝓡 2) v x w) := by
    intro w
    rw [hpd, show (mfderiv (𝓡 2) (𝓡 2) id x : Plane →L[ℝ] Plane) =
      ContinuousLinearMap.id ℝ Plane from mfderiv_id]
    rfl
  have hpartial :
      ∀ z : Plane × Plane,
      (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) T (x, 0) z : EuclideanSpace ℝ (Fin 4)) =
      @Add.add (EuclideanSpace ℝ (Fin 4)) inferInstance
      (mfderiv (𝓡 2) (𝓡∂ 4) f x z.1)
      (mfderiv (𝓡 2) (𝓡∂ 4)
        (fun v : Plane ↦ tube (TotalSpace.mk' Plane x (e.symmL ℝ x v))) 0 z.2) := by
    intro z
    have hh := mfderiv_prod_eq_add_apply (v := z) hT
    have hf' := hf_eq.mfderiv_eq (I := 𝓡 2) (I' := 𝓡∂ 4)
    have hV' := mfderiv_congr (I := 𝓡 2) (I' := 𝓡∂ 4) (x := (0 : Plane)) hV
    calc
      _ = @Add.add (EuclideanSpace ℝ (Fin 4)) inferInstance
          (mfderiv (𝓡 2) (𝓡∂ 4) (fun y ↦ T (y, 0)) x z.1)
          (mfderiv (𝓡 2) (𝓡∂ 4) (fun v ↦ T (x, v)) 0 z.2) := hh
      _ = _ := congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 4) ↦ a + b)
        (congrArg (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ L z.1) hf')
        (congrArg (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ L z.2) hV')
  apply LinearMap.ext
  intro w
  change (mfderiv (𝓡 2) (𝓡∂ 4) (fun y ↦ tube (TotalSpace.mk' Plane y (s y))) x :
      Plane →L[ℝ] EuclideanSpace ℝ (Fin 4)) w = _
  have hg' := hg_eq.mfderiv_eq (I := 𝓡 2) (I' := 𝓡∂ 4)
  have hc := mfderiv_comp_apply_of_eq x hT hpair
    (show (x, v x) = (x, (0 : Plane)) by rw [hv0]) w
  let Lg : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 2) (𝓡∂ 4) (fun y ↦ tube (TotalSpace.mk' Plane y (s y))) x
  let Ltg : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 2) (𝓡∂ 4) (T ∘ fun y ↦ (y, v y)) x
  let Lt : Plane × Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) T (x, 0)
  let Lp : Plane →L[ℝ] Plane × Plane :=
    mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 2)) (fun y ↦ (y, v y)) x
  let Ld : Plane →L[ℝ] Plane := mfderiv (𝓡 2) (𝓡 2) v x
  have h1 : Lg w = Ltg w :=
    congrArg (fun L : Plane →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ L w) hg'.symm
  have h2 : Ltg w = Lt (Lp w) := hc
  have h3 : Lp w = (w, Ld w) := hpd' w
  exact h1.trans (h2.trans ((congrArg Lt h3).trans (hpartial (w, Ld w))))

end Surface

end OMA.Aux_mo_421110

open OMA.S_mo_421110 OMA.Aux_mo_421110 Bundle Filter Manifold Module
open scoped BigOperators ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_421110.main := by
  intro S X _ _ _ _ _ _ N _ _ _ _ _ _ _ _ _ _ _ _ _
    oS oX f hf hf_interior tube htube_smooth htube_inverse htube_interior htube_zero
    s hs_smooth hs_small hs_transverse
  classical
  dsimp only
  left
  let g : S → X := fun x ↦ tube (TotalSpace.mk' Plane x (s x))
  have hs_source (x : S) : TotalSpace.mk' Plane x (s x) ∈ tube.source := by
    simpa using hs_small x 1 (by simp)
  let e : {x : S // s x = 0} → {p : S × S // f p.1 = g p.2} :=
    fun p ↦ ⟨(p.val, p.val), by
      change f p.val = tube (TotalSpace.mk' Plane p.val (s p.val))
      rw [p.property, (htube_zero p.val).2]⟩
  have he : Function.Bijective e := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun p : {p : S × S // f p.1 = g p.2} ↦ p.val.1) h)
    · rintro ⟨⟨x, y⟩, hp⟩
      change f x = g y at hp
      have htot : TotalSpace.mk' Plane x (0 : N x) = TotalSpace.mk' Plane y (s y) :=
        tube.injOn (htube_zero x).1 (hs_source y) ((htube_zero x).2.trans hp)
      have hxy : x = y := congrArg TotalSpace.proj htot
      subst y
      have hz : s x = 0 := (TotalSpace.mk_injective x htot).symm
      exact ⟨⟨x, hz⟩, rfl⟩
  change intersectionNumber oS oX f g = normalChernNumber oS oX f tube s
  unfold intersectionNumber normalChernNumber
  symm
  apply finsum_eq_of_bijective e he
  intro p
  dsimp [e]
  rw [derivative_relation f tube htube_smooth htube_zero s hs_smooth p.val p.property]
  symm
  exact localSign_coprod _ _ _ _ _ _
