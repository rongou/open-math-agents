import OMAStatements.S_mo_511248
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/- Crux: For every real Banach space E and every group G with a topology and
   charts modeled on E, if G is a smooth Lie group, then for all v, w in its tangent
   Lie algebra at 1, the manifold derivative at 1 of the map sending g to the
   derivative of x ↦ g * x * g⁻¹ at 1 applied to w, evaluated on v, is ⁅v, w⁆.
   More precisely, this map has manifold derivative v ↦ ⁅v, w⁆ at 1.
   The proof uses equality of mixed partials of multiplication in identity charts. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Function Set
open OMA.S_mo_511248 (IsReductive)
open Bundle

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓘(ℝ, E)

private abbrev AlgebraAtOne (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] :=
  GroupLieAlgebra (Model E) G

section Adjoint

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Model E) ∞ G]

private def conjCLM (g : G) : E →L[ℝ] E :=
  mfderiv (Model E) (Model E) (fun x : G ↦ g * x * g⁻¹) 1

private theorem smooth_conj (g : G) :
    ContMDiff (Model E) (Model E) ∞ (fun x : G ↦ g * x * g⁻¹) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

private theorem conjCLM_one :
    conjCLM (E := E) (1 : G) = ContinuousLinearMap.id ℝ E := by
  unfold conjCLM
  rw [show (fun x : G ↦ (1 : G) * x * (1 : G)⁻¹) = id by funext x; simp]
  exact mfderiv_id

private theorem conjCLM_mul (g h : G) :
    conjCLM (E := E) (g * h) = (conjCLM (E := E) g).comp (conjCLM (E := E) h) := by
  unfold conjCLM
  have heq : (fun x : G ↦ g * h * x * (g * h)⁻¹) =
      (fun x : G ↦ g * x * g⁻¹) ∘ (fun x : G ↦ h * x * h⁻¹) := by
    ext x
    simp only [Function.comp_apply]
    group
  let D (x : G) : E →L[ℝ] E :=
    mfderiv (Model E) (Model E) (fun y : G ↦ g * y * g⁻¹) x
  have hcomp := mfderiv_comp (1 : G) ((smooth_conj (E := E) g).mdifferentiableAt (by simp))
    ((smooth_conj (E := E) h).mdifferentiableAt (by simp))
  change _ = (D (h * 1 * h⁻¹)).comp _ at hcomp
  rw [show h * 1 * h⁻¹ = 1 by simp] at hcomp
  exact heq ▸ hcomp

private theorem conjCLM_inv_apply (g : G) (x : E) :
    conjCLM (E := E) g⁻¹ (conjCLM (E := E) g x) = x := by
  have h := congrArg (fun A : E →L[ℝ] E ↦ A x) (conjCLM_mul (E := E) g⁻¹ g)
  simpa [conjCLM_one] using h.symm

variable [CompleteSpace E]

private theorem contMDiffAt_chart_inverse {x : E}
    (hx : x ∈ (extChartAt (Model E) (1 : G)).target) :
    ContMDiffAt (Model E) (Model E) ∞
      (extChartAt (Model E) (1 : G)).symm x :=
  (contMDiffWithinAt_extChartAt_symm_target (n := ∞) 1 hx).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds hx)

private theorem fderiv_in_identity_chart (f : G → G)
    (hf : MDifferentiableAt (Model E) (Model E) f 1)
    (hfs : f 1 ∈ (extChartAt (Model E) (1 : G)).source) :
    fderiv ℝ ((extChartAt (Model E) (1 : G)) ∘ f ∘
      (extChartAt (Model E) (1 : G)).symm) (extChartAt (Model E) (1 : G) 1) =
      (mfderiv (Model E) (Model E) (extChartAt (Model E) (1 : G)) (f 1)).comp
        (mfderiv (Model E) (Model E) f 1) := by
  let c := extChartAt (Model E) (1 : G)
  have ha : c 1 ∈ c.target := c.map_source (mem_extChartAt_source _)
  have he : c.symm (c 1) = 1 := c.left_inv (mem_extChartAt_source _)
  have hc := (contMDiffAt_chart_inverse ha).mdifferentiableAt (by simp)
  have hD : mfderiv (Model E) (Model E) c.symm (c 1) = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I := Model E) (x := (1 : G))
    simp only [Model, modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
    exact h
  have hfc : MDifferentiableAt (Model E) (Model E) f (c.symm (c 1)) := by
    simpa only [he] using hf
  have hcf : MDifferentiableAt (Model E) (Model E) c ((f ∘ c.symm) (c 1)) := by
    rw [Function.comp_apply, he]
    exact mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hfs)
  change fderiv ℝ (c ∘ f ∘ c.symm) (c 1) = _
  rw [← mfderiv_eq_fderiv, mfderiv_comp _ hcf (hfc.comp _ hc),
    mfderiv_comp _ hfc hc, hD]
  let Dc (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) c x
  let Df (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) f x
  change (Dc (f (c.symm (c 1)))).comp ((Df (c.symm (c 1))).comp
    (ContinuousLinearMap.id ℝ E)) = (Dc (f 1)).comp (Df 1)
  rw [he, ContinuousLinearMap.comp_id]

private theorem adjoint_derivative_at_one (w : AlgebraAtOne E G) :
    ∃ A : E →L[ℝ] E,
      HasMFDerivAt (Model E) (Model E) (fun g : G ↦ conjCLM (E := E) g w) 1 A ∧
        ∀ v : AlgebraAtOne E G, A v = ⁅v, w⁆ := by
  let c := extChartAt (Model E) (1 : G)
  let a := c 1
  let Dc (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) c x
  have hDc : Dc 1 = ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self
  have ha : a ∈ c.target := c.map_source (mem_extChartAt_source _)
  have hc₀ : c.symm a = 1 := c.left_inv (mem_extChartAt_source _)
  have hone : (1 : G) ∈ c.source := mem_extChartAt_source _
  let m : E × E → E := fun p ↦ c (c.symm p.1 * c.symm p.2)
  let q : E × E → E := fun p ↦ c (c.symm p.1 * c.symm p.2 * (c.symm p.1)⁻¹)
  let F : E → E := fun x ↦ conjCLM (E := E) (c.symm x) w
  let P : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod 0
  let Q : E →L[ℝ] E × E := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
  let l : E → E → E := fun v x ↦ fderiv ℝ m (x, a) (Q v)
  let r : E → E →L[ℝ] E := fun x ↦ (fderiv ℝ m (a, x)).comp P
  have hm {x y : E} (hx : x ∈ c.target) (hy : y ∈ c.target)
      (hxy : c.symm x * c.symm y ∈ c.source) : ContDiffAt ℝ 2 m (x, y) := by
    have h1 := (contMDiffAt_chart_inverse hx).comp (x, y)
      ((contDiff_fst (𝕜 := ℝ) (E := E) (F := E)).contMDiff.contMDiffAt (x := (x, y)))
    have h2 := (contMDiffAt_chart_inverse hy).comp (x, y)
      ((contDiff_snd (𝕜 := ℝ) (E := E) (F := E)).contMDiff.contMDiffAt (x := (x, y)))
    exact ((contMDiffAt_extChartAt' (n := ∞) (x := (1 : G))
      (by simpa only [c, extChartAt_source, Pi.mul_apply, Function.comp_apply] using hxy)).comp (x, y) (h1.mul h2)).contDiffAt.of_le (by decide)
  have hq {x y : E} (hx : x ∈ c.target) (hy : y ∈ c.target)
      (hxy : c.symm x * c.symm y * (c.symm x)⁻¹ ∈ c.source) :
      ContDiffAt ℝ 2 q (x, y) := by
    have h1 := (contMDiffAt_chart_inverse hx).comp (x, y)
      ((contDiff_fst (𝕜 := ℝ) (E := E) (F := E)).contMDiff.contMDiffAt (x := (x, y)))
    have h2 := (contMDiffAt_chart_inverse hy).comp (x, y)
      ((contDiff_snd (𝕜 := ℝ) (E := E) (F := E)).contMDiff.contMDiffAt (x := (x, y)))
    exact ((contMDiffAt_extChartAt' (n := ∞) (x := (1 : G))
      (by simpa only [c, extChartAt_source, Pi.mul_apply, Function.comp_apply] using hxy)).comp (x, y)
        ((h1.mul h2).mul h1.inv)).contDiffAt.of_le (by decide)
  have hleftSlice (u : E) : HasFDerivAt (fun x : E ↦ (x, a)) P u :=
    (hasFDerivAt_id u).prodMk (hasFDerivAt_const a u)
  have hrightSlice (u : E) : HasFDerivAt (fun x : E ↦ (a, x)) Q u :=
    (hasFDerivAt_const a u).prodMk (hasFDerivAt_id u)
  have hl' (v : AlgebraAtOne E G) (x : E) (hx : x ∈ c.target) :
      l v x = mfderiv (Model E) (Model E) c (c.symm x)
        (mulInvariantVectorField (I := Model E) v (c.symm x)) := by
    have hmd := hm hx ha (by simpa only [hc₀, mul_one] using c.map_target hx)
    have h := (hmd.differentiableAt (by decide)).hasFDerivAt.comp a
        (show HasFDerivAt (fun y : E ↦ (x, y)) Q a from
          (hasFDerivAt_const x a).prodMk (hasFDerivAt_id a))
    have heq := fderiv_in_identity_chart (fun g : G ↦ c.symm x * g)
      ((contMDiff_mul_left (I := Model E) (n := ∞)).mdifferentiableAt (by simp))
      (by simpa only [mul_one] using c.map_target hx)
    let DL : E →L[ℝ] E := mfderiv (Model E) (Model E) (fun g : G ↦ c.symm x * g) 1
    have he' : (fderiv ℝ m (x, a)).comp Q = (Dc (c.symm x * 1)).comp DL :=
      h.fderiv.symm.trans heq
    rw [mul_one] at he'
    exact congrArg (fun D : E →L[ℝ] E ↦ D v) he'
  have hr' (x : E) (hx : x ∈ c.target) :
      r x = (mfderiv (Model E) (Model E) c (c.symm x)).comp
        (mfderiv (Model E) (Model E) (fun g : G ↦ g * c.symm x) 1) := by
    have hmd := hm ha hx (by simpa only [hc₀, one_mul] using c.map_target hx)
    have h := (hmd.differentiableAt (by decide)).hasFDerivAt.comp a
        (show HasFDerivAt (fun y : E ↦ (y, x)) P a from
          (hasFDerivAt_id a).prodMk (hasFDerivAt_const x a))
    have heq := fderiv_in_identity_chart (fun g : G ↦ g * c.symm x)
      ((contMDiff_mul_right (I := Model E) (n := ∞)).mdifferentiableAt (by simp))
      (by simpa only [one_mul] using c.map_target hx)
    let DR : E →L[ℝ] E := mfderiv (Model E) (Model E) (fun g : G ↦ g * c.symm x) 1
    have he' : r x = (Dc (1 * c.symm x)).comp DR := h.fderiv.symm.trans heq
    rw [one_mul] at he'
    exact he'
  have hF' (x : E) (hx : x ∈ c.target) : F x = fderiv ℝ q (x, a) (Q w) := by
    have hmd := hq hx ha (by simpa only [hc₀, mul_one, mul_inv_cancel] using hone)
    have h := (hmd.differentiableAt (by decide)).hasFDerivAt.comp a
        (show HasFDerivAt (fun y : E ↦ (x, y)) Q a from
          (hasFDerivAt_const x a).prodMk (hasFDerivAt_id a))
    have heq := fderiv_in_identity_chart (fun g : G ↦ c.symm x * g * (c.symm x)⁻¹)
      ((smooth_conj (E := E) (c.symm x)).mdifferentiableAt (by simp))
      (by simpa only [mul_one, mul_inv_cancel] using hone)
    let k := c.symm x
    have he' : (fderiv ℝ q (x, a)).comp Q = (Dc (k * 1 * k⁻¹)).comp (conjCLM (E := E) k) :=
      h.fderiv.symm.trans heq
    rw [mul_one, mul_inv_cancel, hDc, ContinuousLinearMap.id_comp] at he'
    exact congrArg (fun D : E →L[ℝ] E ↦ D w) he'.symm
  have hrel : (fun x ↦ r x (F x)) =ᶠ[𝓝 a] l w := by
    filter_upwards [(isOpen_extChartAt_target (I := Model E) (1 : G)).mem_nhds ha] with x hx
    rw [hr' x hx, hl' w x hx]
    change (mfderiv (Model E) (Model E) c (c.symm x)) (mfderiv (Model E) (Model E) (fun g : G ↦ g * c.symm x) 1
      (conjCLM (E := E) (c.symm x) w)) = _
    congr 1
    let k := c.symm x
    have h := mfderiv_comp (I := Model E) (I' := Model E) (I'' := Model E) (1 : G)
      (g := fun y : G ↦ y * k)
      ((contMDiff_mul_right (I := Model E) (n := ∞)).mdifferentiableAt (by simp))
      ((smooth_conj (E := E) k).mdifferentiableAt (by simp))
    have heq : (fun y : G ↦ y * k) ∘ (fun y : G ↦ k * y * k⁻¹) =
        (fun y : G ↦ k * y) := by funext y; simp [mul_assoc]
    let DR (y : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) (fun y : G ↦ y * k) y
    let DL : E →L[ℝ] E := mfderiv (Model E) (Model E) (fun y : G ↦ k * y) 1
    rw [heq] at h
    change DL = (DR (k * 1 * k⁻¹)).comp (conjCLM (E := E) k) at h
    rw [mul_one, mul_inv_cancel] at h
    exact congrArg (fun z : E →L[ℝ] E ↦ z w) h.symm
  have hm₀ := hm ha ha (by simpa only [hc₀, one_mul] using
    (mem_extChartAt_source (I := Model E) (1 : G)))
  have hq₀ := hq ha ha (by simpa only [hc₀, one_mul, inv_one] using
    (mem_extChartAt_source (I := Model E) (1 : G)))
  let D := fderiv ℝ (fderiv ℝ m) (a, a)
  have hD : HasFDerivAt (fderiv ℝ m) D (a, a) := ((hm₀.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by decide)).hasFDerivAt
  have hlD (v : E) : HasFDerivAt (l v) (((ContinuousLinearMap.apply ℝ E (Q v)).comp D).comp P) a :=
    (ContinuousLinearMap.apply ℝ E (Q v)).hasFDerivAt.comp a (hD.comp a (f := fun x : E ↦ (x, a)) (hleftSlice a))
  have hrD : HasFDerivAt r ((((ContinuousLinearMap.compL ℝ E (E × E) E).flip P).comp D).comp Q) a :=
    ((ContinuousLinearMap.compL ℝ E (E × E) E).flip P).hasFDerivAt.comp a
      (hD.comp a (f := fun x : E ↦ (a, x)) (hrightSlice a))
  have hFD : DifferentiableAt ℝ F a := by
    have haux : DifferentiableAt ℝ (fun x ↦ fderiv ℝ q (x, a) (Q w)) a :=
      (ContinuousLinearMap.apply ℝ E (Q w)).differentiableAt.comp a
        (((hq₀.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).comp a
          (f := fun x : E ↦ (x, a)) (hleftSlice a).differentiableAt)
    apply haux.congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_target (I := Model E) (1 : G)).mem_nhds ha] with x hx
    exact hF' x hx
  have hFa : F a = w := by
    change conjCLM (E := E) (c.symm a) w = w
    rw [hc₀, conjCLM_one]
    rfl
  have hra : r a = ContinuousLinearMap.id ℝ E := by
    rw [hr' a ha]
    let Dc (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) c x
    let DR (x : G) : E →L[ℝ] E :=
      mfderiv (Model E) (Model E) (fun y : G ↦ y * x) 1
    change (Dc (c.symm a)).comp (DR (c.symm a)) = _
    rw [hc₀]
    have hDc : Dc 1 = ContinuousLinearMap.id ℝ E := mfderiv_extChartAt_self
    have hDR : DR 1 = ContinuousLinearMap.id ℝ E := by
      unfold DR
      rw [show (fun y : G ↦ y * 1) = id by funext y; simp]
      exact mfderiv_id
    rw [hDc, hDR, ContinuousLinearMap.comp_id]
  have hla (v : AlgebraAtOne E G) : l v a = v := by
    rw [hl' v a ha]
    let Dc (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) c x
    let X (x : G) : E := mulInvariantVectorField (I := Model E) v x
    change Dc (c.symm a) (X (c.symm a)) = _
    rw [hc₀, show Dc 1 = ContinuousLinearMap.id ℝ E from mfderiv_extChartAt_self]
    change mulInvariantVectorField (I := Model E) v 1 = v
    unfold mulInvariantVectorField
    rw [show (fun y : G ↦ 1 * y) = id by funext y; simp, mfderiv_id]
    rfl
  have hformula (v : E) : fderiv ℝ F a v = D (P v) (Q w) - D (Q v) (P w) := by
    have h := congrArg (fun A : E →L[ℝ] E ↦ A v)
      (((hrD.clm_apply hFD.hasFDerivAt).congr_of_eventuallyEq hrel.symm).unique (hlD w))
    simp only [hFa, hra, ContinuousLinearMap.id_comp, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h
    exact eq_sub_of_add_eq h
  refine ⟨fderiv ℝ F a, ?_, ?_⟩
  · have hc := (contMDiffAt_extChartAt (I := Model E) (n := ∞) (x := (1 : G))).mdifferentiableAt (by simp)
    have hh := hFD.hasFDerivAt.hasMFDerivAt.comp (1 : G) hc.hasMFDerivAt
    change HasMFDerivAt (Model E) (Model E) (F ∘ c) 1 ((fderiv ℝ F a).comp (Dc 1)) at hh
    have hhc : (fderiv ℝ F a).comp (Dc 1) = fderiv ℝ F a := by
      rw [hDc, ContinuousLinearMap.comp_id]
    apply (hhc ▸ hh).congr_of_eventuallyEq
    filter_upwards [extChartAt_source_mem_nhds (I := Model E) (1 : G)] with g hg
    change _ = conjCLM (E := E) (c.symm (c g)) w
    rw [c.left_inv hg]
  · intro v
    let V (z : AlgebraAtOne E G) : E → E :=
      VectorField.mpullbackWithin (Model E) (Model E) c.symm
        (mulInvariantVectorField z) (range (Model E))
    have hlV (z : AlgebraAtOne E G) : V z =ᶠ[𝓝 a] l z := by
      filter_upwards [(isOpen_extChartAt_target (I := Model E) (1 : G)).mem_nhds ha] with x hx
      rw [hl' z x hx]
      have hinv : (mfderivWithin (Model E) (Model E) c.symm (range (Model E)) x).inverse =
          mfderiv (Model E) (Model E) c (c.symm x) :=
        ContinuousLinearMap.inverse_eq
          (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hx)
          (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx)
      exact congrArg (fun L : E →L[ℝ] E ↦ L (mulInvariantVectorField z (c.symm x))) hinv
    have he : (⁅v, w⁆ : AlgebraAtOne E G) = VectorField.lieBracket ℝ (V v) (V w) a := by
      rw [GroupLieAlgebra.bracket_def, ← VectorField.mlieBracketWithin_univ,
        VectorField.mlieBracketWithin_apply, mfderiv_extChartAt_self]
      change (ContinuousLinearMap.id ℝ E).inverse _ = _
      rw [ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
      have hs : c.symm ⁻¹' (univ : Set G) ∩ range (Model E) = (univ : Set E) := by
        simp [Model]
      change VectorField.lieBracketWithin ℝ (V v) (V w) _ a = _
      rw [hs]
      exact congrFun VectorField.lieBracketWithin_univ a
    have hbr : (⁅v, w⁆ : AlgebraAtOne E G) = D (P v) (Q w) - D (P w) (Q v) := by
      rw [he, VectorField.lieBracket, (hlV w).fderiv_eq, (hlV v).fderiv_eq,
        (hlV v).eq_of_nhds, (hlV w).eq_of_nhds, hla, hla,
        (hlD w).fderiv, (hlD v).fderiv]
      rfl
    have hsym : D (Q v) (P w) = D (P w) (Q v) :=
      hm₀.isSymmSndFDerivAt (by simp) (Q v) (P w)
    exact (hformula v).trans ((congrArg (fun z : E ↦ D (P v) (Q w) - z) hsym).trans hbr.symm)

private theorem adjoint_derivative (g : G) (v w : AlgebraAtOne E G) :
    ∃ A : E →L[ℝ] E,
      HasMFDerivAt (Model E) (Model E) (fun x : G ↦ conjCLM (E := E) x w) g A ∧
        A (mulInvariantVectorField v g) = conjCLM (E := E) g (⁅v, w⁆ : AlgebraAtOne E G) := by
  obtain ⟨A, hA, hAeq⟩ := adjoint_derivative_at_one w
  let L : G → G := fun x ↦ g⁻¹ * x
  have hL : MDifferentiableAt (Model E) (Model E) L g :=
    (contMDiff_mul_left (I := Model E) (n := ∞)).mdifferentiableAt (by simp)
  have hg : L g = 1 := inv_mul_cancel g
  let B := (conjCLM (E := E) g).comp (A.comp (mfderiv (Model E) (Model E) L g))
  have hlin := (conjCLM (E := E) g).hasFDerivAt (x := conjCLM (E := E) (L g) w)
  have hcomp := hlin.hasMFDerivAt.comp g
    ((hg ▸ hA).comp g hL.hasMFDerivAt)
  have heq : (conjCLM (E := E) g : E → E) ∘
      ((fun x : G ↦ conjCLM (E := E) x w) ∘ L) =
      fun x : G ↦ conjCLM (E := E) x w := by
    funext x
    simp only [Function.comp_apply]
    have hm := conjCLM_mul (E := E) g (L x)
    rw [show g * L x = x by simp [L]] at hm
    exact congrArg (fun A : E →L[ℝ] E ↦ A w) hm.symm
  refine ⟨B, heq ▸ hcomp, ?_⟩
  change conjCLM (E := E) g (A (mfderiv (Model E) (Model E) L g
    (mfderiv (Model E) (Model E) (fun x : G ↦ g * x) 1 v))) = _
  congr 1
  have hleft : MDifferentiableAt (Model E) (Model E) (fun x : G ↦ g * x) 1 :=
    (contMDiff_mul_left (I := Model E) (n := ∞)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (I := Model E) (I' := Model E) (I'' := Model E) (1 : G)
    (f := fun x : G ↦ g * x) (g := L) (by simpa using hL) hleft
  let DL (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) L x
  let DR : E →L[ℝ] E := mfderiv (Model E) (Model E) (fun x : G ↦ g * x) 1
  change _ = (DL (g * 1)).comp DR at hchain
  rw [show L ∘ (fun x : G ↦ g * x) = id by funext x; simp [L], mfderiv_id,
    mul_one] at hchain
  have hv := congrArg (fun C : E →L[ℝ] E ↦ C v) hchain
  change A (DL g (DR v)) = _
  rw [← show v = DL g (DR v) from hv, hAeq]

end Adjoint

section Reductive

open LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

private theorem sup_orthogonal_of_inf_le_radical (B : LinearMap.BilinForm ℝ L) (hs : B.IsSymm)
    (U : Submodule ℝ L) (h : U ⊓ B.orthogonal U ≤ B.orthogonal ⊤) :
    U ⊔ B.orthogonal U = ⊤ := by
  let J := U ⊓ B.orthogonal U
  obtain ⟨C, hc⟩ := Submodule.exists_isCompl J
  let W := U ⊓ C
  have hUW : U = J ⊔ W := by
    apply le_antisymm _ (sup_le inf_le_left inf_le_left)
    intro x hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp
      (show x ∈ J ⊔ C by rw [hc.sup_eq_top]; trivial)
    exact Submodule.mem_sup.mpr ⟨y, hy, z, ⟨by
      rw [show z = x - y by rw [← hyz]; abel]
      exact U.sub_mem hx hy.1, hz⟩, hyz⟩
  have horth : B.orthogonal W = B.orthogonal U := by
    apply le_antisymm _ (LinearMap.BilinForm.orthogonal_le inf_le_left)
    intro x hx
    intro y hy
    rw [hUW] at hy
    obtain ⟨j, hj, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, LinearMap.add_apply, hs.eq j x, h hj x (Submodule.mem_top), hx w hw, add_zero]
  have hdis : Disjoint W (B.orthogonal W) := by
    rw [horth, Submodule.disjoint_def]
    intro x hx hx'
    exact (Submodule.disjoint_def.mp hc.disjoint) x ⟨hx.1, hx'⟩ hx.2
  have htop := ((B.isCompl_orthogonal_iff_disjoint hs.isRefl).mpr hdis).sup_eq_top
  rw [horth] at htop
  exact top_unique (htop ▸ sup_le_sup_right (show W ≤ U from inf_le_left) _)

private theorem killing_radical_eq_center (hr : IsReductive L) :
    LieIdeal.killingCompl ℝ L ⊤ = center ℝ L := by
  exact le_antisymm ((killingCompl_top_le_radical ℝ L).trans hr.le)
    ((center ℝ L).le_killingCompl_top_of_isLieAbelian)

private theorem killing_cross_central (hr : IsReductive L) (I : LieIdeal ℝ L)
    {x y : L} (hx : x ∈ I.killingCompl) (hy : y ∈ I) :
    ⁅x, y⁆ ∈ center ℝ L := by
  rw [← killing_radical_eq_center hr, LieIdeal.mem_killingCompl]
  intro z _
  rw [LieModule.traceForm_comm ℝ L L z, LieModule.traceForm_apply_lie_apply,
    LieModule.traceForm_comm ℝ L L x]
  exact I.mem_killingCompl.mp hx _ (lie_mem_left ℝ L I y z hy)

private theorem killing_inf_le_center (hr : IsReductive L) (I : LieIdeal ℝ L) :
    I ⊓ I.killingCompl ≤ center ℝ L := by
  rw [← hr, ← LieIdeal.solvable_iff_le_radical]
  apply LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero
  intro x hx y hy
  rw [LieModule.traceForm_comm ℝ L L x]
  exact I.mem_killingCompl.mp (show x ∈ I.killingCompl from hx.2) y
    (LieSubmodule.lie_le_left _ _ hy).1

private theorem killing_sup_eq_top (hr : IsReductive L) (I : LieIdeal ℝ L) :
    I ⊔ I.killingCompl = ⊤ := by
  apply LieSubmodule.toSubmodule_injective
  change I.toSubmodule ⊔ (killingForm ℝ L).orthogonal I.toSubmodule = ⊤
  apply sup_orthogonal_of_inf_le_radical _ ⟨fun _ _ ↦ LieModule.traceForm_comm ℝ L L _ _⟩
  change (I ⊓ I.killingCompl : LieIdeal ℝ L) ≤ LieIdeal.killingCompl ℝ L ⊤
  rw [killing_radical_eq_center hr]
  exact killing_inf_le_center hr I

private theorem commutator_sup_center (hr : IsReductive L) :
    ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ ⊔ center ℝ L = ⊤ := by
  let D : LieIdeal ℝ L := ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆
  have hJ : D.killingCompl ≤ center ℝ L := by
    rw [← hr, ← LieIdeal.solvable_iff_le_radical]
    apply LieIdeal.isSolvable_of_killingForm_apply_lie_eq_zero
    intro x hx y hy
    rw [LieModule.traceForm_comm ℝ L L x]
    exact D.mem_killingCompl.mp hx y ((LieSubmodule.lie_le_iff _ _ _).mpr
      (fun a _ b _ ↦ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a)
        (LieSubmodule.mem_top b)) hy)
  change D ⊔ center ℝ L = ⊤
  exact top_unique (calc ⊤ = D ⊔ D.killingCompl := (killing_sup_eq_top hr D).symm
                         _ ≤ D ⊔ center ℝ L := sup_le_sup_left hJ D)

private theorem killing_orthogonal_commutes (hr : IsReductive L) (I : LieIdeal ℝ L) :
    ∀ x ∈ I.killingCompl, ∀ y ∈ I, ⁅x, y⁆ = 0 := by
  let B := I.killingCompl
  let Z := center ℝ L
  have hZ : Z ≤ B := by
    change center ℝ L ≤ I.killingCompl
    rw [← killing_radical_eq_center hr]
    intro z hz
    exact I.mem_killingCompl.mpr (fun x _ ↦
      (LieIdeal.mem_killingCompl ℝ L ⊤).mp hz x (LieSubmodule.mem_top x))
  have hcross : ⁅I, B⁆ ≤ Z := by
    apply (LieSubmodule.lie_le_iff _ _ _).mpr
    intro y hy x hx
    rw [← lie_skew y x]
    exact Z.neg_mem (killing_cross_central hr I hx hy)
  have hcross' : ⁅B, I⁆ ≤ Z :=
    (LieSubmodule.lie_le_iff _ _ _).mpr (fun _ hx _ hy ↦ killing_cross_central hr I hx hy)
  have hspan : ⁅I, I⁆ ⊔ (⁅B, B⁆ ⊔ Z) = ⊤ := by
    apply top_unique
    rw [← commutator_sup_center hr, ← killing_sup_eq_top hr I,
      LieSubmodule.sup_lie, LieSubmodule.lie_sup, LieSubmodule.lie_sup]
    exact sup_le
      (sup_le (sup_le le_sup_left (hcross.trans (le_sup_right.trans le_sup_right)))
        (sup_le (hcross'.trans (le_sup_right.trans le_sup_right))
          (le_sup_left.trans le_sup_right)))
      (le_sup_right.trans le_sup_right)
  intro x hx y hy
  obtain ⟨u, hu, v, hv, rfl⟩ := (LieSubmodule.mem_sup _ _ y).mp
    (by rw [hspan]; exact LieSubmodule.mem_top y)
  have hvB : v ∈ B := (sup_le (LieSubmodule.lie_le_left B B) hZ) hv
  have hvI : v ∈ I := by
    rw [show v = (u + v) - u by abel]
    exact I.sub_mem hy (LieSubmodule.lie_le_left I I hu)
  have hvZ : v ∈ Z := killing_inf_le_center hr I ⟨hvI, hvB⟩
  have huu : ⁅x, u⁆ = 0 := by
    have hc : ∀ a ∈ I, ∀ b ∈ I, ⁅x, ⁅a, b⁆⁆ = 0 := by
      intro a ha b hb
      rw [leibniz_lie]
      have ha' := killing_cross_central hr I hx ha
      have hb' := killing_cross_central hr I hx hb
      rw [((LieModule.mem_maxTrivSubmodule ℝ L L _).mp hb') a, ← lie_skew ⁅x, a⁆ b,
        ((LieModule.mem_maxTrivSubmodule ℝ L L _).mp ha') b]
      simp
    have hle : (⁅I, I⁆ : LieIdeal ℝ L).toSubmodule ≤ (LieAlgebra.ad ℝ L x).ker := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hc a ha b hb
    exact hle hu
  rw [lie_add, huu, ((LieModule.mem_maxTrivSubmodule ℝ L L _).mp hvZ) x, add_zero]

end Reductive

section Homomorphism

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Model E) ∞ G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup (Model F) ∞ H]

private def tangentHom (f : G →* H) : E →L[ℝ] F :=
  mfderiv (Model E) (Model F) f 1

private theorem tangentHom_conj (f : G →* H)
    (hf : ContMDiff (Model E) (Model F) ∞ f) (g : G) (v : E) :
    tangentHom (E := E) (F := F) f (conjCLM (E := E) g v) = conjCLM (E := F) (f g) (tangentHom (E := E) (F := F) f v) := by
  let C (x : G) := g * x * g⁻¹
  let C' (x : H) := f g * x * (f g)⁻¹
  let D (x : G) : E →L[ℝ] F := mfderiv (Model E) (Model F) f x
  let D' (x : H) : F →L[ℝ] F := mfderiv (Model F) (Model F) C' x
  have h₁ := mfderiv_comp (I := Model E) (I' := Model E) (I'' := Model F) (1 : G)
    (f := C) (g := f) (hf.mdifferentiableAt (by simp))
    ((smooth_conj (E := E) g).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp (I := Model E) (I' := Model F) (I'' := Model F) (1 : G)
    (f := f) (g := C') ((smooth_conj (E := F) (f g)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  change _ = (D (C 1)).comp (conjCLM (E := E) g) at h₁
  change _ = (D' (f 1)).comp (tangentHom (E := E) (F := F) f) at h₂
  rw [show C 1 = 1 by simp [C]] at h₁
  rw [map_one] at h₂
  have he : (f : G → H) ∘ C = C' ∘ f := by
    funext x
    simp [C, C']
  rw [he] at h₁
  exact congrArg (fun A : E →L[ℝ] F ↦ A v) (h₁.symm.trans h₂)

private theorem tangentHom_lie (f : G →* H)
    (hf : ContMDiff (Model E) (Model F) ∞ f) (v w : AlgebraAtOne E G) :
    tangentHom (E := E) (F := F) f (⁅v, w⁆ : AlgebraAtOne E G) =
      @Bracket.bracket (AlgebraAtOne F H) (AlgebraAtOne F H) inferInstance
        (tangentHom (E := E) (F := F) f v) (tangentHom (E := E) (F := F) f w) := by
  obtain ⟨A, hA, hAeq⟩ := adjoint_derivative_at_one (E := E) (G := G) w
  obtain ⟨B, hB, hBeq⟩ := adjoint_derivative_at_one (E := F) (G := H) (tangentHom (E := E) (F := F) f w : AlgebraAtOne F H)
  have hleft := ((tangentHom (E := E) (F := F) f).hasFDerivAt.hasMFDerivAt).comp (1 : G) hA
  have hB' : HasMFDerivAt (Model F) (Model F) (fun x : H ↦ conjCLM (E := F) x
      (tangentHom (E := E) (F := F) f w)) (f 1) B := by rw [map_one]; exact hB
  have hright := hB'.comp (1 : G) (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  let lhs : G → F := fun x ↦ tangentHom (E := E) (F := F) f (conjCLM (E := E) x w)
  let rhs : G → F := fun x ↦ conjCLM (E := F) (f x) (tangentHom (E := E) (F := F) f w)
  have hl : HasMFDerivAt (Model E) (Model F) lhs 1 ((tangentHom (E := E) (F := F) f).comp A) := hleft
  have hr : HasMFDerivAt (Model E) (Model F) rhs 1 (B.comp (tangentHom (E := E) (F := F) f)) := hright
  have he : lhs = rhs := funext fun x ↦ tangentHom_conj f hf x w
  have hl' : HasMFDerivAt (Model E) (Model F) rhs 1 ((tangentHom (E := E) (F := F) f).comp A) := he ▸ hl
  have hd := congrArg (fun A : E →L[ℝ] F ↦ A v) (hl'.mfderiv.symm.trans hr.mfderiv)
  change tangentHom (E := E) (F := F) f (A v) = B (tangentHom (E := E) (F := F) f v) at hd
  exact (congrArg (tangentHom (E := E) (F := F) f) (hAeq v)).symm.trans (hd.trans (hBeq (tangentHom (E := E) (F := F) f v)))

private def tangentLieHom (f : G →* H) (hf : ContMDiff (Model E) (Model F) ∞ f) :
    AlgebraAtOne E G →ₗ⁅ℝ⁆ AlgebraAtOne F H where
  toLinearMap := (tangentHom (E := E) (F := F) f).toLinearMap
  map_lie' := fun {x y} ↦ tangentHom_lie f hf x y

private def conjugation (g : G) : G →* G where
  toFun x := g * x * g⁻¹
  map_one' := by simp
  map_mul' x y := by group

private def adjointLieEquiv (g : G) : AlgebraAtOne E G ≃ₗ⁅ℝ⁆ AlgebraAtOne E G where
  toLieHom := tangentLieHom (E := E) (F := E) (conjugation g) (smooth_conj g)
  invFun := conjCLM (E := E) g⁻¹
  left_inv := fun x ↦ conjCLM_inv_apply (E := E) g x
  right_inv := fun x ↦ by
    change conjCLM (E := E) g (conjCLM (E := E) g⁻¹ x) = x
    have h : conjCLM (E := E) (g⁻¹)⁻¹ (conjCLM (E := E) g⁻¹ x) = x :=
      conjCLM_inv_apply (E := E) g⁻¹ x
    rw [inv_inv] at h
    exact h

private theorem tangentHom_invariant (f : G →* H)
    (hf : ContMDiff (Model E) (Model F) ∞ f) (g : G) (v : AlgebraAtOne E G) :
    mfderiv (Model E) (Model F) f g (mulInvariantVectorField v g) =
      mulInvariantVectorField (I := Model F) (tangentHom (E := E) (F := F) f v : AlgebraAtOne F H) (f g) := by
  let D (x : G) : E →L[ℝ] F := mfderiv (Model E) (Model F) f x
  let L (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) (fun y : G ↦ g * y) x
  let L' (x : H) : F →L[ℝ] F := mfderiv (Model F) (Model F) (fun y : H ↦ f g * y) x
  have hl := mfderiv_comp (I := Model E) (I' := Model E) (I'' := Model F) (1 : G)
    (f := fun y : G ↦ g * y) (g := f) (hf.mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := Model E) (n := ∞)).mdifferentiableAt (by simp))
  have hr := mfderiv_comp (I := Model E) (I' := Model F) (I'' := Model F) (1 : G)
    (f := f) (g := fun y : H ↦ f g * y)
    ((contMDiff_mul_left (I := Model F) (n := ∞)).mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  change _ = (D (g * 1)).comp (L 1) at hl
  change _ = (L' (f 1)).comp (D 1) at hr
  have he : (f : G → H) ∘ (fun y : G ↦ g * y) =
      (fun y : H ↦ f g * y) ∘ f := funext fun y ↦ map_mul f g y
  rw [he, mul_one] at hl
  rw [map_one] at hr
  exact congrArg (fun A : E →L[ℝ] F ↦ A v) (hl.symm.trans hr)

private theorem integralCurve_comp_hom (f : G →* H)
    (hf : ContMDiff (Model E) (Model F) ∞ f)
    {γ : ℝ → G} {v : AlgebraAtOne E G} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt (I := Model E) γ (mulInvariantVectorField v) t₀) :
    IsMIntegralCurveAt (I := Model F) (f ∘ γ)
      (mulInvariantVectorField (I := Model F) (tangentHom (E := E) (F := F) f v : AlgebraAtOne F H)) t₀ := by
  filter_upwards [hγ] with t ht
  have hc := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t ht
  have he : (mfderiv (Model E) (Model F) f (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField v (γ t))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := Model F) (tangentHom (E := E) (F := F) f v : AlgebraAtOne F H) (f (γ t))) := by
    apply ContinuousLinearMap.ext
    intro a
    let r : ℝ := a
    let D : E →L[ℝ] F := mfderiv (Model E) (Model F) f (γ t)
    let X : E := mulInvariantVectorField v (γ t)
    let Y : F := mulInvariantVectorField (I := Model F)
      (tangentHom (E := E) (F := F) f v : AlgebraAtOne F H) (f (γ t))
    change D (r • X) = r • Y
    rw [map_smul]
    exact congrArg (fun b : F ↦ r • b) (tangentHom_invariant f hf (γ t) v)
  exact he ▸ hc

end Homomorphism

section Generation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Model E) ∞ G]

private theorem invariant_one (v : AlgebraAtOne E G) :
    mulInvariantVectorField (I := Model E) v 1 = v := by
  unfold mulInvariantVectorField
  rw [show (fun y : G ↦ 1 * y) = id by funext y; simp, mfderiv_id]
  rfl

private theorem invariant_curve (v : AlgebraAtOne E G) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ IsMIntegralCurveAt γ (mulInvariantVectorField v) 0 :=
  exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
    ((contMDiffAt_mulInvariantVectorField v).of_le (le_trans (by decide : (1 : ℕ∞ω) ≤ 2) le_minSmoothness))

private theorem integralCurve_contMDiff {γ : ℝ → G} {t₀ : ℝ}
    (v : AlgebraAtOne E G) (hγ : IsMIntegralCurveAt γ (mulInvariantVectorField v) t₀) :
    ContMDiffAt (Model ℝ) (Model E) 1 γ t₀ := by
  rw [contMDiffAt_iff_target]
  refine ⟨hγ.continuousAt, ContDiffAt.contMDiffAt (contDiffAt_one_iff.mpr ?_)⟩
  let x₀ := γ t₀
  let c := extChartAt (Model E) x₀
  let X (x : G) : TangentBundle (Model E) G := ⟨x, mulInvariantVectorField v x⟩
  let s := {t | HasMFDerivAt (Model ℝ) (Model E) γ t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField v (γ t))) ∧ γ t ∈ c.source}
  have hs : s ∈ 𝓝 t₀ := hγ.and
    (hγ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := Model E) x₀))
  have hopen : IsOpen c.source := by
    change IsOpen (extChartAt (Model E) x₀).source
    rw [extChartAt_source]
    exact (chartAt E x₀).open_source
  have hc : ContMDiffOn (Model E) (Model E) 1 c c.source := by
    change ContMDiffOn (Model E) (Model E) 1 c (extChartAt (Model E) x₀).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  let TM := tangentMapWithin (Model E) (Model E) c c.source
  have hTM : ContinuousOn TM (Bundle.TotalSpace.proj ⁻¹' c.source) :=
    hc.continuousOn_tangentMapWithin le_rfl hopen.uniqueMDiffOn
  let B (t : ℝ) : E := (TM (X (γ t))).2
  let L : E →L[ℝ] ℝ →L[ℝ] E := ContinuousLinearMap.smulRightL ℝ ℝ E 1
  refine ⟨fun t ↦ L (B t), s, hs, ?_, ?_⟩
  · have hX : Continuous X := (contMDiff_mulInvariantVectorField v).continuous
    have hγs : ContinuousOn γ s := fun t ht ↦ ht.1.continuousAt.continuousWithinAt
    have hcomp := hTM.comp (hX.comp_continuousOn hγs) (fun t ht ↦ ht.2)
    exact L.continuous.comp_continuousOn
      ((contMDiff_snd_tangentBundle_modelSpace (n := 1) E (Model E)).continuous.comp_continuousOn hcomp)
  · intro t ht
    have hcs : γ t ∈ (chartAt E x₀).source := by
      have h := ht.2
      simpa only [c, extChartAt_source] using h
    have hcd := hasMFDerivAt_extChartAt (I := Model E) hcs
    have hcd' : HasMFDerivAt (Model E) (Model E) c (γ t)
        (mfderivWithin (Model E) (Model E) c c.source (γ t)) := by
      rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds ht.2)]
      exact hcd.mdifferentiableAt.hasMFDerivAt
    apply hasMFDerivAt_iff_hasFDerivAt.mp
    apply (hcd'.comp t ht.1).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    let C : E →L[ℝ] E := mfderivWithin (Model E) (Model E) c c.source (γ t)
    let r : ℝ := a
    let X₀ : E := mulInvariantVectorField v (γ t)
    change C (r • X₀) = r • C X₀
    exact C.map_smul r _

private theorem product_derivative {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {a : P} {α β : P → G} {A B : P →L[ℝ] E}
    (hα : HasMFDerivAt (Model P) (Model E) α a A)
    (hβ : HasMFDerivAt (Model P) (Model E) β a B) (ha : α a = 1) (hb : β a = 1) :
    HasMFDerivAt (Model P) (Model E) (fun x ↦ α x * β x) a (A + B) := by
  let m : G × G → G := fun p ↦ p.1 * p.2
  have hm := ((contMDiff_mul (Model E) ∞).mdifferentiableAt (by simp) :
    MDifferentiableAt ((Model E).prod (Model E)) (Model E) m (α a, β a))
  have hc := hm.hasMFDerivAt.comp a (hα.prodMk hβ)
  apply hc.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro u
  have he := mfderiv_prod_eq_add_apply (v := ((A u, B u) : E × E)) hm
  change _ = (A + B) u
  refine he.trans ?_
  let D (x y : G) : E →L[ℝ] E :=
    mfderiv (Model E) (Model E) (fun g : G ↦ g * y) x
  let D' (x y : G) : E →L[ℝ] E :=
    mfderiv (Model E) (Model E) (fun g : G ↦ x * g) y
  change D (α a) (β a) (A u) + D' (α a) (β a) (B u) = A u + B u
  rw [ha, hb]
  have hD : D 1 1 = ContinuousLinearMap.id ℝ E := by
    unfold D
    rw [show (fun g : G ↦ g * 1) = id by funext g; simp]
    exact mfderiv_id
  have hD' : D' 1 1 = ContinuousLinearMap.id ℝ E := by
    unfold D'
    rw [show (fun g : G ↦ 1 * g) = id by funext g; simp]
    exact mfderiv_id
  rw [hD, hD']
  rfl

private theorem product_curves (U : Subgroup G) (n : ℕ)
    (v : Fin n → E) (γ : Fin n → ℝ → G)
    (h₀ : ∀ i, γ i 0 = 1)
    (h₁ : ∀ i, ContMDiffAt (Model ℝ) (Model E) 1 (γ i) 0)
    (h₂ : ∀ i, HasMFDerivAt (Model ℝ) (Model E) (γ i) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v i)))
    (hU : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), γ i t ∈ U) :
    ∃ φ : (Fin n → ℝ) → G, ∃ A : (Fin n → ℝ) →L[ℝ] E,
      φ 0 = 1 ∧ ContMDiffAt (Model (Fin n → ℝ)) (Model E) 1 φ 0 ∧
      HasMFDerivAt (Model (Fin n → ℝ)) (Model E) φ 0 A ∧
      (∀ x, A x = ∑ i, x i • v i) ∧ ∀ᶠ x in 𝓝 0, φ x ∈ U := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 1, 0, rfl, contMDiffAt_const, hasMFDerivAt_const .., ?_, ?_⟩
    · intro x
      simp
    · exact Filter.Eventually.of_forall (fun _ ↦ U.one_mem)
  | succ n ih =>
    obtain ⟨φ, A, hp, hps, hpd, hA, hpU⟩ :=
      ih (fun i ↦ v i.succ) (fun i ↦ γ i.succ)
        (fun i ↦ h₀ i.succ) (fun i ↦ h₁ i.succ) (fun i ↦ h₂ i.succ) (fun i ↦ hU i.succ)
    let head : (Fin (n + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let tail : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.succ
    let A₀ : ℝ →L[ℝ] E := (1 : ℝ →L[ℝ] ℝ).smulRight (v 0)
    have hh : head 0 = 0 := map_zero head
    have ht : tail 0 = 0 := map_zero tail
    have hhead := ((head.contDiff (n := 1)).contDiffAt (x := 0)).contMDiffAt
    have htail := ((tail.contDiff (n := 1)).contDiffAt (x := 0)).contMDiffAt
    have hs₁ := (hh ▸ h₁ 0).comp 0 hhead
    have hs₂ := (ht ▸ hps).comp 0 htail
    have hd₁ := (hh ▸ h₂ 0).comp 0 (head.hasFDerivAt (x := 0)).hasMFDerivAt
    have hd₂ := (ht ▸ hpd).comp 0 (tail.hasFDerivAt (x := 0)).hasMFDerivAt
    have hz₁ : (γ 0 ∘ head) 0 = 1 := (congrArg (γ 0) hh).trans (h₀ 0)
    have hz₂ : (φ ∘ tail) 0 = 1 := (congrArg φ ht).trans hp
    refine ⟨fun x ↦ γ 0 (head x) * φ (tail x), A₀.comp head + A.comp tail,
      ?_, hs₁.mul hs₂, product_derivative hd₁ hd₂ hz₁ hz₂, ?_, ?_⟩
    · exact (congrArg₂ (· * ·) hz₁ hz₂).trans (one_mul 1)
    · intro x
      change x 0 • v 0 + A (tail x) = _
      rw [hA, Fin.sum_univ_succ]
      rfl
    · have hhu : ∀ᶠ x in 𝓝 (0 : Fin (n + 1) → ℝ), γ 0 (head x) ∈ U :=
        head.continuous.continuousAt.eventually (hh ▸ hU 0)
      have htu : ∀ᶠ x in 𝓝 (0 : Fin (n + 1) → ℝ), φ (tail x) ∈ U :=
        tail.continuous.continuousAt.eventually (ht ▸ hpU)
      filter_upwards [hhu, htu] with x hx hy using U.mul_mem hx hy

private theorem subgroup_eq_top_of_tangent_curves [FiniteDimensional ℝ E]
    [ConnectedSpace G] (U : Subgroup G)
    (h : ∀ v : E, ∃ γ : ℝ → G, γ 0 = 1 ∧ ContMDiffAt (Model ℝ) (Model E) 1 γ 0 ∧
      HasMFDerivAt (Model ℝ) (Model E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) ∧
      ∀ᶠ t in 𝓝 0, γ t ∈ U) : U = ⊤ := by
  let b := Module.finBasis ℝ E
  choose γ h₀ h₁ h₂ hU using fun i ↦ h (b i)
  obtain ⟨φ, A, hp, hps, hpd, hA, hpU⟩ := product_curves U _ b γ h₀ h₁ h₂ hU
  let c := extChartAt (Model E) (1 : G)
  let Dc (x : G) : E →L[ℝ] E := mfderiv (Model E) (Model E) c x
  have hc : ContMDiffAt (Model E) (Model E) 1 c (φ 0) := hp.symm ▸ contMDiffAt_extChartAt
  have hcA : (Dc (φ 0)).comp A = A := by
    rw [hp, show Dc 1 = ContinuousLinearMap.id ℝ E from mfderiv_extChartAt_self,
      ContinuousLinearMap.id_comp]
  have hcd := hc.mdifferentiableAt one_ne_zero
  have hd : HasMFDerivAt (Model _) (Model E) (c ∘ φ) 0 A :=
    hcA ▸ hcd.hasMFDerivAt.comp 0 hpd
  have hd' := hasMFDerivAt_iff_hasFDerivAt.mp hd
  have hs' := (hc.comp 0 hps).contDiffAt
  have hA' : A.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    exact ⟨fun i ↦ b.repr y i, (hA _).trans (b.sum_repr y)⟩
  have hmap := (hs'.hasStrictFDerivAt' hd' one_ne_zero).map_nhds_eq_of_surj hA'
  have hmap' : map c (map φ (𝓝 0)) = map c (𝓝 (1 : G)) := by
    rw [Filter.map_map, hmap, map_extChartAt_nhds_of_boundaryless]
    exact congrArg (fun x : G ↦ 𝓝 (c x)) hp
  have hφsrc : ∀ᶠ t in 𝓝 0, φ t ∈ c.source :=
    hps.continuousAt.eventually (hp.symm ▸ extChartAt_source_mem_nhds (I := Model E) (1 : G))
  have hin : c '' ((U : Set G) ∩ c.source) ∈ map c (map φ (𝓝 0)) := by
    change ∀ᶠ t in 𝓝 0, c (φ t) ∈ c '' ((U : Set G) ∩ c.source)
    filter_upwards [hpU, hφsrc] with t ht ht'
    exact ⟨φ t, ⟨ht, ht'⟩, rfl⟩
  rw [hmap'] at hin
  have hmem : (U : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [hin, extChartAt_source_mem_nhds (I := Model E) (1 : G)] with x hx hx'
    obtain ⟨y, hy, he⟩ := hx
    exact (c.injOn hy.2 hx' he) ▸ hy.1
  letI : ContinuousMul G := ⟨(contMDiff_mul (Model E) ∞).continuous⟩
  have ho := U.isOpen_of_mem_nhds hmem
  have he := IsClopen.eq_univ ⟨U.isClosed_of_isOpen ho, ho⟩ ⟨1, U.one_mem⟩
  exact SetLike.coe_injective he

end Generation

section CenterLift

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Model E) ∞ G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup (Model F) ∞ H]

private theorem integralCurve_at_identity {γ : ℝ → G} (v : AlgebraAtOne E G)
    (h₀ : γ 0 = 1) (hγ : IsMIntegralCurveAt (I := Model E) γ (mulInvariantVectorField v) 0) :
    HasMFDerivAt (Model ℝ) (Model E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  let X (g : G) : E := mulInvariantVectorField v g
  have hv : X (γ 0) = v := by rw [h₀]; exact invariant_one v
  let s : Set ℝ := {t | HasMFDerivAt (Model ℝ) (Model E) γ t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))}
  have hs : s ∈ 𝓝 0 := hγ
  have hd : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
  change HasMFDerivAt (Model ℝ) (Model E) γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ 0))) at hd
  exact congrArg (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)) hv ▸ hd

private theorem integralCurve_eq_of_tangentHom_eq
    {f g : G →* H} (hf : ContMDiff (Model E) (Model F) ∞ f)
    (hg : ContMDiff (Model E) (Model F) ∞ g)
    {γ : ℝ → G} (v : AlgebraAtOne E G)
    (h₀ : γ 0 = 1) (hγ : IsMIntegralCurveAt (I := Model E) γ (mulInvariantVectorField v) 0)
    (he : tangentHom (E := E) (F := F) f v = tangentHom (E := E) (F := F) g v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) = g (γ t) := by
  let w : AlgebraAtOne F H := tangentHom (E := E) (F := F) f v
  let w' : AlgebraAtOne F H := tangentHom (E := E) (F := F) g v
  have hw : w = w' := he
  have hfc : IsMIntegralCurveAt (I := Model F) (f ∘ γ) (mulInvariantVectorField w) 0 :=
    integralCurve_comp_hom f hf hγ
  have hgc : IsMIntegralCurveAt (I := Model F) (g ∘ γ) (mulInvariantVectorField w') 0 :=
    integralCurve_comp_hom g hg hγ
  have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    ((contMDiffAt_mulInvariantVectorField w).of_le
      (le_trans (by decide : (1 : ℕ∞ω) ≤ 2) le_minSmoothness))
    hfc (hw.symm ▸ hgc) (show (f ∘ γ) 0 = (g ∘ γ) 0 by simp [h₀])
  exact heq

private def adjointFixer (K : LieIdeal ℝ (AlgebraAtOne E G)) : Subgroup G where
  carrier := {g | ∀ w ∈ K, conjCLM (E := E) g w = w}
  one_mem' := by
    intro w _
    rw [conjCLM_one]
    rfl
  mul_mem' := by
    intro g h hg hh w hw
    change conjCLM (E := E) (g * h) w = w
    have eg : conjCLM (E := E) g w = w := hg w hw
    have eh : conjCLM (E := E) h w = w := hh w hw
    have e := congrArg (fun A : E →L[ℝ] E ↦ A w) (conjCLM_mul (E := E) g h)
    change conjCLM (E := E) (g * h) w =
      conjCLM (E := E) g (conjCLM (E := E) h w) at e
    exact e.trans ((congrArg (conjCLM (E := E) g) eh).trans eg)
  inv_mem' := by
    intro g hg w hw
    change conjCLM (E := E) g⁻¹ w = w
    exact (congrArg (conjCLM (E := E) g⁻¹) (hg w hw)).symm.trans
      (conjCLM_inv_apply (E := E) g w)

private theorem integralCurve_mem_fixer (K : LieIdeal ℝ (AlgebraAtOne E G))
    {γ : ℝ → G} (v : AlgebraAtOne E G) (h₀ : γ 0 = 1)
    (hγ : IsMIntegralCurveAt (I := Model E) γ (mulInvariantVectorField v) 0)
    (hv : ∀ w ∈ K, ⁅v, w⁆ = 0) : ∀ᶠ t in 𝓝 0, γ t ∈ adjointFixer K := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hγ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
  intro w hw
  let A : ℝ → E := fun t ↦ conjCLM (E := E) (γ t) w
  have hAD : ∀ y ∈ Metric.ball 0 r, HasFDerivAt A (0 : ℝ →L[ℝ] E) y := by
    intro y hy
    obtain ⟨B, hB, hBeq⟩ := adjoint_derivative (γ y) v w
    have hγy := hball hy
    have hc := hB.comp y hγy
    apply hasMFDerivAt_iff_hasFDerivAt.mp
    apply hc.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro a
    let t : ℝ := a
    let X : E := mulInvariantVectorField v (γ y)
    change B (t • X) = 0
    have hb : B (mulInvariantVectorField v (γ y)) = 0 := by
      have hh := hBeq
      rw [hv w hw] at hh
      exact hh.trans (map_zero _)
    exact (B.map_smul t _).trans (by rw [hb, smul_zero])
  have hconst : A t = A 0 :=
    (convex_ball (0 : ℝ) r).is_const_of_fderivWithin_eq_zero
      (fun y hy ↦ (hAD y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hAD y hy).hasFDerivWithinAt.fderivWithin
        ((Metric.isOpen_ball).uniqueDiffOn y hy)) ht (Metric.mem_ball_self hr)
  change A t = w
  refine hconst.trans ?_
  change conjCLM (E := E) (γ 0) w = w
  rw [h₀, conjCLM_one]
  rfl

variable [FiniteDimensional ℝ E] [ConnectedSpace G]

private theorem adjoint_fixes_center (g : G)
    (w : AlgebraAtOne E G) (hw : w ∈ LieAlgebra.center ℝ (AlgebraAtOne E G)) :
    conjCLM (E := E) g w = w := by
  let Z := LieAlgebra.center ℝ (AlgebraAtOne E G)
  have htop : adjointFixer Z = ⊤ := by
    apply subgroup_eq_top_of_tangent_curves (E := E)
    intro v
    let v' : AlgebraAtOne E G := v
    obtain ⟨γ, h₀, hγ⟩ := invariant_curve v'
    exact ⟨γ, h₀, integralCurve_contMDiff v' hγ, integralCurve_at_identity v' h₀ hγ,
      integralCurve_mem_fixer Z v' h₀ hγ
        (fun z hz ↦ (LieModule.mem_maxTrivSubmodule ℝ _ _ z).mp hz v')⟩
  exact (show g ∈ adjointFixer Z by rw [htop]; trivial) w hw

private theorem central_of_adjoint_trivial (g : G)
    (hg : ∀ v : E, conjCLM (E := E) g v = v) : g ∈ Subgroup.center G := by
  let f := conjugation g
  let k := MonoidHom.id G
  have htop : f.eqLocus k = ⊤ := by
    apply subgroup_eq_top_of_tangent_curves (E := E)
    intro v
    let v' : AlgebraAtOne E G := v
    obtain ⟨γ, h₀, hγ⟩ := invariant_curve v'
    have he : tangentHom (E := E) (F := E) f v =
        tangentHom (E := E) (F := E) k v :=
      (hg v).trans (congrArg (fun A : E →L[ℝ] E ↦ A v)
        (show tangentHom (E := E) (F := E) k = ContinuousLinearMap.id ℝ E from mfderiv_id)).symm
    exact ⟨γ, h₀, integralCurve_contMDiff v' hγ, integralCurve_at_identity v' h₀ hγ,
      integralCurve_eq_of_tangentHom_eq (smooth_conj g) contMDiff_id v' h₀ hγ he⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  have hx : x ∈ f.eqLocus k := by rw [htop]; trivial
  have he : g * x * g⁻¹ = x := hx
  calc x * g = (g * x * g⁻¹) * g := congrArg (fun y ↦ y * g) he.symm
       _ = g * x := by group

private theorem fixer_maps_onto (f : G →* H) (hf : ContMDiff (Model E) (Model F) ∞ f)
    (hsurj : Surjective f) (hr : IsReductive (AlgebraAtOne E G)) :
    (adjointFixer (tangentLieHom f hf).ker).map f = ⊤ := by
  letI : FiniteDimensional ℝ (AlgebraAtOne E G) := by
    change FiniteDimensional ℝ E
    infer_instance
  let K := (tangentLieHom f hf).ker
  let B := K.killingCompl
  let S := adjointFixer K
  have htop : f.ker ⊔ S = ⊤ := by
    apply subgroup_eq_top_of_tangent_curves (E := E)
    intro v
    let v' : AlgebraAtOne E G := v
    have hmem : v' ∈ K ⊔ B := by
      rw [killing_sup_eq_top hr K]
      exact LieSubmodule.mem_top v'
    obtain ⟨k, hk, b, hb, hkb⟩ := (LieSubmodule.mem_sup K B v').mp hmem
    obtain ⟨α, ha₀, ha⟩ := invariant_curve k
    obtain ⟨β, hb₀, hβ⟩ := invariant_curve b
    have hk' : tangentHom (E := E) (F := F) f k = 0 :=
      LieHom.mem_ker.mp hk
    have hconst : tangentHom (E := E) (F := F) (1 : G →* H) k = 0 := by
      have hD : tangentHom (E := E) (F := F) (1 : G →* H) = 0 := mfderiv_const
      exact congrArg (fun A : E →L[ℝ] F ↦ A k) hD
    have haK : ∀ᶠ t in 𝓝 0, α t ∈ f.ker :=
      integralCurve_eq_of_tangentHom_eq hf contMDiff_const k ha₀ ha (hk'.trans hconst.symm)
    have hbS := integralCurve_mem_fixer K b hb₀ hβ (killing_orthogonal_commutes hr K b hb)
    have he : (1 : ℝ →L[ℝ] ℝ).smulRight (k : E) +
        (1 : ℝ →L[ℝ] ℝ).smulRight (b : E) = (1 : ℝ →L[ℝ] ℝ).smulRight v := by
      have h' : (k : E) + (b : E) = v := hkb
      apply ContinuousLinearMap.ext
      intro t
      change t • (k : E) + t • (b : E) = t • v
      rw [← smul_add, h'] <;> rfl
    refine ⟨fun t ↦ α t * β t, by change α 0 * β 0 = 1; rw [ha₀, hb₀, one_mul],
      (integralCurve_contMDiff k ha).mul (integralCurve_contMDiff b hβ),
      he ▸ product_derivative (integralCurve_at_identity k ha₀ ha)
        (integralCurve_at_identity b hb₀ hβ) ha₀ hb₀, ?_⟩
    filter_upwards [haK, hbS] with t ht ht'
    exact (f.ker ⊔ S).mul_mem (Subgroup.mem_sup_left ht) (Subgroup.mem_sup_right ht')
  have hmap := congrArg (Subgroup.map f) htop
  rw [Subgroup.map_sup, Subgroup.map_ker_self, bot_sup_eq, Subgroup.map_top_of_surjective f hsurj] at hmap
  exact hmap

private theorem center_lift (f : G →* H) (hf : ContMDiff (Model E) (Model F) ∞ f)
    (hsurj : Surjective f) (hr : IsReductive (AlgebraAtOne E G)) :
    (Subgroup.center G).map f = Subgroup.center H := by
  apply le_antisymm
  · rintro h ⟨g, hg, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact (map_mul f x g).symm.trans
      ((congrArg f (Subgroup.mem_center_iff.mp hg x)).trans (map_mul f g x))
  · intro h hh
    letI : FiniteDimensional ℝ (AlgebraAtOne E G) := by
      change FiniteDimensional ℝ E
      infer_instance
    let L := AlgebraAtOne E G
    let K : LieIdeal ℝ L := (tangentLieHom f hf).ker
    let B : LieIdeal ℝ L := K.killingCompl
    let Z : LieIdeal ℝ L := LieAlgebra.center ℝ L
    have hmem : h ∈ (adjointFixer K).map f := by
      rw [fixer_maps_onto f hf hsurj hr]
      trivial
    obtain ⟨g, hg, rfl⟩ := hmem
    refine ⟨g, central_of_adjoint_trivial (E := E) g ?_, rfl⟩
    let a : L ≃ₗ⁅ℝ⁆ L := adjointLieEquiv g
    let D : L →ₗ⁅ℝ⁆ AlgebraAtOne F H := tangentLieHom f hf
    let δ : L →ₗ[ℝ] L := a.toLinearEquiv.toLinearMap - LinearMap.id
    have hh' : (fun x : H ↦ f g * x * (f g)⁻¹) = id := by
      funext x
      change f g * x * (f g)⁻¹ = x
      rw [← Subgroup.mem_center_iff.mp hh x, mul_assoc, mul_inv_cancel, mul_one]
    have hAd : conjCLM (E := F) (f g) = ContinuousLinearMap.id ℝ F := by
      unfold conjCLM
      rw [hh']
      exact mfderiv_id
    have hD (u : L) : D (a u) = D u := by
      have he := tangentHom_conj f hf g (u : E)
      rw [hAd] at he
      exact he
    have hK (u : L) : δ u ∈ K := by
      apply LieHom.mem_ker.mpr
      change D (a u - u) = 0
      rw [map_sub, hD, sub_self]
    have hB {u : L} (hu : u ∈ B) : a u ∈ B := by
      apply (LieIdeal.mem_killingCompl ℝ L K).mpr
      intro y hy
      obtain ⟨x, rfl⟩ := a.surjective y
      have hx : x ∈ K :=
        LieHom.mem_ker.mpr ((hD x).symm.trans (LieHom.mem_ker.mp hy))
      change killingForm ℝ L (a x) (a u) = 0
      rw [LieAlgebra.killingForm_of_equiv_apply]
      exact (LieIdeal.mem_killingCompl ℝ L K).mp hu x hx
    have hδZ (x : L) : δ x ∈ Z := by
      have hx : x ∈ K ⊔ B := by
        rw [killing_sup_eq_top hr K]
        exact LieSubmodule.mem_top x
      obtain ⟨u, hu, v, hv, rfl⟩ := (LieSubmodule.mem_sup _ _ x).mp hx
      have hau : a u = u := hg u hu
      have hδu : δ u = 0 := sub_eq_zero.mpr hau
      rw [map_add, hδu, zero_add]
      exact killing_inf_le_center hr K
        ⟨hK v, show a v - v ∈ B from B.sub_mem (hB hv) hv⟩
    have hδZ₀ (x : L) (hx : x ∈ Z) : δ x = 0 :=
      sub_eq_zero.mpr (adjoint_fixes_center g x hx)
    have hδbr (x y : L) : δ ⁅x, y⁆ = 0 := by
      have hx : a x = x + δ x := by change _ = x + (a x - x); abel
      have hy : a y = y + δ y := by change _ = y + (a y - y); abel
      have hcx := (LieModule.mem_maxTrivSubmodule ℝ L L (δ x)).mp (hδZ x)
      have hcy := (LieModule.mem_maxTrivSubmodule ℝ L L (δ y)).mp (hδZ y)
      change a ⁅x, y⁆ - ⁅x, y⁆ = 0
      rw [a.map_lie, hx, hy, add_lie, lie_add, hcy, add_zero, ← lie_skew (δ x) (y + δ y),
        hcx, neg_zero, add_zero, sub_self]
    have hderived : (⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ : LieIdeal ℝ L).toSubmodule ≤ δ.ker := by
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
      apply Submodule.span_le.mpr
      rintro _ ⟨x, _, y, _, rfl⟩
      exact hδbr x y
    intro x
    let x' : L := x
    have hx : x' ∈ ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ ⊔ Z := by
      rw [commutator_sup_center hr]
      exact LieSubmodule.mem_top x'
    obtain ⟨u, hu, z, hz, he⟩ := (LieSubmodule.mem_sup _ _ x').mp hx
    have hzero : δ x' = 0 := by
      rw [← he, map_add, show δ u = 0 from hderived hu, hδZ₀ z hz, add_zero]
    exact sub_eq_zero.mp hzero

end CenterLift

theorem OMA.solution : type_of% @OMA.S_mo_511248.main := by
  intro d e G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG hH f hf hsurj
  exact center_lift f hf hsurj hG

