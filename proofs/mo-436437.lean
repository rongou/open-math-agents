import OMAStatements.S_mo_436437

-- Crux. For every pair of open sets U,V in R², every smooth local diffeomorphism
-- f with source in U and target in V, every smooth real gauge g on the source,
-- and every pair of smooth real one-forms A on U and B on V satisfying
-- B(f(x))(Df(x)v) = A(x)(v) + Dg(x)v for every source point x and vector v,
-- one has dB(f(x))(Df(x)v,Df(x)w) = dA(x)(v,w) for every source point x
-- and every pair of vectors v,w in R².

open scoped Manifold ContDiff
open Set TopologicalSpace ContinuousAlternatingMap
open OMA.S_mo_436437

universe u v

private abbrev Coeff := ULift.{u} ℝ
private abbrev RGroup := ULift.{v} (Multiplicative ℝ)

private def groupReal : RGroup.{v} ≃ₜ ℝ :=
  (Homeomorph.ulift (X := Multiplicative ℝ)).trans (Homeomorph.refl ℝ)

private def groupChart : RGroup.{v} ≃ₜ Coeff.{u} :=
  groupReal.trans (ContinuousLinearEquiv.ulift : Coeff.{u} ≃L[ℝ] ℝ).toHomeomorph.symm

private theorem chart_mul (a b : RGroup.{v}) :
    groupChart.{u,v} (a * b) = groupChart.{u,v} a + groupChart.{u,v} b := rfl

private theorem chart_inv (a : RGroup.{v}) :
    groupChart.{u,v} a⁻¹ = -groupChart.{u,v} a := rfl

local instance : FiniteDimensional ℝ Coeff.{u} :=
  FiniteDimensional.of_surjective
    (ContinuousLinearEquiv.ulift : Coeff.{u} ≃L[ℝ] ℝ).symm.toLinearEquiv.toLinearMap
    (ContinuousLinearEquiv.ulift : Coeff.{u} ≃L[ℝ] ℝ).symm.surjective

local instance : T2Space RGroup.{v} := groupReal.isEmbedding.t2Space
local instance : SecondCountableTopology RGroup.{v} := groupReal.isEmbedding.secondCountableTopology

noncomputable local instance : ChartedSpace Coeff.{u} RGroup.{v} :=
  groupChart.{u,v}.isOpenEmbedding.singletonChartedSpace

private theorem chart_smooth :
    ContMDiff 𝓘(ℝ, Coeff.{u}) 𝓘(ℝ, Coeff.{u}) ∞ groupChart.{u,v} :=
  contMDiff_isOpenEmbedding groupChart.isOpenEmbedding

local instance : LieGroup 𝓘(ℝ, Coeff.{u}) ∞ RGroup.{v} := by
  refine { compatible := ?_, contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · exact (groupChart.{u,v}.isOpenEmbedding.isManifold_singleton
      (I := 𝓘(ℝ, Coeff.{u})) (n := ∞)).compatible
  · apply ContMDiff.of_comp_isOpenEmbedding groupChart.{u,v}.isOpenEmbedding
    change ContMDiff _ _ ∞ (fun p : RGroup.{v} × RGroup.{v} => groupChart.{u,v} (p.1 * p.2))
    simp only [chart_mul]
    exact (chart_smooth.comp contMDiff_fst).add (chart_smooth.comp contMDiff_snd)
  · apply ContMDiff.of_comp_isOpenEmbedding groupChart.{u,v}.isOpenEmbedding
    change ContMDiff _ _ ∞ (fun g : RGroup.{v} => groupChart.{u,v} g⁻¹)
    simp only [chart_inv]
    exact contDiff_neg.contMDiff.comp chart_smooth

namespace OMA
namespace AbelianConnection

private abbrev X := Coordinates 2
private abbrev Form (k : ℕ) := X [⋀^Fin k]→L[ℝ] Coeff.{u}

private theorem group_extChart (g : RGroup.{v}) :
    ⇑(extChartAt 𝓘(ℝ, Coeff.{u}) g) = groupChart.{u,v} := rfl

private theorem group_extChart_symm (g : RGroup.{v}) :
    ⇑(extChartAt 𝓘(ℝ, Coeff.{u}) g).symm = groupChart.{u,v}.symm := by
  funext y
  apply groupChart.{u,v}.injective
  rw [Homeomorph.apply_symm_apply]
  exact groupChart.{u,v}.isOpenEmbedding.toOpenPartialHomeomorph_right_inv
    groupChart.{u,v} (groupChart.{u,v}.surjective y)

private theorem gauge_derivative {g : X → RGroup.{v}} {S : Set X} {x : X}
    (hg : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, Coeff.{u}) ∞ g S) (hx : x ∈ S) :
    (mfderivWithin 𝓘(ℝ, X) 𝓘(ℝ, Coeff.{u}) g S x : X →L[ℝ] Coeff.{u}) =
      fderivWithin ℝ (fun z => groupChart.{u,v} (g z)) S x := by
  have hd := (hg x hx).mdifferentiableWithinAt (by simp)
  simp only [mfderivWithin, hd, if_true, writtenInExtChartAt, group_extChart,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    preimage_id_eq, modelWithCornersSelf_coe, range_id, inter_univ, Function.comp_def, id_eq]
  exact @if_pos True _ True.intro _ _ _

private theorem push_real (g : RGroup.{v}) (dg : X →L[ℝ] Coeff.{u}) (v : X) (a : Coeff.{u}) :
    pushGauge g dg v a = dg v + a := by
  have hs : ContMDiff 𝓘(ℝ, Coeff.{u}) 𝓘(ℝ, Coeff.{u}) ∞ (fun h : RGroup.{v} => h * g⁻¹) :=
    contMDiff_id.mul contMDiff_const
  have hd := (hs g).mdifferentiableAt (by simp)
  have h₁ : (mfderiv 𝓘(ℝ, Coeff.{u}) 𝓘(ℝ, Coeff.{u}) (fun h : RGroup.{v} => h * g⁻¹) g) =
      ContinuousLinearMap.id ℝ Coeff.{u} := by
    simp only [mfderiv, hd, if_true, writtenInExtChartAt, group_extChart, group_extChart_symm,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, Function.comp_def,
      chart_mul, Homeomorph.apply_symm_apply]
    exact ((hasFDerivAt_id (𝕜 := ℝ) (groupChart.{u,v} g)).add_const (groupChart.{u,v} g⁻¹)).fderiv
  have he : (fun h : RGroup.{v} => g * h * g⁻¹) = id := funext fun h => by
    simp [mul_comm g h, mul_assoc]
  have h₂ : (mfderiv 𝓘(ℝ, Coeff.{u}) 𝓘(ℝ, Coeff.{u}) (fun h : RGroup.{v} => g * h * g⁻¹) 1) =
      ContinuousLinearMap.id ℝ Coeff.{u} := by
    rw [he, mfderiv_id]
    rfl
  simp only [pushGauge, h₁, h₂]
  rfl

private theorem push_chart {g : X → RGroup.{v}} {S : Set X} {x : X}
    (hg : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, Coeff.{u}) ∞ g S) (hx : x ∈ S)
    (v : X) (a : Coeff.{u}) :
    pushGauge (g x) (mfderivWithin 𝓘(ℝ, X) 𝓘(ℝ, Coeff.{u}) g S x) v a =
      fderivWithin ℝ (fun z => groupChart.{u,v} (g z)) S x v + a := by
  erw [push_real]
  exact congrArg (fun L : X →L[ℝ] Coeff.{u} => L v + a) (gauge_derivative hg hx)

private noncomputable def toForm : (X →L[ℝ] Coeff.{u}) ≃ₗᵢ[ℝ] Form.{u} 1 :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := X) (F := Coeff.{u}) (0 : Fin 1)

private theorem smooth_toForm : ContDiff ℝ ∞ (fun L : X →L[ℝ] Coeff.{u} => toForm.{u} L) :=
  LinearIsometryEquiv.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Coeff.{u}) (F := Form.{u} 1) toForm.{u}

private noncomputable def verticalForm {U : Opens X} (A : LocalConnections Coeff.{u} U) (x : X) :
    Form.{u} 1 := toForm (extendByZero U A.vertical x)

private theorem smooth_verticalForm {U : Opens X} (A : LocalConnections Coeff.{u} U) :
    ContDiffOn ℝ ∞ (verticalForm A) U :=
  smooth_toForm.comp_contDiffOn A.smoothVertical

private noncomputable def curvature {U : Opens X} (A : LocalConnections Coeff.{u} U) (x : X) :
    Form.{u} 2 := extDerivWithin (verticalForm A) U x

private theorem curvature_natural {U V : Opens X}
    {A : LocalConnections Coeff.{u} U} {B : LocalConnections Coeff.{u} V}
    {f : OpenPartialHomeomorph X X} {g : X → RGroup.{v}}
    {hU : f.source ⊆ U} {hV : f.target ⊆ V}
    (hf : ContDiffOn ℝ ∞ f f.source) (hg : ContMDiffOn 𝓘(ℝ, X) 𝓘(ℝ, Coeff.{u}) ∞ g f.source)
    (h : RelatedInputs A B f g hU hV)
    {x : X} (hx : x ∈ f.source) :
    (curvature B (f x)).compContinuousLinearMap (fderivWithin ℝ f f.source x) =
      curvature A x := by
  let gR : X → Coeff.{u} := fun y => groupChart.{u,v} (g y)
  have hgs : ContDiffOn ℝ ∞ gR f.source := contMDiffOn_iff_contDiffOn.mp (chart_smooth.comp_contMDiffOn hg)
  let g₀ : X → Form.{u} 0 := fun y => constOfIsEmpty ℝ X (Fin 0) (gR y)
  have h₀ : ContDiffOn ℝ ∞ g₀ f.source :=
    (constOfIsEmptyLIE ℝ X Coeff.{u} (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
      |>.comp_contDiffOn hgs
  have hs := f.open_source.uniqueDiffOn (𝕜 := ℝ)
  have hmem : x ∈ closure (interior f.source) := by
    rw [f.open_source.interior_eq]
    exact subset_closure hx
  have hmap : MapsTo f f.source (V : Set X) := fun y hy => hV (f.map_source hy)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hpb := extDerivWithin_pullback
    («ω» := verticalForm B) (f := (f : X → X)) (s := f.source) (t := (V : Set X))
    ((smooth_verticalForm B (f x) (hmap hx)).differentiableWithinAt (by simp))
    (hf x hx) h2 hs hmem hx hmap
  have hform : EqOn
      (fun y => (verticalForm B (f y)).compContinuousLinearMap (fderivWithin ℝ f f.source y))
      (fun y => verticalForm A y + extDerivWithin g₀ f.source y) f.source := by
    intro y hy
    apply ContinuousAlternatingMap.ext
    intro m
    dsimp only [g₀]
    rw [extDerivWithin_constOfIsEmpty gR (hs y hy)]
    have hv := (h y hy (m 0) 0).2
    erw [push_chart hg hy] at hv
    simp only [compContinuousLinearMap_apply, verticalForm, toForm, ofSubsingletonLIE_apply,
      ofSubsingleton_apply_apply, extendByZero, ContinuousAlternatingMap.add_apply,
      Function.comp_apply]
    rw [dif_pos (show f y ∈ V from hmap hy), dif_pos (show y ∈ U from hU hy)]
    exact hv.trans (add_comm _ _)
  have hD : ContDiffOn ℝ ∞ (extDerivWithin g₀ f.source) f.source :=
    (alternatizeUncurryFinCLM ℝ X Coeff.{u}).contDiff.comp_contDiffOn
      (h₀.fderivWithin hs (by simp))
  have hzero := extDerivWithin_extDerivWithin_apply (h₀ x hx)
    h2 hs hmem hx
  calc
    _ = extDerivWithin
        (fun y => (verticalForm B (f y)).compContinuousLinearMap (fderivWithin ℝ f f.source y))
        f.source x := hpb.symm
    _ = extDerivWithin (fun y => verticalForm A y + extDerivWithin g₀ f.source y) f.source x :=
      extDerivWithin_congr' hform hx
    _ = extDerivWithin (verticalForm A) f.source x := by
      rw [extDerivWithin_fun_add (hs x hx)
        ((smooth_verticalForm A x (hU hx)).differentiableWithinAt (by simp) |>.mono hU)
        ((hD x hx).differentiableWithinAt (by simp)), hzero, add_zero]
    _ = curvature A x := by
      unfold curvature extDerivWithin
      rw [fderivWithin_of_isOpen f.open_source hx, fderivWithin_of_isOpen U.isOpen (hU hx)]

private noncomputable def curryForm :
    Form.{u} 2 →L[ℝ] X →L[ℝ] X →L[ℝ] Coeff.{u} :=
  (ContinuousLinearMap.compL ℝ X (Form.{u} 1) (X →L[ℝ] Coeff.{u})
    toForm.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (curryLeftLI (𝕜 := ℝ) (E := X) (F := Coeff.{u}) (n := 1)).toContinuousLinearMap

private theorem curryForm_apply (c : Form.{u} 2) (v w : X) :
    curryForm c v w = c ![v, w] := by
  have he := toForm.apply_symm_apply (c.curryLeft v)
  have hm := congrArg (fun l : Form.{u} 1 => l (fun _ => w)) he
  simpa [curryForm, toForm, show Matrix.vecCons v (fun _ : Fin 1 => w) = ![v, w] by
    funext i
    fin_cases i <;> rfl] using hm

private noncomputable def correctionCLM :
    Form.{u} 2 →L[ℝ] X →L[ℝ] (X [×1]→L[ℝ] Coeff.{u}) :=
  (ContinuousLinearMap.compL ℝ X (Form.{u} 1) (X [×1]→L[ℝ] Coeff.{u})
    (toContinuousMultilinearMapCLM ℝ)).comp
    (curryLeftLI (𝕜 := ℝ) (E := X) (F := Coeff.{u}) (n := 1)).toContinuousLinearMap

private noncomputable def correction (k : Fin 2) :
    Form.{u} 2 →L[ℝ] X →L[ℝ] (X [×k.val]→L[ℝ] Coeff.{u}) :=
  if h : k = 1 then h.symm ▸ correctionCLM else 0

private theorem correction_zero (c : Form.{u} 2) (v : X) :
    correction 0 c v = 0 := by simp [correction]

private theorem correction_one (c : Form.{u} 2) (v : X) (m : Fin 1 → X) :
    correction 1 c v m = curryForm c v (m 0) := by
  rw [curryForm_apply]
  simp only [correction, dif_pos rfl, correctionCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, LinearIsometry.coe_toContinuousLinearMap,
    curryLeftLI_apply]
  change c (Matrix.vecCons v m) = c ![v, m 0]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem smooth_curvature {U : Opens X} (A : LocalConnections Coeff.{u} U) :
    ContDiffOn ℝ ∞ (curvature A) U :=
  (alternatizeUncurryFinCLM ℝ X Coeff.{u}).contDiff.comp_contDiffOn
    ((smooth_verticalForm A).fderivWithin U.isOpen.uniqueDiffOn (by simp))

private theorem smooth_family_curvature
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {D : Opens T} {U : Opens X} (A : D → LocalConnections Coeff.{u} U)
    (hA : SmoothFamily D U (fun t => (A t).vertical)) :
    SmoothFamily D U (fun t x => curvature (A t) x) := by
  let S : Set (T × X) := (D : Set T) ×ˢ (U : Set X)
  let F : T × X → Form.{u} 1 := fun z =>
    toForm (extendByZero D (fun t => extendByZero U (A t).vertical z.2) z.1)
  have hS : IsOpen S := D.isOpen.prod U.isOpen
  have hF : ContDiffOn ℝ ∞ F S :=
    smooth_toForm.comp_contDiffOn hA
  let i := ContinuousLinearMap.inr ℝ T X
  let L : ((T × X) →L[ℝ] Form.{u} 1) →L[ℝ] (X →L[ℝ] Form.{u} 1) :=
    (ContinuousLinearMap.compL ℝ X (T × X) (Form.{u} 1)).flip i
  apply ((alternatizeUncurryFinCLM ℝ X Coeff.{u}).comp L).contDiff.comp_contDiffOn
    (hF.fderivWithin hS.uniqueDiffOn (by simp)) |>.congr
  rintro ⟨t, x⟩ (h : t ∈ D ∧ x ∈ U)
  rcases h with ⟨ht, hx⟩
  change extendByZero D (fun t => extendByZero U (fun z => curvature (A t) z) x) t = _
  simp only [extendByZero, dif_pos ht, dif_pos hx, curvature]
  change alternatizeUncurryFin (fderivWithin ℝ (verticalForm (A ⟨t, ht⟩)) U x) =
    alternatizeUncurryFin ((fderivWithin ℝ F S (t, x)).comp i)
  congr 1
  have he : EqOn (verticalForm (A ⟨t, ht⟩)) (fun z => F (t, z)) U := by
    intro z hz
    simp [verticalForm, F, extendByZero, ht, hz]
  rw [fderivWithin_congr he (he hx)]
  have hi : HasFDerivAt (fun z : X => (t, z)) i x := by
    change HasFDerivAt (fun z : X => (t, id z))
      ((0 : X →L[ℝ] T).prod (ContinuousLinearMap.id ℝ X)) x
    exact (hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)
  have hMaps : MapsTo (fun z : X => (t, z)) (U : Set X) S := fun z hz => ⟨ht, hz⟩
  exact (((hF (t, x) ⟨ht, hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp
    x hi.hasFDerivWithinAt hMaps).fderivWithin (U.isOpen.uniqueDiffWithinAt hx)

private theorem smooth_shift {S : Set X} {f : X → X}
    (hf : ContDiffOn ℝ ∞ f S) (x : X) (L : X →L[ℝ] Coeff.{u}) :
    ContDiffOn ℝ ∞ (fun z => L (f z - f x)) S :=
  L.contDiff.comp_contDiffOn (hf.sub contDiffOn_const)

private theorem shift_jet {S : Set X} (hS : IsOpen S) {x : X} (hx : x ∈ S)
    {f : X → X} (hf : ContDiffOn ℝ ∞ f S)
    (c : Form.{u} 2) (v : X) (L : X →L[ℝ] Coeff.{u})
    (hL : L.comp (fderivWithin ℝ f S x) = curryForm c v) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => L (f z - f x)) S x = correction k c v := by
  have hu := hS.uniqueDiffWithinAt (𝕜 := ℝ) hx
  fin_cases k
  · change iteratedFDerivWithin ℝ 0 (fun z => L (f z - f x)) S x = correction 0 c v
    rw [correction_zero]
    ext m
    simp
  · have hd : HasFDerivWithinAt (fun z => L (f z - f x))
        (L.comp (fderivWithin ℝ f S x)) S x :=
      L.hasFDerivAt.comp_hasFDerivWithinAt x
        (((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt.sub_const (f x))
    apply ContinuousMultilinearMap.ext
    intro m
    change iteratedFDerivWithin ℝ 1 (fun z => L (f z - f x)) S x m = correction 1 c v m
    rw [iteratedFDerivWithin_one_apply hu, hd.fderivWithin hu, hL, correction_one]

private theorem identity_shift_jet {S : Set X} (hS : IsOpen S) {x : X} (hx : x ∈ S)
    (c : Form.{u} 2) (v : X) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => curryForm c v (z - x)) S x = correction k c v :=
  shift_jet hS hx (f := id) contDiff_id.contDiffOn c v (curryForm c v)
    (by rw [fderivWithin_id (hS.uniqueDiffWithinAt hx), ContinuousLinearMap.comp_id]) k

private theorem firstJets_add {S : Set X} (hS : IsOpen S) {x : X} (hx : x ∈ S)
    {a b : X → Coeff.{u}} (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => a z + b z) S x =
      iteratedFDerivWithin ℝ k.val a S x + iteratedFDerivWithin ℝ k.val b S x := by
  have hk : (k.val : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (k.val : ℕ∞) ≤ ⊤ from le_top)
  exact fun_iteratedFDerivWithin_add_apply (i := k.val)
    ((ha x hx).of_le hk) ((hb x hx).of_le hk) hS.uniqueDiffOn hx

private theorem firstJets_sub {S : Set X} (hS : IsOpen S) {x : X} (hx : x ∈ S)
    {a b : X → Coeff.{u}} (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) (k : Fin 2) :
    iteratedFDerivWithin ℝ k.val (fun z => a z - b z) S x =
      iteratedFDerivWithin ℝ k.val a S x - iteratedFDerivWithin ℝ k.val b S x := by
  have hk : (k.val : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (show (k.val : ℕ∞) ≤ ⊤ from le_top)
  exact fun_iteratedFDerivWithin_sub_apply (i := k.val)
    ((ha x hx).of_le hk) ((hb x hx).of_le hk) hS.uniqueDiffOn hx

private noncomputable def shifted {U : Opens X}
    (A : LocalConnections Coeff.{u} U) (L : LiftCoefficients Coeff.{u} 1 1 U) : LiftCoefficients Coeff.{u} 1 1 U where
  base := L.base
  gauge k x := L.gauge k x + correction k (curvature A x)
  smoothBase := L.smoothBase
  smoothGauge k := by
    refine ((L.smoothGauge k).add
      ((correction k).contDiff.comp_contDiffOn (smooth_curvature A))).congr ?_
    intro x hx
    change x ∈ U at hx
    simp only [extendByZero, dif_pos hx, Function.comp_apply]
  realizes x v := by
    obtain ⟨ξ, a, hξ, ha, hξ₀, hξJ, haJ⟩ := L.realizes x v
    let b : X → Coeff.{u} := fun z => curryForm (curvature A x) v (z - x)
    have hb : ContDiffOn ℝ ∞ b U :=
      smooth_shift (f := id) contDiff_id.contDiffOn (x : X) (curryForm (curvature A x) v)
    refine ⟨ξ, fun z => a z + b z, hξ, ha.add hb, hξ₀, hξJ, fun k => ?_⟩
    rw [firstJets_add U.isOpen x.property ha hb, haJ k,
      identity_shift_jet U.isOpen x.property (curvature A x) v k]
    rfl

private theorem shifted_natural
    (L : ∀ U : Opens X, LocalConnections Coeff.{u} U → LiftCoefficients Coeff.{u} 1 1 U)
    (hL : IsGaugeNatural RGroup.{v} L) :
    IsGaugeNatural RGroup.{v} (fun U A => shifted A (L U A)) := by
  constructor
  · intro U V A B f g hU hV hf hfi hg hAB x hx v ξ a hξ ha hξJ haJ
    let y : X := f x
    let df := fderivWithin ℝ f f.source x
    let δ := curryForm (curvature B y) (df v)
    let b : X → Coeff.{u} := fun z => δ (f z - f x)
    let a₀ : X → Coeff.{u} := fun z => a z - b z
    have hy : y ∈ f.target := f.map_source hx
    have hb := smooth_shift hf x δ
    have hc := curvature_natural hf hg hAB hx
    have hd : δ.comp df = curryForm (curvature A x) v := by
      apply ContinuousLinearMap.ext
      intro w
      change curryForm (curvature B y) (df v) (df w) = curryForm (curvature A x) v w
      rw [curryForm_apply, curryForm_apply, ← hc, compContinuousLinearMap_apply]
      congr 1
      funext i
      fin_cases i <;> rfl
    have ha₀ : ContDiffOn ℝ ∞ a₀ f.source := ha.sub hb
    have ha₀J : ∀ k : Fin 2, iteratedFDerivWithin ℝ k.val a₀ f.source x =
        (L U A).gauge k ⟨x, hU hx⟩ v := by
      intro k
      change iteratedFDerivWithin ℝ k.val (fun z => a z - b z) f.source x = _
      rw [firstJets_sub f.open_source hx ha hb, haJ k,
        shift_jet f.open_source hx hf (curvature A x) v δ hd k]
      change (L U A).gauge k ⟨x, hU hx⟩ v + correction k (curvature A x) v
        - correction k (curvature A x) v = _
      exact add_sub_cancel_right _ _
    obtain ⟨hbase, hgauge⟩ :=
      hL.1 U V A B f g hU hV hf hfi hg hAB x hx v ξ a₀ hξ ha₀ hξJ ha₀J
    let b' : X → Coeff.{u} := fun z => δ (z - y)
    let push : (X → Coeff.{u}) → X → Coeff.{u} := fun a z =>
      pushGauge (g (f.symm z)) (mfderivWithin 𝓘(ℝ, X) 𝓘(ℝ, Coeff.{u}) g f.source (f.symm z))
        (ξ (f.symm z)) (a (f.symm z))
    have hb' : ContDiffOn ℝ ∞ b' f.target :=
      smooth_shift (f := id) contDiff_id.contDiffOn y δ
    have hp : ContDiffOn ℝ ∞ (push a₀) f.target := by
      let gR : X → Coeff.{u} := fun z => groupChart.{u,v} (g z)
      have hgs : ContDiffOn ℝ ∞ gR f.source := contMDiffOn_iff_contDiffOn.mp (chart_smooth.comp_contMDiffOn hg)
      have hgm := hgs.fderivWithin f.open_source.uniqueDiffOn (m := ∞) (by simp)
      have hm : MapsTo f.symm f.target f.source := fun z hz => f.symm.map_source hz
      refine (((hgm.clm_apply hξ).add ha₀).comp hfi hm).congr ?_
      intro z hz
      dsimp only [push]
      erw [push_chart hg (f.symm.map_source hz)]
      rfl
    have heq : EqOn (push a) (fun z => push a₀ z + b' z) f.target := by
      intro z hz
      dsimp only [push]
      erw [push_real, push_real]
      dsimp only [a₀, b, b']
      rw [f.right_inv hz]
      abel
    refine ⟨hbase, fun k => ?_⟩
    change iteratedFDerivWithin ℝ k.val (push a) f.target y =
      (shifted B (L V B)).gauge k ⟨y, hV hy⟩ (df v)
    rw [iteratedFDerivWithin_congr heq hy, firstJets_add f.open_target hy hp hb',
      hgauge k, identity_shift_jet f.open_target hy (curvature B y) (df v) k]
    rfl
  · intro p D U A hΓ hA
    obtain ⟨hbase, hgauge⟩ := hL.2 p D U A hΓ hA
    refine ⟨hbase, fun k => ?_⟩
    have hF := smooth_family_curvature A hA
    refine ((hgauge k).add ((correction k).contDiff.comp_contDiffOn hF)).congr ?_
    rintro ⟨t, x⟩ (h : t ∈ D ∧ x ∈ U)
    rcases h with ⟨ht, hx⟩
    simp [extendByZero, ht, hx, shifted]

private noncomputable def firstCoordinate : X →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 0

private noncomputable def secondCoordinate : X →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 1

private noncomputable def sampleVertical : X →L[ℝ] X →L[ℝ] Coeff.{u} :=
  firstCoordinate.smulRight (secondCoordinate.smulRight (ULift.up (1 : ℝ)))

private noncomputable def sample : LocalConnections Coeff.{u} (⊤ : Opens X) where
  christoffel := fun _ => 0
  vertical := fun x => sampleVertical.{u} (x : X)
  smoothChristoffel := by
    refine (contDiffOn_const (c := (0 : X →L[ℝ] X →L[ℝ] X))).congr ?_
    intro x hx
    simp [extendByZero]
  smoothVertical := by
    refine sampleVertical.{u}.contDiff.contDiffOn.congr ?_
    intro x hx
    simp [extendByZero]
  symmetric _ _ _ := rfl

private theorem sample_curvature (v w : X) :
    curvature sample.{u} 0 ![v, w] =
      firstCoordinate v • (secondCoordinate w • (ULift.up (1 : ℝ) : Coeff.{u})) -
        firstCoordinate w • (secondCoordinate v • (ULift.up (1 : ℝ) : Coeff.{u})) := by
  let L := toForm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    sampleVertical.{u}
  have he : EqOn (verticalForm sample) L (⊤ : Opens X) := by
    intro x hx
    simp [verticalForm, sample, L, extendByZero]
  unfold curvature
  rw [extDerivWithin_congr' he (by simp : (0 : X) ∈ (⊤ : Opens X))]
  simp only [Opens.coe_top, extDerivWithin_univ, extDeriv, L.fderiv]
  simp [alternatizeUncurryFin_apply, Fin.sum_univ_two, Fin.removeNth, L, toForm, sampleVertical, sub_eq_add_neg]

private theorem counterexample :
    ¬ ∃! L : ∀ U : Opens X, LocalConnections Coeff.{u} U → LiftCoefficients Coeff.{u} 1 1 U,
      IsGaugeNatural RGroup.{v} L := by
  rintro ⟨L, hL, hunique⟩
  have he := hunique (fun U A => shifted A (L U A)) (shifted_natural L hL)
  let x : (⊤ : Opens X) := ⟨0, by simp⟩
  let v : X := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  let w : X := PiLp.single 2 (1 : Fin 2) (1 : ℝ)
  have he' := congrArg
    (fun K : ∀ U : Opens X, LocalConnections Coeff.{u} U → LiftCoefficients Coeff.{u} 1 1 U =>
      (K ⊤ sample).gauge 1 x v (fun _ => w)) he
  change (L ⊤ sample).gauge 1 x v (fun _ => w) +
      correction 1 (curvature sample 0) v (fun _ => w) =
      (L ⊤ sample).gauge 1 x v (fun _ => w) at he'
  rw [correction_one, curryForm_apply, sample_curvature] at he'
  have hvw :
      firstCoordinate v • (secondCoordinate w • (ULift.up (1 : ℝ) : Coeff.{u})) -
        firstCoordinate w • (secondCoordinate v • (ULift.up (1 : ℝ) : Coeff.{u})) =
          ULift.up (1 : ℝ) := by
    simp [firstCoordinate, secondCoordinate, v, w]
  rw [hvw] at he'
  have hreal := congrArg ULift.down he'
  change _ + (1 : ℝ) = _ at hreal
  linarith

end AbelianConnection
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436437.main) := by
  intro h
  exact OMA.AbelianConnection.counterexample (h 2 (ULift ℝ) (ULift (Multiplicative ℝ)) 1 1 le_rfl)
