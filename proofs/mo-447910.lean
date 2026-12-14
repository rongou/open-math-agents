import OMAStatements.S_mo_447910
import Mathlib

/-!
The spectrum of the concrete algebra L∞ is extremally disconnected: given an
open set, take the essential union of the supports of functions supported in
that open set. Its characteristic function represents the clopen closure.
For a dense open subset of the interval of measure less than one, its
characteristic function gives a proper clopen part of the spectrum still
projecting onto the whole interval. Gleason's projectivity theorem yields a
continuous lift into this clopen part. Pullback fixes all continuous
functions from the interval and sends the chosen projection to one.
-/


namespace OMA.S_mo_447910
universe u

/-- A proper clopen subset that still maps onto the entire base yields an
endomorphism of continuous functions fixing every pullback from the base. -/
theorem endomorphism_of_clopen_cover {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]
    [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] [CompactSpace B] [T2Space B]
    (p : C(X,B)) (K : Set X) (hK : IsClopen K) (proper : ∃ x, x ∉ K)
    (onto : Function.Surjective (fun y : K => p y)) :
    ∃ F : C(X,ℂ) →⋆ₐ[ℂ] C(X,ℂ), (∀ g : C(B,ℂ), F (g.comp p) = g.comp p) ∧
      F ≠ StarAlgHom.id ℂ C(X,ℂ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  obtain ⟨l,hl,eq⟩ := CompactT2.ExtremallyDisconnected.projective
    p.continuous (p.continuous.comp continuous_subtype_val) onto
  let f : C(X,X) := ⟨fun x => (l x).val, continuous_subtype_val.comp hl⟩
  let F := ContinuousMap.compStarAlgHom' ℂ ℂ f
  refine ⟨F, ?_, ?_⟩
  · intro g
    ext x
    exact congrArg g (congrFun eq x)
  · obtain ⟨x,hx⟩ := proper
    let e : C(X,ℂ) := (LocallyConstant.charFn ℂ hK).toContinuousMap
    intro he
    have h := congrArg (fun T : C(X,ℂ) →⋆ₐ[ℂ] C(X,ℂ) => (T e) x) he
    change LocallyConstant.charFn ℂ hK (l x).val = LocallyConstant.charFn ℂ hK x at h
    rw [(LocallyConstant.charFn_eq_one _ _ _).mpr (l x).property,
        (LocallyConstant.charFn_eq_zero _ _ _).mpr hx] at h
    exact one_ne_zero h

end OMA.S_mo_447910

open Set MeasureTheory

namespace OMA.S_mo_447910

theorem exists_dense_open_small : ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧
    0 < volume (Icc (0 : ℝ) 1 \ U) := by
  let R : Set ℝ := range ((↑) : ℚ → ℝ)
  have hR : volume R = 0 := (countable_range _).measure_zero _
  obtain ⟨U,hu,hopen,hsmall⟩ := R.exists_isOpen_lt_of_lt (μ := volume) 1 (by simp [hR])
  refine ⟨U, hopen, Rat.denseRange_cast.mono hu, ?_⟩
  have hull := measure_inter_add_sdiff (μ := volume) (Icc (0 : ℝ) 1) hopen.measurableSet
  have h1 : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  by_contra! h
  have hz : volume (Icc (0 : ℝ) 1 \ U) = 0 := le_antisymm h bot_le
  rw [hz, add_zero, h1] at hull
  exact (not_le_of_gt hsmall) (hull ▸ measure_mono (inter_subset_right (s := Icc (0 : ℝ) 1) (t := U)))

end OMA.S_mo_447910

namespace OMA.LinfRepresentation

open MeasureTheory OMA.S_mo_447910
open Set
open scoped unitInterval

noncomputable abbrev A := Lp ℂ ⊤ μ
abbrev B := Set.Icc (0 : ℝ) 1

/-- An algebraic Gelfand representation compatible with ordinary continuous functions. -/
structure Presentation (X : Type) [TopologicalSpace X] where
  repr : A ≃ₗ[ℂ] C(X,ℂ)
  p : C(X,B)
  star_eq : ∀ f, repr (star f) = star (repr f)
  mul_iff : ∀ f g h : A, (h : ℝ →ₘ[μ] ℂ) = (f : ℝ →ₘ[μ] ℂ) * (g : ℝ →ₘ[μ] ℂ) ↔
    repr h = repr f * repr g
  continuous_eq : ∀ (f : A) (g : C(ℝ,ℂ)), (⇑f =ᵐ[μ] g) →
    repr f = (g.comp (⟨Subtype.val,continuous_subtype_val⟩ : C(B,ℝ))).comp p

/-- Gelfand representation of the commutative von Neumann algebra of essentially
bounded functions, with its extremally disconnected compact Hausdorff spectrum. -/
def PresentedStonean : Prop := ∃ (X : Type) (t : TopologicalSpace X), letI := t
  CompactSpace X ∧ T2Space X ∧ ExtremallyDisconnected X ∧ Nonempty (Presentation X)

/-- The characteristic function of a dense open subset of the interval whose
complement has positive measure cuts out a proper clopen set projecting onto the whole interval. -/
def ClopenCover : Prop := ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (M : Presentation X), ∃ K : Set X, IsClopen K ∧ (∃ x, x ∉ K) ∧
    Function.Surjective (fun y : K => M.p y)

theorem assemble : PresentedStonean → ClopenCover → type_of% @OMA.S_mo_447910.main := by
  intro h₁ h₂
  obtain ⟨X,t,hcompact,hhaus,hdisconnected,⟨M⟩⟩ := h₁
  let _ := t
  let _ := hcompact
  let _ := hhaus
  let _ := hdisconnected
  obtain ⟨K,hK,hproper,honto⟩ := h₂ X M
  obtain ⟨F,hF,hne⟩ := endomorphism_of_clopen_cover M.p K hK hproper honto
  let π := M.repr.symm.toLinearMap.comp (F.toLinearMap.comp M.repr.toLinearMap)
  have he (f : A) : M.repr (π f) = F (M.repr f) := M.repr.apply_symm_apply _
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro f
    apply M.repr.injective
    simp only [he,M.star_eq,map_star]
  · intro f g h hh
    apply (M.mul_iff _ _ _).mpr
    simp only [he, (M.mul_iff _ _ _).mp hh, map_mul]
  · rintro f ⟨φ,hφ,hf⟩
    apply M.repr.injective
    rw [he, M.continuous_eq f ⟨φ,hφ⟩ hf]
    exact hF _
  · intro h
    apply hne
    ext1 g
    have hg := congrArg (fun L : A →ₗ[ℂ] A => M.repr (L (M.repr.symm g))) h
    change F g = g
    simpa only [he, LinearMap.id_apply, M.repr.apply_symm_apply] using hg

end OMA.LinfRepresentation

namespace OMA.LinfRepresentation

open MeasureTheory Set Filter OMA.S_mo_447910
open scoped ENNReal

theorem mul_ae_iff (f g h : A) :
    (h : ℝ →ₘ[μ] ℂ) = (f : ℝ →ₘ[μ] ℂ) * (g : ℝ →ₘ[μ] ℂ) ↔
      ∀ᵐ x ∂μ, h x = f x * g x := by
  change _ ↔ ⇑(h : ℝ →ₘ[μ] ℂ) =ᵐ[μ] (⇑(f : ℝ →ₘ[μ] ℂ)) * (⇑(g : ℝ →ₘ[μ] ℂ))
  constructor
  · intro E
    rw [E]
    exact AEEqFun.coeFn_mul _ _
  · intro E
    exact AEEqFun.ext (E.trans (AEEqFun.coeFn_mul _ _).symm)
theorem zero_on_dense_open {g : ℝ → ℂ} (hg : Continuous g) {U : Set ℝ} (hU : IsOpen U)
    (hd : Dense U) (hz : ∀ᵐ x ∂μ, x ∈ U → g x = 0) : EqOn g 0 (Icc 0 1) := by
  have E := (ae_restrict_iff' measurableSet_Icc).mp hz
  have N : g =ᵐ[volume.restrict (Ioo (0:ℝ) 1 ∩ U)] 0 := by
    apply (ae_restrict_iff' ((isOpen_Ioo.inter hU).measurableSet)).mpr
    filter_upwards [E] with x hx hV using hx ⟨hV.1.1.le, hV.1.2.le⟩ hV.2
  have T := Measure.eqOn_open_of_ae_eq N (isOpen_Ioo.inter hU) hg.continuousOn continuousOn_const
  have c := closure_minimal T (isClosed_eq hg continuous_const)
  have hc := closure_minimal (hd.open_subset_closure_inter (isOpen_Ioo (a := (0:ℝ)) (b:=1))) isClosed_closure
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hc
  exact fun x hx => c (hc hx)

theorem clopen_cover : ClopenCover := by
  classical
  intro X _ _ _ M
  obtain ⟨U,hU,hd,hpos⟩ := exists_dense_open_small
  let e : A := indicatorConstLp ⊤ hU.measurableSet (measure_ne_top μ U) (1 : ℂ)
  have ee : ∀ᵐ x ∂μ, e x = U.indicator (fun _ => (1:ℂ)) x := indicatorConstLp_coeFn
  have eIdem : M.repr e = M.repr e * M.repr e := by
    apply (M.mul_iff _ _ _).mp
    apply (mul_ae_iff _ _ _).mpr
    filter_upwards [ee] with x hx
    by_cases h : x ∈ U <;> simp [hx,h]
  have alt (x : X) : M.repr e x = 0 ∨ M.repr e x = 1 := by
    have H := congrArg (fun f : C(X,ℂ) => f x) eIdem
    change M.repr e x = M.repr e x * M.repr e x at H
    have := mul_eq_zero.mp (show M.repr e x * (M.repr e x - 1) = 0 by linear_combination -H)
    exact this.imp_right sub_eq_zero.mp
  let K := {x : X | M.repr e x = 1}
  have closed : IsClosed K := isClosed_eq (M.repr e).continuous continuous_const
  have ccompl : Kᶜ = {x : X | M.repr e x = 0} := by
    ext x; change (¬M.repr e x = 1) ↔ M.repr e x = 0
    rcases alt x with h|h <;> simp [h]
  have hK : IsClopen K := ⟨closed, isClosed_compl_iff.mp
    (ccompl ▸ isClosed_eq (M.repr e).continuous continuous_const)⟩
  refine ⟨K,hK,?_,?_⟩
  · by_contra! h
    let c : A := (memLp_const (μ := μ) (p := ⊤) (1:ℂ)).toLp (fun _ => 1)
    have hc : ⇑c =ᵐ[μ] fun _ => (1:ℂ) := MemLp.coeFn_toLp _
    have E : e = c := by
      apply M.repr.injective
      rw [M.continuous_eq c (ContinuousMap.const ℝ 1) hc]
      ext x
      exact h x
    have hmem : ∀ᵐ x ∂μ, x ∈ U := by
      filter_upwards [ee, hc] with x hx hc
      by_contra hn
      rw [Set.indicator_of_notMem hn, E,hc] at hx
      exact one_ne_zero hx
    have nul : μ Uᶜ = 0 := ae_iff.mp hmem
    rw [μ,Measure.restrict_apply hU.measurableSet.compl] at nul
    have HH : Uᶜ ∩ Icc (0:ℝ) 1 = Icc (0:ℝ) 1 \ U := by ext; simp [and_comm]
    rw [HH] at nul
    exact hpos.ne' nul
  · intro b
    by_contra hn
    let P : Set ℝ := (fun x : X => (M.p x).val) '' K
    have hP : IsClosed P := (closed.isCompact.image (continuous_subtype_val.comp M.p.continuous)).isClosed
    have hb : (b:ℝ) ∉ P := by
      rintro ⟨x,hx,H⟩
      exact hn ⟨⟨x,hx⟩,Subtype.ext H⟩
    obtain ⟨g,g0,g1,gb⟩ := exists_continuous_zero_one_of_isClosed hP
      (isClosed_singleton (X:=ℝ) (x:=b.val)) (Set.disjoint_singleton_right.mpr hb)
    let φ : C(ℝ,ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
    have hφ : MemLp φ ⊤ μ := memLp_top_of_bound φ.continuous.aestronglyMeasurable 1
      (.of_forall fun x => by change ‖(g x : ℂ)‖ ≤ 1; simpa [abs_of_nonneg (gb x).1] using (gb x).2)
    let f : A := hφ.toLp φ
    have hf : ⇑f =ᵐ[μ] φ := MemLp.coeFn_toLp _
    have E : M.repr (0:A) = M.repr f * M.repr e := by
      rw [map_zero, M.continuous_eq f φ hf]
      ext x
      by_cases hx : x ∈ K
      · have hz := g0 (show (M.p x).val ∈ P from ⟨x,hx,rfl⟩)
        change 0 = (g (M.p x).val : ℂ) * M.repr e x
        rw [show g (M.p x).val = 0 from hz]; simp
      · have hz : M.repr e x = 0 := (alt x).resolve_right hx
        simp [hz]
    have AE := (mul_ae_iff _ _ _).mp ((M.mul_iff _ _ _).mpr E)
    have F : ∀ᵐ x ∂μ, x ∈ U → φ x = 0 := by
      filter_upwards [AE, hf, ee, Lp.coeFn_zero ℂ ⊤ μ] with x h hf he hz hx
      rw [hz, hf, he, Set.indicator_of_mem hx, mul_one] at h
      exact h.symm
    have c := zero_on_dense_open φ.continuous hU hd F b.property
    have hb := g1 (Set.mem_singleton b.val)
    change (g b.val : ℂ) = 0 at c
    rw [show g b.val = 1 from hb] at c
    norm_num at c

end OMA.LinfRepresentation

namespace OMA.LinfAlgebra
open MeasureTheory Filter OMA.S_mo_447910 OMA.LinfRepresentation
open scoped ENNReal
noncomputable section

abbrev Raw := ℝ →ₘ[μ] ℂ

local instance : NatCast Raw := ⟨fun n => AEEqFun.const ℝ (n:ℂ)⟩
local instance : IntCast Raw := ⟨fun n => AEEqFun.const ℝ (n:ℂ)⟩

local instance rawCommRing : CommRing Raw :=
  AEEqFun.toGerm_injective.commRing AEEqFun.toGerm AEEqFun.zero_toGerm AEEqFun.one_toGerm
    AEEqFun.add_toGerm AEEqFun.mul_toGerm AEEqFun.neg_toGerm AEEqFun.sub_toGerm
    AEEqFun.smul_toGerm AEEqFun.smul_toGerm AEEqFun.pow_toGerm (fun _ => rfl) (fun _ => rfl)

def linfSubring : Subring Raw where
  __ := Lp ℂ ⊤ μ
  one_mem' := by
    exact Lp.mem_Lp_iff_memLp.mpr ((memLp_congr_ae (AEEqFun.coeFn_one)).mpr (memLp_const (1:ℂ)))
  mul_mem' {f g} hf hg := by
    exact Lp.mem_Lp_iff_memLp.mpr ((memLp_congr_ae (AEEqFun.coeFn_mul f g)).mpr ((Lp.mem_Lp_iff_memLp.mp hg).mul (Lp.mem_Lp_iff_memLp.mp hf)))

scoped instance lCommRing : CommRing A := inferInstanceAs (CommRing linfSubring)
open scoped OMA.LinfAlgebra

theorem val_mul (f g : A) : ((f*g : A) : Raw) = (f:Raw)*(g:Raw) := rfl
theorem val_one : ((1:A):Raw) = 1 := rfl

theorem eval_mul (f g : A) : ∀ᵐ x ∂μ, (f*g) x = f x * g x := AEEqFun.coeFn_mul _ _
theorem eval_star (f : A) : ∀ᵐ x ∂μ, star f x = star (f x) := AEEqFun.coeFn_star _

theorem norm_bound (f : A) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  simpa only [Lp.norm_def, ← toReal_eLpNorm (Lp.aestronglyMeasurable f)] using
    (ae_le_lpNorm_exponent_top (Lp.memLp f))

theorem bound_norm {f : A} {r : ℝ} (hr : 0 ≤ r) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ r) : ‖f‖ ≤ r := by
  simpa using Lp.norm_le_of_ae_bound hr h

scoped instance lNormedCommRing : NormedCommRing A where
  __ := lCommRing
  __ := (inferInstance : NormedAddCommGroup A)
  norm_mul_le f g := by
    apply bound_norm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    filter_upwards [eval_mul f g, norm_bound f, norm_bound g] with x hx hf hg
    rw [hx,norm_mul]
    exact mul_le_mul hf hg (norm_nonneg _) (norm_nonneg _)

scoped instance lStarRing : StarRing A where
  __ := (inferInstance : InvolutiveStar A)
  star_add f g := by
    apply Lp.ext
    filter_upwards [eval_star (f+g), Lp.coeFn_add f g, Lp.coeFn_add (star f) (star g),
      eval_star f,eval_star g] with x h₀ h₁ h₂ h₃ h₄
    simp only [h₀,h₁,h₂,h₃,h₄,Pi.add_apply,star_add]
  star_mul f g := by
    apply Lp.ext
    filter_upwards [eval_star (f*g), eval_mul f g, eval_mul (star g) (star f),
      eval_star f,eval_star g] with x h₀ h₁ h₂ h₃ h₄
    rw [h₀,h₁,h₂,h₃,h₄,star_mul]

scoped instance lCStarRing : CStarRing A where
  norm_mul_self_le f := by
    rw [← sq, ← Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
    apply bound_norm (Real.sqrt_nonneg _)
    filter_upwards [eval_star f, eval_mul (star f) f, norm_bound (star f * f)] with x hs hm hb
    rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _),sq,← CStarRing.norm_star_mul_self]
    rw [hm,hs] at hb
    exact hb

scoped instance lNormedAlgebra : NormedAlgebra ℂ A where
  __ := Algebra.ofModule (R := ℂ) (A := A)
    (fun c f g => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c f,eval_mul (c • f) g,eval_mul f g,
        Lp.coeFn_smul c (f*g)] with x hs ht hu hv
      simp only [hs, ht, hu, hv, Pi.smul_apply, smul_eq_mul, mul_assoc])
    (fun c f g => by
      apply Lp.ext
      filter_upwards [Lp.coeFn_smul c g,eval_mul f (c • g),eval_mul f g,
        Lp.coeFn_smul c (f*g)] with x hs ht hu hv
      simp only [hs,ht,hu,hv,Pi.smul_apply, smul_eq_mul]
      ring)
  norm_smul_le := norm_smul_le

scoped instance lStarModule : StarModule ℂ A where
  star_smul c f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c f, eval_star (c • f), Lp.coeFn_smul (star c) (star f),
      eval_star f] with x h₀ h₁ h₂ h₃
    simp only [h₁,h₀,h₂,h₃,Pi.smul_apply,star_smul]

scoped instance lCommCStarAlgebra : CommCStarAlgebra A where


end
end OMA.LinfAlgebra

namespace OMA.LinfAlgebra
open MeasureTheory Set Filter OMA.S_mo_447910 OMA.LinfRepresentation WeakDual
open scoped ENNReal OMA.LinfAlgebra
noncomputable section

def clamp : C(ℝ,B) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

def embedBase : C(B,ℂ) →L[ℂ] A :=
  (BoundedContinuousFunction.toLp ⊤ μ ℂ).comp
    ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ clamp).comp
      (ContinuousMap.linearIsometryBoundedOfCompact B ℂ ℂ).toContinuousLinearEquiv.toContinuousLinearMap)

theorem ae_embed (g : C(B,ℂ)) : ⇑(embedBase g) =ᵐ[μ] fun x => g (clamp x) :=
  BoundedContinuousFunction.coeFn_toLp ⊤ μ ℂ _

theorem embed_one : embedBase 1 = 1 := by
  apply Lp.ext
  exact (ae_embed 1).trans AEEqFun.coeFn_one.symm

theorem embed_mul (g h : C(B,ℂ)) : embedBase (g*h) = embedBase g * embedBase h := by
  apply Lp.ext
  filter_upwards [ae_embed (g*h),ae_embed g,ae_embed h,eval_mul (embedBase g) (embedBase h)]
    with x e f g h
  simp only [e,h,f,g,ContinuousMap.mul_apply]

def baseCharacter : C(characterSpace ℂ A, characterSpace ℂ C(B,ℂ)) where
  toFun χ := ⟨(CharacterSpace.toCLM χ).comp embedBase, by
    rw [CharacterSpace.eq_set_map_one_map_mul]
    exact ⟨by change χ (embedBase 1) = 1; rw [embed_one,map_one],
      fun f g => by change χ (embedBase (f*g)) = _; rw [embed_mul,map_mul]; rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply WeakDual.continuous_of_continuous_eval
    intro f
    exact (WeakDual.eval_continuous (embedBase f)).comp continuous_subtype_val

def baseProjection : C(characterSpace ℂ A, B) :=
  (⟨(CharacterSpace.homeoEval B ℂ).symm, (CharacterSpace.homeoEval B ℂ).symm.continuous⟩ : C(_, B)).comp baseCharacter

theorem eval_embed (χ : characterSpace ℂ A) (g : C(B,ℂ)) : χ (embedBase g) = g (baseProjection χ) := by
  have H := (CharacterSpace.homeoEval B ℂ).apply_symm_apply (baseCharacter χ)
  exact (congrArg (fun c : characterSpace ℂ C(B,ℂ) => c g) H).symm

def linfPresentation : Presentation (characterSpace ℂ A) where
  repr := (gelfandStarTransform A).toAlgEquiv.toLinearEquiv
  p := baseProjection
  star_eq := fun f => map_star (gelfandStarTransform A) f
  mul_iff f g h := by
    rw [← val_mul]
    change (h:Raw) = ↑(f*g) ↔ _
    rw [Subtype.coe_inj]
    change h = f*g ↔ (gelfandStarTransform A) h = (gelfandStarTransform A) f * (gelfandStarTransform A) g
    rw [← map_mul]
    constructor
    · exact congrArg (gelfandStarTransform A)
    · intro H
      calc
        h = (gelfandStarTransform A).symm ((gelfandStarTransform A) h) := (StarAlgEquiv.symm_apply_apply _ _).symm
        _ = (gelfandStarTransform A).symm ((gelfandStarTransform A) (f*g)) := congrArg _ H
        _ = f*g := StarAlgEquiv.symm_apply_apply _ _
  continuous_eq f g h := by
    let ig : C(B,ℂ) := g.comp ⟨Subtype.val,continuous_subtype_val⟩
    have eq : f = embedBase ig := by
      apply Lp.ext
      filter_upwards [h,ae_embed ig, ae_restrict_mem (μ := volume) measurableSet_Icc] with x hf hi hx
      rw [hf,hi]
      change g x = g (Set.projIcc 0 1 zero_le_one x).val
      rw [Set.projIcc_of_mem zero_le_one hx]
    ext χ
    change χ f = ig (baseProjection χ)
    rw [eq]
    exact eval_embed _ _

end
end OMA.LinfAlgebra

namespace OMA.LinfAlgebra
open MeasureTheory Set Filter OMA.S_mo_447910 OMA.LinfRepresentation
open scoped ENNReal OMA.LinfAlgebra
noncomputable section

def HasEssentialUnion : Prop := ∀ (I : Type) (s : I → Set ℝ), (∀ i, MeasurableSet (s i)) →
  ∃ U : Set ℝ, MeasurableSet U ∧ (∀ i, ∀ᵐ x ∂μ, x ∈ s i → x ∈ U) ∧
  ∀ V : Set ℝ, MeasurableSet V → (∀ i, ∀ᵐ x ∂μ, x ∈ s i → x ∈ V) → ∀ᵐ x ∂μ, x ∈ U → x ∈ V

theorem bump {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {O : Set X} (hO : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ f : C(X,ℂ), f x = 1 ∧ ∀ z ∉ O, f z = 0 := by
  obtain ⟨g,g0,g1,_⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    (isClosed_singleton (X := X) (x := x)) (Set.disjoint_singleton_right.mpr (not_not.mpr hx))
  refine ⟨⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp g.continuous⟩, ?_, ?_⟩
  · have h : g x = 1 := g1 (Set.mem_singleton x)
    change (g x : ℂ) = 1
    simp [h]
  · intro z hz
    have h : g z = 0 := g0 hz
    change (g z : ℂ) = 0
    simp [h]

theorem ed_of_union {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : A ≃⋆ₐ[ℂ] C(X,ℂ)) (union : HasEssentialUnion) : ExtremallyDisconnected X := by
  classical
  constructor
  intro O hopen
  let I := {f : C(X,ℂ) // ∀ z ∉ O, f z = 0}
  let s (i : I) := {y : ℝ | (T.symm i.val) y ≠ 0}
  have hs (i : I) : MeasurableSet (s i) :=
    ((Lp.stronglyMeasurable (T.symm i.val)).measurable (measurableSet_singleton (0:ℂ))).compl
  obtain ⟨U,hU,hsU,minimal⟩ := union I s hs
  let e : A := indicatorConstLp ⊤ hU (measure_ne_top μ U) (1 : ℂ)
  have he : ∀ᵐ y ∂μ, e y = U.indicator (fun _ => (1:ℂ)) y := indicatorConstLp_coeFn
  have idem : e*e = e := by
    apply Lp.ext
    filter_upwards [he,eval_mul e e] with y hy hm
    by_cases h : y ∈ U <;> simp [hy,hm,h]
  let K := {x : X | T e x = 1}
  have closed : IsClosed K := isClosed_eq (T e).continuous continuous_const
  have alt (x : X) : T e x = 0 ∨ T e x = 1 := by
    have H := congrArg (fun q : A => T q x) idem
    change T (e*e) x = T e x at H
    rw [map_mul] at H
    change T e x * T e x = T e x at H
    have HH := mul_eq_zero.mp (show T e x * (T e x - 1) = 0 by linear_combination H)
    exact HH.imp_right sub_eq_zero.mp
  have hK : IsOpen K := by
    have cK : Kᶜ = {x : X | T e x = 0} := by
      ext x
      change (¬T e x = 1) ↔ T e x = 0
      rcases alt x with h|h <;> simp [h]
    exact isClosed_compl_iff.mp (cK ▸ isClosed_eq (T e).continuous continuous_const)
  suffices eq : closure O = K by simpa only [eq] using hK
  apply Set.Subset.antisymm
  · apply closure_minimal _ closed
    intro x hx
    obtain ⟨g,g1,g0⟩ := bump hopen hx
    let i : I := ⟨g,g0⟩
    have hg : e * T.symm g = T.symm g := by
      apply Lp.ext
      filter_upwards [he, eval_mul e (T.symm g), hsU i] with y hy hm hi
      by_cases h : y ∈ U
      · simp [hm,hy,h]
      · have hz : T.symm g y = 0 := by by_contra hn; exact h (hi hn)
        simp [hm,hz]
    have H := congrArg (fun q : A => T q x) hg
    change T (e * T.symm g) x = T (T.symm g) x at H
    change T e x = 1
    simpa [map_mul, g1] using H
  · intro x hx
    by_contra hxc
    obtain ⟨g,g1,g0⟩ := bump isClosed_closure.isOpen_compl hxc
    let V := {y : ℝ | T.symm g y = 0}
    have hV : MeasurableSet V :=
      (Lp.stronglyMeasurable (T.symm g)).measurable (measurableSet_singleton (0:ℂ))
    have hg (i : I) : ∀ᵐ y ∂μ, y ∈ s i → y ∈ V := by
      have z : g * i.val = 0 := by
        ext t
        by_cases ht : t ∈ O
        · simp [g0 t (by simpa using subset_closure ht)]
        · simp [i.property t ht]
      have h := congrArg T.symm z
      rw [map_mul,map_zero] at h
      filter_upwards [eval_mul (T.symm g) (T.symm i.val), Lp.coeFn_zero ℂ ⊤ μ] with y hy hz hsi
      rw [h,hz] at hy
      exact (mul_eq_zero.mp hy.symm).resolve_right hsi
    have hg' := minimal V hV hg
    have hz : T.symm g * e = 0 := by
      apply Lp.ext
      filter_upwards [eval_mul (T.symm g) e, he, Lp.coeFn_zero ℂ ⊤ μ, hg'] with y hm he h0 hv
      rw [h0]
      by_cases hy : y ∈ U
      · have hgy : T.symm g y = 0 := hv hy
        simp [hm,hgy]
      · simp [hm,he,hy]
    have H := congrArg (fun q : A => T q x) hz
    change T (T.symm g * e) x = T 0 x at H
    have hx' : T e x = 1 := hx
    simp [map_mul,g1,hx'] at H

end
end OMA.LinfAlgebra

open Set MeasureTheory Filter

namespace MO447910

theorem essentialUnion {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i)) :
    ∃ U : Set α, MeasurableSet U ∧ (∀ i, ∀ᵐ x ∂μ, x ∈ s i → x ∈ U) ∧
      ∀ V : Set α, MeasurableSet V → (∀ i, ∀ᵐ x ∂μ, x ∈ s i → x ∈ V) →
        ∀ᵐ x ∂μ, x ∈ U → x ∈ V := by
  have hr : ∀ A ∈ range s, MeasurableSet A := by
    rintro A ⟨i, rfl⟩
    exact hs i
  obtain ⟨D, hsub, hc, hcover⟩ := Measure.exists_ae_subset_biUnion_countable μ hr
  refine ⟨⋃₀ D, MeasurableSet.sUnion hc (fun A hA ↦ hr _ (hsub hA)),
    fun i ↦ hcover (s i) (mem_range_self i), ?_⟩
  intro V _ hV
  have hf : ∀ᵐ x ∂μ, ∀ A ∈ D, x ∈ A → x ∈ V := by
    apply (ae_ball_iff hc).mpr
    intro A hA
    obtain ⟨i, rfl⟩ := hsub hA
    exact hV i
  filter_upwards [hf] with x hx hU
  obtain ⟨A, hA, hxA⟩ := hU
  exact hx A hA hxA

end MO447910


open MeasureTheory WeakDual OMA.LinfAlgebra OMA.S_mo_447910 OMA.LinfRepresentation
open scoped ENNReal OMA.LinfAlgebra
theorem OMA.solution : type_of% @OMA.S_mo_447910.main := by
  apply OMA.LinfRepresentation.assemble _ clopen_cover
  let X := characterSpace ℂ A
  refine ⟨X, inferInstance, inferInstance, inferInstance, ?_, ⟨linfPresentation⟩⟩
  apply ed_of_union (gelfandStarTransform A)
  exact fun _ s hs => MO447910.essentialUnion μ s hs
