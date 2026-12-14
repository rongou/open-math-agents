import OMAStatements.S_mo_381008

noncomputable section
open MeasureTheory Set
open scoped ENNReal SchwartzMap RealInnerProductSpace
namespace OMA.S_mo_381008

theorem hasExtension (μ ν : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (hμ : ν.restrict s = μ) :
    ∃ e : Space μ →ₗᵢ[ℝ] Space ν, ∀ f : Space μ, ⇑(e f) =ᵐ[ν] s.indicator (⇑f) := by
  subst μ
  let ext (f : Space (ν.restrict s)) : Space ν :=
    ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp f)).toLp (s.indicator (⇑f))
  have spec (f : Space (ν.restrict s)) : ⇑(ext f) =ᵐ[ν] s.indicator (⇑f) :=
    MemLp.coeFn_toLp _
  refine ⟨{ toFun := ext, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ },spec⟩
  · intro f g
    apply Lp.ext
    refine (spec _).trans <| ((ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_add f g)).trans ?_
    filter_upwards [spec f,spec g,Lp.coeFn_add (ext f) (ext g)] with x hf hg hfg
    rw [hfg,Pi.add_apply,hf,hg]
    by_cases hx : x ∈ s <;> simp [hx]
  · intro c f
    apply Lp.ext
    refine (spec _).trans <| ((ae_eq_restrict_iff_indicator_ae_eq hs).mp (Lp.coeFn_smul c f)).trans ?_
    filter_upwards [spec f,Lp.coeFn_smul c (ext f)] with x hf hcf
    change s.indicator (c • ⇑f) x = (c • ext f) x
    rw [hcf,Pi.smul_apply,hf]
    by_cases hx : x ∈ s <;> simp [hx]
  · intro f
    change ‖ext f‖ = ‖f‖
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (spec f),eLpNorm_indicator_eq_eLpNorm_restrict hs]

theorem denseOrderZero (m : ℕ) : DenseRange (orderZero m) := by
  apply (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℝ) (μ := volume) (p := 2) (by norm_num)).mono
  rintro z ⟨f,rfl⟩
  refine ⟨⟨jet m f,Submodule.le_topologicalClosure _ ⟨f,rfl⟩⟩,?_⟩
  change SchwartzMap.toLpCLM ℝ ℝ 2 volume (((SchwartzMap.derivCLM ℝ ℝ)^(0:ℕ)) f) = _
  simp

def pairing (m : ℕ) : LineL2 →L[ℝ] StrongDual ℝ (sobolev m) :=
  ((ContinuousLinearMap.compL ℝ (sobolev m) LineL2 ℝ).flip (orderZero m)).comp
    (InnerProductSpace.toDualMap ℝ LineL2).toContinuousLinearMap

theorem pairing_inj (m : ℕ) : Function.Injective (pairing m) := by
  intro u v he
  let R := InnerProductSpace.toDualMap ℝ LineL2
  have he' : ⇑(R u) ∘ orderZero m = ⇑(R v) ∘ orderZero m :=
    funext fun z => DFunLike.congr_fun he z
  exact R.injective (DFunLike.coe_injective ((denseOrderZero m).equalizer (R u).continuous (R v).continuous he'))

theorem full : ∀ (m : ℕ) (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X →L[ℝ] Space (volume.restrict s)) (hJ : Function.Injective J) (hc : IsCompactOperator J),
    (∃ (e : Space (volume.restrict s) →ₗᵢ[ℝ] Space (volume.restrict t))
       (g : Space (volume.restrict t) →ₗᵢ[ℝ] LineL2)
       (N : Space (volume.restrict t) →L[ℝ] StrongDual ℝ (sobolev m)),
       (∀ f, ⇑(e f) =ᵐ[volume.restrict t] s.indicator (⇑f)) ∧
       (∀ f, ⇑(g f) =ᵐ[volume] t.indicator (⇑f)) ∧
       Function.Injective (e ∘ J) ∧ IsCompactOperator (e ∘ J) ∧
       Function.Injective (g ∘ e ∘ J) ∧ IsCompactOperator (g ∘ e ∘ J) ∧
       Function.Injective N ∧ (∀ f z, N f z = inner ℝ (g f) (orderZero m z))) ∧
    (∀ (F : Submodule ℝ LineL2) [FiniteDimensional ℝ F],
       Function.Injective F.subtypeL ∧ IsCompactOperator F.subtypeL) := by
  intro m s t hs ht hst X _ _ J hJ hc
  obtain ⟨e,he⟩ := hasExtension (volume.restrict s) (volume.restrict t) s hs (by
    rw [Measure.restrict_restrict hs,Set.inter_eq_left.mpr hst])
  obtain ⟨g,hg⟩ := hasExtension (volume.restrict t) volume t ht rfl
  let N := (pairing m).comp g.toContinuousLinearMap
  refine ⟨⟨e,g,N,he,hg,e.injective.comp hJ,hc.continuous_comp e.continuous,
    g.injective.comp (e.injective.comp hJ),(hc.continuous_comp e.continuous).continuous_comp g.continuous,
    (pairing_inj m).comp g.injective,fun _ _ => rfl⟩,?_⟩
  intro F hF
  exact ⟨Subtype.val_injective,isCompactOperator_of_locallyCompactSpace_rng F.subtypeL⟩

end OMA.S_mo_381008

theorem OMA.solution : type_of% @OMA.S_mo_381008.main := by
  exact OMA.S_mo_381008.full
