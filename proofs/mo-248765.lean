import OMAStatements.S_mo_248765

open OMA.S_mo_248765
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits MeasureTheory
open scoped ExternalProduct ENNReal

namespace OMA.P_mo_248765

instance : MonoidalCategory (Discrete ℝ) := Discrete.addMonoidal ℝ

def dayUnit (F G : ℝ → Type) :
    graded F ⊠ graded G ⟶ tensor (Discrete ℝ) ⋙ graded (dayFamily F G) where
  app p := TypeCat.ofHom fun z => ⟨p.1.as, p.2.as, z, rfl⟩
  naturality := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩ ⟨⟨c⟩, ⟨d⟩⟩ ⟨f, g⟩
    have ha : a = c := Discrete.eq_of_hom f
    have hb : b = d := Discrete.eq_of_hom g
    subst c
    subst d
    have h : (f, g) = 𝟙 ((Discrete.mk a, Discrete.mk b) : Discrete ℝ × Discrete ℝ) :=
      Subsingleton.elim _ _
    rw [h]
    simp

def arrowAt (a b x : ℝ) (h : a + b = x) :
    CostructuredArrow (tensor (Discrete ℝ)) (Discrete.mk x) :=
  CostructuredArrow.mk (Y := (Discrete.mk a, Discrete.mk b)) (Discrete.eqToHom' h)

theorem dayLeg (F G : ℝ → Type) (a b x : ℝ) (h : a + b = x) (z : F a × G b) :
    ((Functor.LeftExtension.mk (graded (dayFamily F G)) (dayUnit F G)).coconeAt
      (Discrete.mk x)).ι.app (arrowAt a b x h) z = ⟨a, b, z, h⟩ := by
  subst x
  rfl

theorem dayExists (F G : ℝ → Type) :
    Nonempty {D : DayConvolution (graded F) (graded G) //
      D.convolution = graded (dayFamily F G)} := by
  refine ⟨⟨⟨graded (dayFamily F G), dayUnit F G, ?_⟩, rfl⟩⟩
  rintro ⟨x⟩
  refine
    { desc := fun s => TypeCat.ofHom fun z =>
        s.ι.app (arrowAt z.1 z.2.1 x z.2.2.property) z.2.2.val
      fac := ?_
      uniq := ?_ }
  · rintro s ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨⟩, ⟨⟨h⟩⟩⟩
    change a + b = x at h
    subst x
    rfl
  · intro s m hm
    apply TypeCat.homEquiv.injective
    funext z
    obtain ⟨a, b, w, h⟩ := (z : dayFamily F G x)
    have eq := types_congr_hom (hm (arrowAt a b x h)) w
    change m (((Functor.LeftExtension.mk (graded (dayFamily F G)) (dayUnit F G)).coconeAt
      (Discrete.mk x)).ι.app (arrowAt a b x h) w) = s.ι.app (arrowAt a b x h) w at eq
    rw [dayLeg] at eq
    exact eq

def chartEquiv (x : ℝ) : ℝ ≃ᵐ Fiber x where
  toFun := chart x
  invFun z := (inputGrades z).2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a, b, ⟨⟨⟨⟩, ⟨⟩⟩, h⟩⟩
    have ha : x - b = a := sub_eq_of_eq_add (add_comm a b ▸ h.symm)
    cases ha
    rfl
  measurable_toFun := by
    apply measurable_comap_iff.mpr
    change Measurable (fun y : ℝ => (x - y, y))
    fun_prop
  measurable_invFun := measurable_snd.comp (comap_measurable inputGrades)

theorem weightIntegrable (f g : ℝ → ℝ) (x : ℝ) :
    Integrable (weight f g (x := x)) (fiberMeasure x) ↔
      ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  rw [convolutionExistsAt_iff_integrable_swap, fiberMeasure]
  exact (chartEquiv x).measurableEmbedding.integrable_map_iff

theorem density (f g : ℝ → ℝ≥0∞) (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    Measure.map (fun z : Total => z.1)
        (dayMeasure (volume.withDensity f) (volume.withDensity g)) =
      volume.withDensity (fun x => ∫⁻ z, positiveWeight f g z ∂fiberMeasure x) := by
  have hp : Measurable pack := by
    apply measurable_comap_iff.mpr
    exact measurable_id
  have hx : Measurable (fun z : Total => z.1) := by
    have hu : Measurable unpack := comap_measurable unpack
    have he : (fun z : Total => z.1) = fun z => (unpack z).1 + (unpack z).2 := by
      funext z
      exact z.2.2.2.property.symm
    rw [he]
    exact (measurable_fst.comp hu).add (measurable_snd.comp hu)
  rw [dayMeasure, Measure.map_map hx hp]
  change Measure.conv (volume.withDensity f) (volume.withDensity g) = _
  rw [conv_withDensity_eq_mlconvolution₀ hf hg, lconvolution_comm]
  congr 1
  funext x
  change lconvolution g f volume x =
    ∫⁻ z, positiveWeight f g z ∂Measure.map (chartEquiv x) volume
  rw [(chartEquiv x).measurableEmbedding.lintegral_map (positiveWeight f g)]
  change (∫⁻ y, g y * f (-y + x)) = ∫⁻ y, f (x - y) * g y
  simp only [sub_eq_add_neg, add_comm x, mul_comm (g _)]

end OMA.P_mo_248765

open OMA.P_mo_248765

theorem OMA.solution : type_of% @OMA.S_mo_248765.main := by
  refine ⟨dayExists, ?_, ?_, density⟩
  · intro f g x
    refine ⟨weightIntegrable f g x, fun _ => ?_⟩
    exact (chartEquiv x).measurableEmbedding.integral_map _
  · intro f g hf hg
    filter_upwards [hf.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hg] with x hx
    exact (weightIntegrable f g x).mpr hx
