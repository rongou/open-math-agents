import OMAStatements.S_mo_293968
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open OMA.S_mo_293968
open scoped TensorProduct

namespace OMA_Helpers

universe u

abbrev K : Type u := ULift.{u} ℚ
abbrev R : Type u := Polynomial (Polynomial K.{u})

noncomputable def e₁ : R.{u} →+* Polynomial K.{u} := Polynomial.evalRingHom 0
noncomputable def e₂ : Polynomial K.{u} →+* K.{u} := Polynomial.evalRingHom 0
noncomputable def e : R.{u} →+* K.{u} := e₂.comp e₁
noncomputable def i : Spec (CommRingCat.of K.{u}) ⟶ Spec (CommRingCat.of R.{u}) :=
  Spec.map (CommRingCat.ofHom e)

instance : IsClosedImmersion i.{u} :=
  IsClosedImmersion.spec_of_surjective _ (fun x ↦ ⟨Polynomial.C (Polynomial.C x), by
    simp [e, e₁, e₂]⟩)

private lemma origin (z : Spec (CommRingCat.of K.{u})) :
    (i z : PrimeSpectrum R.{u}).asIdeal = RingHom.ker e := by
  have hz : (z : PrimeSpectrum K.{u}).asIdeal = ⊥ :=
    (eq_bot_or_eq_top _).resolve_right (z.isPrime.ne_top)
  change Ideal.comap e _ = _
  rw [hz]
  rfl

private lemma first_lt :
    (⊥ : PrimeSpectrum R.{u}) <
      (⟨RingHom.ker e₁, RingHom.ker_isPrime e₁⟩ : PrimeSpectrum R.{u}) := by
  apply bot_lt_iff_ne_bot.mpr
  intro h
  have hX : (Polynomial.X : R.{u}) ∈ RingHom.ker e₁ := by
    simp [e₁, RingHom.mem_ker]
  rw [show RingHom.ker e₁ = ⊥ from congrArg PrimeSpectrum.asIdeal h] at hX
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hX)

private lemma second_lt (z : Spec (CommRingCat.of K.{u})) :
    (⟨RingHom.ker e₁, RingHom.ker_isPrime e₁⟩ : PrimeSpectrum R.{u}) < i z := by
  change RingHom.ker e₁ < (i z : PrimeSpectrum R.{u}).asIdeal
  rw [origin]
  refine lt_of_le_of_ne (fun x hx ↦ ?_) (fun he ↦ ?_)
  · simp [e, RingHom.mem_ker.mp hx, RingHom.mem_ker]
  · have hx : Polynomial.C (Polynomial.X : Polynomial K.{u}) ∈ RingHom.ker e := by
      simp [e, e₁, e₂, RingHom.mem_ker]
    rw [← he] at hx
    simp [e₁, RingHom.mem_ker] at hx

private lemma stalk_height {T : Type u} [CommRing T] (q : PrimeSpectrum T) :
    ringKrullDim ((Spec (CommRingCat.of T)).presheaf.stalk q) = ↑(Order.height q) := by
  let : q.asIdeal.IsPrime := q.isPrime
  calc
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) :=
      ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (CommRingCat.of T) q).commRingCatIsoToRingEquiv
    _ = ↑q.asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal _
    _ = _ := congrArg (fun n : ℕ∞ ↦ (n : WithBot ℕ∞)) (PrimeSpectrum.height_eq_orderHeight q)

private lemma dimension (z : Spec (CommRingCat.of K.{u})) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim ((Spec (CommRingCat.of R.{u})).presheaf.stalk (i z)) := by
  rw [stalk_height (T := R.{u}) (i z : PrimeSpectrum R.{u})]
  let p : PrimeSpectrum R.{u} := ⟨RingHom.ker e₁, RingHom.ker_isPrime e₁⟩
  let s₀ : LTSeries (PrimeSpectrum R.{u}) := RelSeries.singleton _ ⊥
  let s := s₀.snoc p first_lt
  have hs : s.last = p := RelSeries.last_snoc' _ _ _
  let t := s.snoc (i z : PrimeSpectrum R.{u}) (show s.last < i z by
    rw [hs]
    exact second_lt z)
  have ht := Order.length_le_height (p := t) (x := (i z : PrimeSpectrum R.{u}))
    (le_of_eq (RelSeries.last_snoc' _ _ _))
  change (2 : ℕ∞) ≤ _ at ht
  exact WithBot.coe_le_coe.mpr ht

private lemma generic_mem (V : Set (Spec (CommRingCat.of R.{u}))) (hV : IsOpen V)
    (hn : V.Nonempty) : (⊥ : PrimeSpectrum R.{u}) ∈ V := by
  have h : IsGenericPoint (⊥ : PrimeSpectrum R.{u}) (Set.univ : Set (PrimeSpectrum R.{u})) := by
    rw [IsGenericPoint, PrimeSpectrum.closure_singleton, PrimeSpectrum.asIdeal_bot,
      PrimeSpectrum.zeroLocus_bot]
  exact (h.mem_open_set_iff hV).2 (by obtain ⟨x, hx⟩ := hn; exact ⟨x, Set.mem_univ _, hx⟩)

private lemma generic_complement :
    (⊥ : PrimeSpectrum R.{u}) ∈ openComplement i.{u} := by
  change (⊥ : PrimeSpectrum R.{u}) ∉ Set.range i.{u}
  rintro ⟨z, hz⟩
  exact (ne_of_lt (first_lt.trans (second_lt z))) hz.symm

noncomputable def pointFunctions : Scheme.{u}ᵒᵖ ⥤ IntModules.{u} where
  obj T := ModuleCat.of _ (T.unop → ULift.{u} ℤ)
  map f := ModuleCat.ofHom
    { toFun := fun g x ↦ g (f.unop x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma pointFunctions_isSheaf : Presheaf.IsSheaf Scheme.etaleTopology pointFunctions.{u} := by
  intro M
  let L := M ⟶ ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)
  let : TopologicalSpace L := ⊤
  let F : Scheme.{u}ᵒᵖ ⥤ Type u := continuousMapPresheaf L
  let iso : pointFunctions.{u} ⋙ coyoneda.obj (op M) ≅ F :=
    NatIso.ofComponents (fun T ↦ by
      change (M ⟶ ModuleCat.of _ (T.unop → ULift.{u} ℤ)) ≅ C(T.unop, L)
      exact equivEquivIso
        { toFun := fun g ↦ ⟨fun x ↦ g ≫ ModuleCat.ofHom (LinearMap.proj x), continuous_top⟩
          invFun := fun g ↦ ModuleCat.ofHom <|
            { toFun := fun m x ↦ g x m
              map_add' := by intros; funext; apply map_add
              map_smul' := by intros; funext; apply LinearMap.map_smul }
          left_inv := by intro g; ext m x; rfl
          right_inv := by intro g; ext x m; rfl }) (by intros; rfl)
  have hF : Presheaf.IsSheaf Scheme.etaleTopology F :=
    (isSheaf_fpqcTopology_continuousMapPresheaf L).of_le
      (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)
  exact (isSheaf_iff_isSheaf_of_type _ _).1 ((Presheaf.isSheaf_of_iso_iff iso).2 hF)

noncomputable def functions (Y : Scheme.{u}) : Sheaf Y.smallEtaleTopology IntModules.{u} := by
  let G := Scheme.Etale.forget Y
  let J := Scheme.etaleTopology.over Y
  letI : RepresentablyFlat G := flat_of_preservesFiniteLimits G
  letI : G.IsContinuous Y.smallEtaleTopology J := by
    apply (Functor.isContinuous_iff_coverPreserving).2
    constructor
    intro W S hS
    obtain ⟨ι, D, f, rfl⟩ := S.exists_eq_ofArrows
    have hr := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).1 hS
    rw [Sieve.functorPushforward_ofArrows, GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    change Sieve.ofArrows (fun j ↦ (D j).left) (fun j ↦ (f j).left) ∈ Scheme.etaleTopology W.left
    apply Precoverage.generate_mem_toGrothendieck
    exact (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ by
      have hx : x ∈ ⋃ j, Set.range (f j).left := hr.symm ▸ Set.mem_univ x
      exact Set.mem_iUnion.mp hx, fun j ↦ inferInstance⟩
  letI : (G ⋙ Over.forget Y).IsContinuous Y.smallEtaleTopology Scheme.etaleTopology :=
    Functor.isContinuous_comp _ _ _ J _
  exact ⟨(G ⋙ Over.forget Y).op ⋙ pointFunctions,
    Functor.op_comp_isSheaf _ _ _ ⟨pointFunctions, pointFunctions_isSheaf⟩⟩

noncomputable abbrev direct {X Y : Scheme.{u}} (f : Y ⟶ X) :=
  etaleDirectImagePresheaf f (functions Y)

noncomputable def sectionTensor {X U Z : Scheme.{u}} (f : U ⟶ X) (g : Z ⟶ X)
    (W : X.Etale) : (direct f ⊗ direct g).obj (op W) :=
  (fun _ ↦ 1) ⊗ₜ[ULift.{u} ℤ] (fun _ ↦ 1)

private lemma restrict_tensor_ne_zero {X U Z : Scheme.{u}} (f : U ⟶ X) (g : Z ⟶ X)
    {V W : X.Etale} (a : V ⟶ W) (p : ↥(pullback V.hom f)) (q : ↥(pullback V.hom g)) :
    (direct f ⊗ direct g).map a.op (sectionTensor f g W) ≠ 0 := by
  intro h
  change ((direct f).map a.op ⊗ₘ (direct g).map a.op : _ ⟶ _)
    ((fun _ ↦ 1) ⊗ₜ[ULift.{u} ℤ] (fun _ ↦ 1)) = _ at h
  erw [ModuleCat.MonoidalCategory.tensorHom_tmul] at h
  change (fun _ ↦ (1 : ULift.{u} ℤ)) ⊗ₜ[ULift.{u} ℤ] (fun _ ↦ (1 : ULift.{u} ℤ)) =
    (0 : (↥(pullback V.hom f) → ULift.{u} ℤ) ⊗[ULift.{u} ℤ]
      (↥(pullback V.hom g) → ULift.{u} ℤ)) at h
  have hh := congrArg (TensorProduct.map (LinearMap.proj p) (LinearMap.proj q)) h
  simp at hh

private lemma cover_eq_zero {X U Z : Scheme.{u}} (f : U ⟶ X) (g : Z ⟶ X) (W : X.Etale)
    (h : IsZero (sheafifiedTensor (direct f) (direct g))) :
    Presheaf.equalizerSieve (sectionTensor f g W) 0 ∈ X.smallEtaleTopology W := by
  let P := direct f ⊗ direct g
  let C := (presheafToSheaf X.smallEtaleTopology IntModules.{u}).obj P
  have hid : 𝟙 C = 0 := h.eq_of_src _ _
  apply Presheaf.equalizerSieve_mem X.smallEtaleTopology (toSheafify X.smallEtaleTopology P)
  have hh := congrArg (fun k : C ⟶ C ↦ k.hom.app (op W)) hid
  change 𝟙 (C.obj.obj (op W)) = 0 at hh
  have hz (x : C.obj.obj (op W)) : x = 0 := by
    have := ConcreteCategory.congr_hom hh x
    simpa using this
  exact (hz _).trans (hz _).symm

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293968.main) := by
  intro h
  let X := Spec (CommRingCat.of R)
  let Z := Spec (CommRingCat.of K)
  let j := (openComplement i).ι
  let W : X.Etale := Scheme.Etale.mk (𝟙 X)
  let z : Z := (⊥ : PrimeSpectrum K)
  have hz := cover_eq_zero j i W (h X Z i dimension (functions _) (functions _))
  let S := Presheaf.equalizerSieve (sectionTensor j i W) 0
  obtain ⟨ι, D, f, hf⟩ := S.exists_eq_ofArrows
  change S ∈ X.smallEtaleTopology W at hz
  rw [hf] at hz
  have hr := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).1 hz
  have hx : (i z : W.left) ∈ ⋃ k, Set.range (f k).left := hr.symm ▸ Set.mem_univ _
  obtain ⟨k, y, hy⟩ := Set.mem_iUnion.mp hx
  have hy' : (D k).hom y = i z := by
    have ht : (f k).left ≫ W.hom = (D k).hom := Over.w ((Scheme.Etale.forget X).map (f k))
    rw [← ht, Scheme.Hom.comp_apply, hy]
    rfl
  obtain ⟨b, _, _⟩ := Scheme.Pullback.exists_preimage_pullback y z hy'
  have hg := generic_mem (Set.range (D k).hom)
    ((D k).hom.isOpenMap.isOpen_range) ⟨(D k).hom y, y, rfl⟩
  obtain ⟨v, hv⟩ := hg
  let w : ↥(openComplement i : Scheme) := ⟨(⊥ : PrimeSpectrum R), generic_complement⟩
  have hw : (D k).hom v = j w := hv
  obtain ⟨a, _, _⟩ := Scheme.Pullback.exists_preimage_pullback v w hw
  have hfk : S (f k) := hf.symm ▸ Sieve.ofArrows_mk _ _ k
  change _ = _ at hfk
  rw [map_zero] at hfk
  exact restrict_tensor_ne_zero j i (f k) a b hfk
