import OMAStatements.S_mo_489984

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated DerivedCategory
open scoped ZeroObject

namespace OMA.S_mo_489984

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

noncomputable abbrev stdT : CategoryTheory.Triangulated.TStructure (DerivedCategory C) :=
  DerivedCategory.TStructure.t

lemma homFirst (T : Triangle (DerivedCategory C)) (hT : T ∈ distinguishedTriangles)
    (i : ℤ) (h₀ : IsZero ((homologyFunctor C (i - 1)).obj T.obj₃))
    (h₁ : IsZero ((homologyFunctor C i).obj T.obj₃)) :
    IsIso ((homologyFunctor C i).map T.mor₁) := by
  have hm : Mono ((homologyFunctor C i).map T.mor₁) :=
    (HomologySequence.exact₁ T hT (i - 1) i).mono_g_iff.mpr (h₀.eq_of_src _ _)
  have he : Epi ((homologyFunctor C i).map T.mor₁) :=
    (HomologySequence.exact₂ T hT i).epi_f_iff.mpr (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma homSecond (T : Triangle (DerivedCategory C)) (hT : T ∈ distinguishedTriangles)
    (i : ℤ) (h₀ : IsZero ((homologyFunctor C i).obj T.obj₁))
    (h₁ : IsZero ((homologyFunctor C (i + 1)).obj T.obj₁)) :
    IsIso ((homologyFunctor C i).map T.mor₂) := by
  have hm : Mono ((homologyFunctor C i).map T.mor₂) :=
    (HomologySequence.exact₂ T hT i).mono_g_iff.mpr (h₀.eq_of_src _ _)
  have he : Epi ((homologyFunctor C i).map T.mor₂) :=
    (HomologySequence.exact₃ T hT i (i + 1)).epi_f_iff.mpr (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma lowerStage (A : ℤ → C) (n : ℤ) (Y : DerivedCategory C) (hy : Stage A (n + 1) Y) :
    Stage A n ((lowerTruncation n).obj Y) := by
  let T := ((stdT (C := C)).triangleLTGE n).obj Y
  have hT : T ∈ distinguishedTriangles := stdT.triangleLTGE_distinguished n Y
  have hge : T.obj₃.IsGE n := by dsimp [T]; infer_instance
  have hle : T.obj₁.IsLE (n - 1) := by dsimp [T]; infer_instance
  constructor
  · intro i hi
    have hI : IsIso ((homologyFunctor C i).map T.mor₁) := homFirst T hT i
      ((isGE_iff _ _).mp hge _ (by omega)) ((isGE_iff _ _).mp hge _ hi)
    let e := @asIso C _ _ _ ((homologyFunctor C i).map T.mor₁) hI
    exact ⟨e ≪≫ (hy.1 i (by omega)).some⟩
  · intro i hi
    exact (isLE_iff _ _).mp hle i (by omega)

lemma stageEnd (A : ℤ → C) (b : ℤ) (hA : ∀ i : ℤ, b < i → IsZero (A i))
    (Y : DerivedCategory C) : Stage A (b + 1) Y ↔
      ∀ i : ℤ, IsIsomorphic ((homologyFunctor C i).obj Y) (A i) := by
  constructor
  · intro h i
    by_cases hi : i < b + 1
    · exact h.1 i hi
    · exact ⟨(h.2 i (by omega)).iso (hA i (by omega))⟩
  · intro h
    exact ⟨fun i _ => h i, fun i hi => (hA i (by omega)).of_iso (h i).some⟩

lemma stageStart (A : ℤ → C) (a : ℤ) (hA : ∀ i : ℤ, i < a → IsZero (A i)) :
    Nonempty (Classes (Stage A a) ≃ Unit) := by
  have hzero (Y : DerivedCategory C) (hY : Stage A a Y) : IsZero Y := by
    have h (i : ℤ) : IsZero ((homologyFunctor C i).obj Y) := by
      by_cases hi : i < a
      · exact (hA i hi).of_iso (hY.1 i hi).some
      · exact hY.2 i (by omega)
    have hi : IsIso (0 : Y ⟶ 0) := (DerivedCategory.isIso_iff C _).mpr fun i => by
      rw [Functor.map_zero]
      let e := (h i).iso ((homologyFunctor C i).map_isZero (isZero_zero _))
      rw [← (h i).eq_of_src e.hom 0]
      infer_instance
    exact (isZero_zero _).of_iso (asIso (0 : Y ⟶ 0))
  let Z : (Stage A a).FullSubcategory := ⟨0,
    ⟨fun i hi => ⟨((homologyFunctor C i).map_isZero (isZero_zero _)).iso (hA i hi)⟩,
      fun i _ => (homologyFunctor C i).map_isZero (isZero_zero _)⟩⟩
  refine ⟨⟨fun _ => (), fun _ => Quotient.mk _ Z, ?_, fun x => by cases x; rfl⟩⟩
  intro x
  induction x using Quotient.inductionOn with
  | _ Y =>
    apply Quotient.sound
    exact ⟨(Stage A a).fullyFaithfulι.preimageIso ((hzero Z.obj Z.property).iso (hzero Y.obj Y.property))⟩

lemma stageBound {A : ℤ → C} {n : ℤ} {X : DerivedCategory C} (hX : Stage A n X) :
    X.IsLE (n - 1) := (isLE_iff _ _).mpr fun i hi => hX.2 i (by omega)

lemma triStep {A : ℤ → C} {n : ℤ} {X Y : DerivedCategory C} (hX : Stage A n X)
    {δ : Attachment X n (A n)} {f : X ⟶ Y} {g : Y ⟶ (singleFunctor C n).obj (A n)}
    (h : Triangle.mk f g δ ∈ distinguishedTriangles) : Step A n X Y := by
  let T := Triangle.mk f g δ
  have hT : T ∈ distinguishedTriangles := h
  have hle : T.obj₁.IsLE (n - 1) := stageBound hX
  have hz : T.obj₃.IsGE n := by change ((singleFunctor C n).obj (A n)).IsGE n; infer_instance
  have hz' : T.obj₃.IsLE n := by change ((singleFunctor C n).obj (A n)).IsLE n; infer_instance
  have hy : Y.IsLE n := stdT.isLE₂ T hT n
    (stdT.isLE_of_le T.obj₁ (n - 1) n (by omega)) hz'
  refine ⟨⟨?_, fun i hi => (isLE_iff _ _).mp hy i (by omega)⟩, ?_⟩
  · intro i hi
    by_cases hin : i < n
    · have : IsIso ((homologyFunctor C i).map f) := homFirst T hT i
        ((isGE_iff _ _).mp hz _ (by omega)) ((isGE_iff _ _).mp hz _ hin)
      exact ⟨(asIso ((homologyFunctor C i).map f)).symm ≪≫ (hX.1 i hin).some⟩
    · rw [show i = n by omega]
      have : IsIso ((homologyFunctor C n).map g) := homSecond T hT n
        ((isLE_iff _ _).mp hle _ (by omega)) ((isLE_iff _ _).mp hle _ (by omega))
      exact ⟨asIso ((homologyFunctor C n).map g) ≪≫
        (singleFunctorCompHomologyFunctorIso C n).app (A n)⟩
  · have : IsIso ((stdT.truncLT n).map f) := stdT.isIso₁_truncLT_map_of_isGE T hT n hz
    have : IsIso ((stdT.truncLTι n).app X) :=
      (stdT.isLE_iff_isIso_truncLTι_app (n - 1) n (by omega) X).mp hle
    exact ⟨(asIso ((stdT.truncLT n).map f)).symm ≪≫ asIso ((stdT.truncLTι n).app X)⟩

lemma triTransport {T : Triangle (DerivedCategory C)} (hT : T ∈ distinguishedTriangles)
    {X Y Z : DerivedCategory C} (e₁ : T.obj₁ ≅ X) (e₂ : T.obj₂ ≅ Y) (e₃ : T.obj₃ ≅ Z) :
    Triangle.mk (e₁.inv ≫ T.mor₁ ≫ e₂.hom) (e₂.inv ≫ T.mor₂ ≫ e₃.hom)
      (e₃.inv ≫ T.mor₃ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map e₁.hom)
      ∈ distinguishedTriangles := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁ e₂ e₃ ?_ ?_ ?_).symm
  · exact (e₁.hom_inv_id_assoc (T.mor₁ ≫ e₂.hom)).symm
  · exact (e₂.hom_inv_id_assoc (T.mor₂ ≫ e₃.hom)).symm
  · exact (e₃.hom_inv_id_assoc (T.mor₃ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map e₁.hom)).symm

abbrev OrbitRel {X : DerivedCategory C} {n : ℤ} {B : C} (δ ε : Attachment X n B) : Prop :=
  ∃ (α : X ≅ X) (β : B ≅ B),
    (singleFunctor C n).map β.inv ≫ δ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map α.hom = ε

abbrev Fits {X : DerivedCategory C} {n : ℤ} {B : C} (δ : Attachment X n B) (Y : DerivedCategory C) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ (singleFunctor C n).obj B), Triangle.mk f g δ ∈ distinguishedTriangles

lemma stepTri {A : ℤ → C} {n : ℤ} {X Y : DerivedCategory C} (hY : Step A n X Y) :
    ∃ δ : Attachment X n (A n), Fits δ Y := by
  let T := (stdT.triangleLTGE n).obj Y
  have hT : T ∈ distinguishedTriangles := stdT.triangleLTGE_distinguished n Y
  have hYle : (stdT (C := C)).IsLE Y n := (isLE_iff _ _).mpr fun i hi => hY.1.2 i (by omega)
  have : T.obj₃.IsGE n := by dsimp [T]; infer_instance
  have : T.obj₃.IsLE n := by
    change (stdT (C := C)).IsLE ((stdT.truncGE n).obj Y) n
    infer_instance
  have hle : T.obj₁.IsLE (n - 1) := by dsimp [T]; infer_instance
  obtain ⟨B, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ n
  have : IsIso ((homologyFunctor C n).map T.mor₂) := homSecond T hT n
    ((isLE_iff _ _).mp hle _ (by omega)) ((isLE_iff _ _).mp hle _ (by omega))
  let E := (homologyFunctor C n).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C n).app B
  let eB : B ≅ A n := E.symm ≪≫ (asIso ((homologyFunctor C n).map T.mor₂)).symm ≪≫
    (hY.1.1 n (by omega)).some
  exact ⟨_, _, _, triTransport hT hY.2.some (Iso.refl Y) (e ≪≫ (singleFunctor C n).mapIso eB)⟩

lemma fitsIso {X Y Y' : DerivedCategory C} {n : ℤ} {B : C} {δ : Attachment X n B}
    (h : Fits δ Y) (e : Y ≅ Y') : Fits δ Y' := by
  obtain ⟨f, g, h⟩ := h
  have hh := triTransport h (Iso.refl X) e (Iso.refl ((singleFunctor C n).obj B))
  change Triangle.mk (𝟙 X ≫ f ≫ e.hom) (e.inv ≫ g ≫ 𝟙 ((singleFunctor C n).obj B))
    (𝟙 ((singleFunctor C n).obj B) ≫ δ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (𝟙 X))
    ∈ distinguishedTriangles at hh
  exact ⟨f ≫ e.hom, e.inv ≫ g, by simpa only [Category.id_comp, Category.comp_id,
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id] using hh⟩

lemma orbitFits {X Y Y' : DerivedCategory C} {n : ℤ} {B : C} {δ ε : Attachment X n B}
    (h : Fits δ Y) (h' : Fits ε Y') (ho : OrbitRel δ ε) : IsIsomorphic Y Y' := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  obtain ⟨α, β, he⟩ := ho
  have hc : δ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map α.hom =
      (singleFunctor C n).map β.hom ≫ ε := by
    rw [← he, ← Category.assoc, ← Functor.map_comp, β.hom_inv_id,
      (singleFunctor C n).map_id, Category.id_comp]
  let I := isoTriangleOfIso₁₃ _ _ h h' α ((singleFunctor C n).mapIso β) hc
  exact ⟨(Triangle.π₂ : Triangle (DerivedCategory C) ⥤ DerivedCategory C).mapIso I⟩

lemma fitsOrbit {X Y Y' : DerivedCategory C} {n : ℤ} {B : C} {δ ε : Attachment X n B}
    (hx : X.IsLE (n - 1)) (h : Fits δ Y) (h' : Fits ε Y') (e : Y ≅ Y') : OrbitRel δ ε := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  have hz : ((singleFunctor C n).obj B).IsGE n := inferInstance
  obtain ⟨I, _⟩ := stdT.triangle_iso_exists h h' e (n - 1) n hx hz hx hz (by omega)
  let α : X ≅ X := (Triangle.π₁ : Triangle (DerivedCategory C) ⥤ DerivedCategory C).mapIso I
  let γ : (singleFunctor C n).obj B ≅ (singleFunctor C n).obj B :=
    (Triangle.π₃ : Triangle (DerivedCategory C) ⥤ DerivedCategory C).mapIso I
  let β := (singleFunctor C n).preimageIso γ
  refine ⟨α, β, ?_⟩
  have hc : δ ≫ (shiftFunctor (DerivedCategory C) (1 : ℤ)).map α.hom = γ.hom ≫ ε := I.hom.comm₃
  have hb : (singleFunctor C n).map β.inv = γ.inv := (singleFunctor C n).map_preimage γ.inv
  rw [hb, hc, γ.inv_hom_id_assoc]

lemma orbitRefl {X : DerivedCategory C} {n : ℤ} {B : C} (δ : Attachment X n B) : OrbitRel δ δ := by
  refine ⟨Iso.refl X, Iso.refl B, ?_⟩
  simp only [Iso.refl_inv, Iso.refl_hom, (singleFunctor C n).map_id,
    (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_id, Category.id_comp, Category.comp_id]

lemma classifyStep (A : ℤ → C) (n : ℤ) (X : DerivedCategory C) (hx : X.IsLE (n - 1))
    (cone : ∀ δ : Attachment X n (A n), ∃ Y : (Step A n X).FullSubcategory, Fits δ Y.obj)
    (attach : ∀ Y : (Step A n X).FullSubcategory, ∃ δ : Attachment X n (A n), Fits δ Y.obj) :
    ∃ e : AttachmentOrbits X n (A n) ≃ Classes (Step A n X),
      ∀ (δ : Attachment X n (A n)) (Y : (Step A n X).FullSubcategory),
        e (Quot.mk _ δ) = Quotient.mk _ Y ↔ Fits δ Y.obj := by
  classical
  choose M hM using cone
  let P := Step A n X
  let F : AttachmentOrbits X n (A n) → Classes P := Quot.lift (fun δ => Quotient.mk _ (M δ)) (by
    intro δ ε h
    apply Quotient.sound
    exact ⟨P.fullyFaithfulι.preimageIso (orbitFits (hM δ) (hM ε) h).some⟩)
  have hf (δ : Attachment X n (A n)) (Y : P.FullSubcategory) :
      F (Quot.mk _ δ) = Quotient.mk _ Y ↔ Fits δ Y.obj := by
    change Quotient.mk _ (M δ) = Quotient.mk _ Y ↔ Fits δ Y.obj
    constructor
    · intro h
      obtain ⟨I⟩ := Quotient.exact h
      exact fitsIso (hM δ) (P.ι.mapIso I)
    · intro h
      apply Quotient.sound
      exact ⟨P.fullyFaithfulι.preimageIso (orbitFits (hM δ) h (orbitRefl δ)).some⟩
  have hF : Function.Bijective F := by
    constructor
    · intro u v
      induction u using Quot.ind with
      | _ δ =>
        induction v using Quot.ind with
        | _ ε =>
          intro h
          exact Quot.sound (fitsOrbit hx (hM δ) (hM ε)
            (P.ι.mapIso ((Quotient.exact (show Quotient.mk _ (M δ) = Quotient.mk _ (M ε) from h)) :
              IsIsomorphic (M δ) (M ε)).some))
    · intro v
      induction v using Quotient.inductionOn with
      | _ Y =>
        obtain ⟨δ, h⟩ := attach Y
        exact ⟨Quot.mk _ δ, (hf δ Y).mpr h⟩
  exact ⟨Equiv.ofBijective F hF, hf⟩

end OMA.S_mo_489984

open OMA.S_mo_489984

theorem OMA.solution : type_of% @OMA.S_mo_489984.main := by
  intro C cat ab der A a b hab hA
  refine ⟨stageStart A a (fun i hi => hA i (Or.inl hi)), ?_, stageEnd A b (fun i hi => hA i (Or.inr hi))⟩
  intro n _ _
  refine ⟨fun Y => lowerStage A n Y.obj Y.property, ?_⟩
  intro X
  refine classifyStep A n X.obj (stageBound X.property) ?_ (fun Y => stepTri Y.property)
  intro δ
  obtain ⟨Y, f, g, h⟩ := distinguished_cocone_triangle₂ δ
  exact ⟨⟨Y, triStep X.property h⟩, f, g, h⟩
