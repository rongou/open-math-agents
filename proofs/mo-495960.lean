import OMAStatements.S_mo_495960
import Mathlib.CategoryTheory.Adjunction.Limits

namespace OMA.P_mo_495960

open CategoryTheory CategoryTheory.Limits OMA.S_mo_495960

/-! ### Section 1: General adjunction theorems in balanced categories -/

private lemma epi_counit_iff_faithful_right
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower) :
    (∀ Y, Epi (adj.counit.app Y)) ↔ fLower.Faithful := by
  constructor
  · intro hEpi
    refine ⟨fun {Y₁ Y₂} {u v} h => ?_⟩
    have : Epi (adj.counit.app Y₁) := hEpi Y₁
    rw [← cancel_epi (adj.counit.app Y₁)]
    have hu := adj.counit.naturality u
    have hv := adj.counit.naturality v
    simp only [Functor.id_map, Functor.comp_map] at hu hv
    rw [← hu, ← hv, h]
  · intro hFaith Y
    refine ⟨fun {Z} u v h => ?_⟩
    apply hFaith.map_injective
    have h1 := adj.right_triangle_components Y
    calc fLower.map u
        = 𝟙 (fLower.obj Y) ≫ fLower.map u := (Category.id_comp _).symm
      _ = adj.unit.app (fLower.obj Y) ≫ fLower.map (adj.counit.app Y) ≫ fLower.map u := by
          rw [← Category.assoc, h1]
      _ = adj.unit.app (fLower.obj Y) ≫ fLower.map (adj.counit.app Y ≫ u) := by
          rw [Functor.map_comp]
      _ = adj.unit.app (fLower.obj Y) ≫ fLower.map (adj.counit.app Y ≫ v) := by
          rw [h]
      _ = adj.unit.app (fLower.obj Y) ≫ fLower.map (adj.counit.app Y) ≫ fLower.map v := by
          rw [Functor.map_comp]
      _ = 𝟙 (fLower.obj Y) ≫ fLower.map v := by
          rw [← Category.assoc, h1]
      _ = fLower.map v := Category.id_comp _

private lemma mono_unit_iff_faithful_left
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower) :
    (∀ X, Mono (adj.unit.app X)) ↔ fStar.Faithful := by
  constructor
  · intro hMono
    refine ⟨fun {X₁ X₂} {u v} h => ?_⟩
    have : Mono (adj.unit.app X₂) := hMono X₂
    rw [← cancel_mono (adj.unit.app X₂)]
    have hu := adj.unit.naturality u
    have hv := adj.unit.naturality v
    simp only [Functor.id_map, Functor.comp_map] at hu hv
    rw [hu, hv, h]
  · intro hFaith X
    refine ⟨fun {Z} u v h => ?_⟩
    apply hFaith.map_injective
    have h1 := adj.left_triangle_components X
    calc fStar.map u
        = fStar.map u ≫ 𝟙 (fStar.obj X) := (Category.comp_id _).symm
      _ = fStar.map u ≫ fStar.map (adj.unit.app X) ≫ adj.counit.app (fStar.obj X) := by
          rw [h1]
      _ = fStar.map (u ≫ adj.unit.app X) ≫ adj.counit.app (fStar.obj X) := by
          rw [Functor.map_comp, Category.assoc]
      _ = fStar.map (v ≫ adj.unit.app X) ≫ adj.counit.app (fStar.obj X) := by
          rw [h]
      _ = fStar.map v ≫ fStar.map (adj.unit.app X) ≫ adj.counit.app (fStar.obj X) := by
          rw [Functor.map_comp, Category.assoc]
      _ = fStar.map v ≫ 𝟙 (fStar.obj X) := by
          rw [h1]
      _ = fStar.map v := Category.comp_id _

private lemma isIso_pair_of_comp_id_of_epi {C : Type 1} [Category.{0, 1} C]
    {A B : C} (s : A ⟶ B) (r : B ⟶ A) (hsr : s ≫ r = 𝟙 A) [Epi s] :
    IsIso s ∧ IsIso r := by
  have hrs : r ≫ s = 𝟙 B := by
    rw [← cancel_epi s, ← Category.assoc, hsr, Category.id_comp, Category.comp_id]
  exact ⟨⟨⟨r, hsr, hrs⟩⟩, ⟨⟨s, hrs, hsr⟩⟩⟩

private lemma isIso_pair_of_comp_id_of_mono {C : Type 1} [Category.{0, 1} C]
    {A B : C} (s : A ⟶ B) (r : B ⟶ A) (hsr : s ≫ r = 𝟙 A) [Mono r] :
    IsIso s ∧ IsIso r := by
  have hrs : r ≫ s = 𝟙 B := by
    rw [← cancel_mono r, Category.assoc, hsr, Category.comp_id, Category.id_comp]
  exact ⟨⟨⟨r, hsr, hrs⟩⟩, ⟨⟨s, hrs, hsr⟩⟩⟩

private lemma idempotent_of_epi_unit
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower)
    (hEpi : ∀ X, Epi (adj.unit.app X)) :
    IsIdempotentAdj adj := by
  have h1 : ∀ Y, IsIso (adj.unit.app (fLower.obj Y)) ∧ IsIso (fLower.map (adj.counit.app Y)) := by
    intro Y
    have : Epi (adj.unit.app (fLower.obj Y)) := hEpi (fLower.obj Y)
    exact isIso_pair_of_comp_id_of_epi (adj.unit.app (fLower.obj Y))
      (fLower.map (adj.counit.app Y)) (adj.right_triangle_components Y)
  have h2 : ∀ X, IsIso (fStar.map (adj.unit.app X)) ∧ IsIso (adj.counit.app (fStar.obj X)) := by
    intro X
    have hnat : fLower.map (fStar.map (adj.unit.app X)) = adj.unit.app (fLower.obj (fStar.obj X)) := by
      have : Epi (adj.unit.app X) := hEpi X
      rw [← cancel_epi (adj.unit.app X)]
      exact (adj.unit.naturality (adj.unit.app X)).symm
    have hinv : adj.counit.app (fStar.obj X) ≫ fStar.map (adj.unit.app X) =
        𝟙 (fStar.obj (fLower.obj (fStar.obj X))) := by
      apply (adj.homEquiv (fLower.obj (fStar.obj X)) (fStar.obj (fLower.obj (fStar.obj X)))).injective
      simp only [Adjunction.homEquiv_unit, Functor.map_comp, CategoryTheory.Functor.map_id]
      rw [← Category.assoc, adj.right_triangle_components (fStar.obj X), Category.id_comp, hnat]
      exact (Category.comp_id (adj.unit.app (fLower.obj (fStar.obj X)))).symm
    exact ⟨⟨⟨adj.counit.app (fStar.obj X), adj.left_triangle_components X, hinv⟩⟩,
           ⟨⟨fStar.map (adj.unit.app X), hinv, adj.left_triangle_components X⟩⟩⟩
  exact ⟨fun Y => (h1 Y).1, fun Y => (h1 Y).2, fun X => (h2 X).1, fun X => (h2 X).2⟩

private lemma idempotent_of_mono_counit
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower)
    (hMono : ∀ Y, Mono (adj.counit.app Y)) :
    IsIdempotentAdj adj := by
  have h2 : ∀ X, IsIso (fStar.map (adj.unit.app X)) ∧ IsIso (adj.counit.app (fStar.obj X)) := by
    intro X
    have : Mono (adj.counit.app (fStar.obj X)) := hMono (fStar.obj X)
    exact isIso_pair_of_comp_id_of_mono (fStar.map (adj.unit.app X))
      (adj.counit.app (fStar.obj X)) (adj.left_triangle_components X)
  have h1 : ∀ Y, IsIso (adj.unit.app (fLower.obj Y)) ∧ IsIso (fLower.map (adj.counit.app Y)) := by
    intro Y
    have hnat : fStar.map (fLower.map (adj.counit.app Y)) = adj.counit.app (fStar.obj (fLower.obj Y)) := by
      have : Mono (adj.counit.app Y) := hMono Y
      rw [← cancel_mono (adj.counit.app Y)]
      exact adj.counit.naturality (adj.counit.app Y)
    have hinv : fLower.map (adj.counit.app Y) ≫ adj.unit.app (fLower.obj Y) =
        𝟙 (fLower.obj (fStar.obj (fLower.obj Y))) := by
      apply (adj.homEquiv (fLower.obj (fStar.obj (fLower.obj Y))) (fStar.obj (fLower.obj Y))).symm.injective
      simp only [Adjunction.homEquiv_counit, Functor.map_comp, CategoryTheory.Functor.map_id,
        Category.id_comp]
      rw [Category.assoc, adj.left_triangle_components (fLower.obj Y)]
      exact (Category.comp_id (fStar.map (fLower.map (adj.counit.app Y)))).trans hnat
    exact ⟨⟨⟨fLower.map (adj.counit.app Y), adj.right_triangle_components Y, hinv⟩⟩,
           ⟨⟨adj.unit.app (fLower.obj Y), hinv, adj.right_triangle_components Y⟩⟩⟩
  exact ⟨fun Y => (h1 Y).1, fun Y => (h1 Y).2, fun X => (h2 X).1, fun X => (h2 X).2⟩

private lemma isIso_counit_of_epi_unit_of_epi_counit
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F] [Balanced F]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower)
    (hη : ∀ X, Epi (adj.unit.app X)) (hε : ∀ Y, Epi (adj.counit.app Y)) :
    ∀ Y, IsIso (adj.counit.app Y) := by
  have hIdem := idempotent_of_epi_unit adj hη
  have hFaith : fLower.Faithful := (epi_counit_iff_faithful_right adj).mp hε
  intro Y
  have : Epi (adj.counit.app Y) := hε Y
  have : IsIso (fLower.map (adj.counit.app Y)) := hIdem.2.1 Y
  have : Mono (adj.counit.app Y) := by
    refine ⟨fun {Z} u v h => ?_⟩
    apply hFaith.map_injective
    rw [← cancel_mono (fLower.map (adj.counit.app Y)), ← Functor.map_comp, ← Functor.map_comp, h]
  exact isIso_of_mono_of_epi (adj.counit.app Y)

private lemma isIso_unit_of_mono_unit_of_mono_counit
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F] [Balanced E]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower)
    (hη : ∀ X, Mono (adj.unit.app X)) (hε : ∀ Y, Mono (adj.counit.app Y)) :
    ∀ X, IsIso (adj.unit.app X) := by
  have hIdem := idempotent_of_mono_counit adj hε
  have hFaith : fStar.Faithful := (mono_unit_iff_faithful_left adj).mp hη
  intro X
  have : Mono (adj.unit.app X) := hη X
  have : IsIso (fStar.map (adj.unit.app X)) := hIdem.2.2.1 X
  have : Epi (adj.unit.app X) := by
    refine ⟨fun {Z} u v h => ?_⟩
    apply hFaith.map_injective
    rw [← cancel_epi (fStar.map (adj.unit.app X)), ← Functor.map_comp, ← Functor.map_comp, h]
  exact isIso_of_mono_of_epi (adj.unit.app X)

private lemma allowed_of_satisfiesStatus
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F] [Balanced E] [Balanced F]
    {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower)
    {sη sε : NatStatus}
    (hη : SatisfiesStatus adj.unit sη) (hε : SatisfiesStatus adj.counit sε) :
    Allowed sη sε := by
  intro hbad
  rcases hbad with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩
  · have hIso := isIso_unit_of_mono_unit_of_mono_counit adj hη.1 (fun Y => by
      have := hε Y; infer_instance)
    exact hη.2 (fun X => by have := hIso X; infer_instance)
  · have hIso := isIso_unit_of_mono_unit_of_mono_counit adj hη.1 hε.1
    exact hη.2 (fun X => by have := hIso X; infer_instance)
  · have hIso := isIso_counit_of_epi_unit_of_epi_counit adj (fun X => by
      have := hη X; infer_instance) hε.2
    exact hε.1 (fun Y => by have := hIso Y; infer_instance)
  · have hIso := isIso_counit_of_epi_unit_of_epi_counit adj hη.2 hε.2
    exact hε.1 (fun Y => by have := hIso Y; infer_instance)

/-! ### Section 2: Balancedness and pointwise mono/epi in `C ⥤ Type` -/

private lemma mono_iff_injective {C : Type} [SmallCategory C]
    {F G : C ⥤ Type} (α : F ⟶ G) :
    Mono α ↔ ∀ c, Function.Injective (α.app c) := by
  constructor
  · intro hMono c x y hxy
    let yx : coyoneda.obj (Opposite.op c) ⟶ F :=
      { app := fun _ => TypeCat.ofHom (fun u => F.map u x)
        naturality := fun _ _ g => by
          ext u
          change F.map (u ≫ g) x = F.map g (F.map u x)
          rw [Functor.map_comp]
          rfl }
    let yy : coyoneda.obj (Opposite.op c) ⟶ F :=
      { app := fun _ => TypeCat.ofHom (fun u => F.map u y)
        naturality := fun _ _ g => by
          ext u
          change F.map (u ≫ g) y = F.map g (F.map u y)
          rw [Functor.map_comp]
          rfl }
    have hcomp : yx ≫ α = yy ≫ α := by
      ext d u
      change α.app d (F.map u x) = α.app d (F.map u y)
      have hx := ConcreteCategory.congr_hom (α.naturality u) x
      have hy := ConcreteCategory.congr_hom (α.naturality u) y
      change α.app d (F.map u x) = G.map u (α.app c x) at hx
      change α.app d (F.map u y) = G.map u (α.app c y) at hy
      rw [hx, hy, hxy]
    have heq : yx = yy := (cancel_mono α).mp hcomp
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app heq c) (𝟙 c)
    have hx := ConcreteCategory.congr_hom (F.map_id c) x
    have hy := ConcreteCategory.congr_hom (F.map_id c) y
    exact hx.symm.trans (h1.trans hy)
  · intro hInj
    refine ⟨fun {H} u v h => ?_⟩
    ext c x
    apply hInj c
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h c) x

private def pushoutRel {C : Type} [SmallCategory C]
    {F G : C ⥤ Type} (α : F ⟶ G) (c : C) :
    G.obj c ⊕ G.obj c → G.obj c ⊕ G.obj c → Prop
  | a, b => a = b ∨ ∃ z : G.obj c, (∃ x : F.obj c, α.app c x = z) ∧
      ((a = Sum.inl z ∧ b = Sum.inr z) ∨ (a = Sum.inr z ∧ b = Sum.inl z))

private lemma pushoutRel_equiv {C : Type} [SmallCategory C]
    {F G : C ⥤ Type} (α : F ⟶ G) (c : C) :
    Equivalence (pushoutRel α c) where
  refl _ := Or.inl rfl
  symm := by
    rintro a b (rfl | ⟨z, hz, h1 | h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨z, hz, Or.inr ⟨h1.2, h1.1⟩⟩
    · exact Or.inr ⟨z, hz, Or.inl ⟨h2.2, h2.1⟩⟩
  trans := by
    rintro a b d (rfl | ⟨z₁, hz₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) hbd
    · exact hbd
    · rcases hbd with rfl | ⟨z₂, hz₂, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
      · exact Or.inr ⟨z₁, hz₁, Or.inl ⟨rfl, rfl⟩⟩
      · cases h1
      · cases h2; exact Or.inl rfl
    · rcases hbd with rfl | ⟨z₂, hz₂, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
      · exact Or.inr ⟨z₁, hz₁, Or.inr ⟨rfl, rfl⟩⟩
      · cases h1; exact Or.inl rfl
      · cases h2

private def pushoutSetoid {C : Type} [SmallCategory C]
    {F G : C ⥤ Type} (α : F ⟶ G) (c : C) : Setoid (G.obj c ⊕ G.obj c) :=
  ⟨pushoutRel α c, pushoutRel_equiv α c⟩

private lemma epi_iff_surjective {C : Type} [SmallCategory C]
    {F G : C ⥤ Type} (α : F ⟶ G) :
    Epi α ↔ ∀ c, Function.Surjective (α.app c) := by
  constructor
  · intro hEpi c y
    let Q : C ⥤ Type :=
      { obj := fun d => Quotient (pushoutSetoid α d)
        map := fun {d₁ d₂} f => TypeCat.ofHom <|
          Quotient.lift (fun s => Quotient.mk (pushoutSetoid α d₂) (Sum.map (G.map f) (G.map f) s))
            (by
              rintro a b (rfl | ⟨z, ⟨x, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
              · rfl
              · apply Quotient.sound
                refine Or.inr ⟨G.map f (α.app d₁ x), ⟨F.map f x, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
                exact ConcreteCategory.congr_hom (α.naturality f) x
              · apply Quotient.sound
                refine Or.inr ⟨G.map f (α.app d₁ x), ⟨F.map f x, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
                exact ConcreteCategory.congr_hom (α.naturality f) x)
        map_id := fun d => by
          ext q
          refine Quotient.inductionOn q fun s => ?_
          rcases s with a | a
          · exact congrArg (fun z => Quotient.mk (pushoutSetoid α d) (Sum.inl z))
              (ConcreteCategory.congr_hom (G.map_id d) a)
          · exact congrArg (fun z => Quotient.mk (pushoutSetoid α d) (Sum.inr z))
              (ConcreteCategory.congr_hom (G.map_id d) a)
        map_comp := fun {d₁ d₂ d₃} f g => by
          ext q
          refine Quotient.inductionOn q fun s => ?_
          rcases s with a | a
          · exact congrArg (fun z => Quotient.mk (pushoutSetoid α d₃) (Sum.inl z))
              (ConcreteCategory.congr_hom (G.map_comp f g) a)
          · exact congrArg (fun z => Quotient.mk (pushoutSetoid α d₃) (Sum.inr z))
              (ConcreteCategory.congr_hom (G.map_comp f g) a) }
    let i₁ : G ⟶ Q :=
      { app := fun d => TypeCat.ofHom (fun z => Quotient.mk (pushoutSetoid α d) (Sum.inl z))
        naturality := fun _ _ _ => rfl }
    let i₂ : G ⟶ Q :=
      { app := fun d => TypeCat.ofHom (fun z => Quotient.mk (pushoutSetoid α d) (Sum.inr z))
        naturality := fun _ _ _ => rfl }
    have hcomp : α ≫ i₁ = α ≫ i₂ := by
      ext d x
      apply Quotient.sound
      exact Or.inr ⟨α.app d x, ⟨x, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have heq : i₁ = i₂ := (cancel_epi α).mp hcomp
    have hq : Quotient.mk (pushoutSetoid α c) (Sum.inl y) =
        Quotient.mk (pushoutSetoid α c) (Sum.inr y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app heq c) y
    have hrel := Quotient.exact hq
    rcases hrel with h | ⟨z, ⟨x, hxz⟩, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · cases h
    · cases h1; exact ⟨x, hxz⟩
    · cases h2
  · intro hSurj
    refine ⟨fun {H} u v h => ?_⟩
    ext c y
    obtain ⟨x, rfl⟩ := hSurj c y
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h c) x

private lemma balanced_functor_type (C : Type) [SmallCategory C] : Balanced (C ⥤ Type) := by
  refine ⟨fun {F G} α hMono hEpi => ?_⟩
  have hInj := (mono_iff_injective α).mp hMono
  have hSurj := (epi_iff_surjective α).mp hEpi
  have : ∀ c, IsIso (α.app c) := fun c => by
    let e := Equiv.ofBijective (α.app c) ⟨hInj c, hSurj c⟩
    exact ⟨⟨TypeCat.ofHom e.symm, by ext x; exact e.left_inv x, by ext y; exact e.right_inv y⟩⟩
  exact NatIso.isIso_of_isIso_app α

private lemma preservesFiniteLimits_of_isRightAdjoint
    {E F : Type 1} [Category.{0, 1} E] [Category.{0, 1} F]
    {L : F ⥤ E} {R : E ⥤ F} (adj : L ⊣ R) :
    PreservesFiniteLimits R := by
  have : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  infer_instance

/-! ### Section 3: Composition helpers for adjunctions -/

private lemma satisfiesStatus_of_iso_right
    {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D]
    {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (hβ : ∀ X, IsIso (β.app X)) (s : NatStatus) :
    SatisfiesStatus (α ≫ β) s ↔ SatisfiesStatus α s := by
  have hM : ∀ X, Mono ((α ≫ β).app X) ↔ Mono (α.app X) := fun X => by
    have := hβ X
    rw [NatTrans.comp_app]
    exact ⟨fun _ => mono_of_mono (α.app X) (β.app X), fun _ => mono_comp (α.app X) (β.app X)⟩
  have hE : ∀ X, Epi ((α ≫ β).app X) ↔ Epi (α.app X) := fun X => by
    have := hβ X
    rw [NatTrans.comp_app]
    refine ⟨fun _ => ?_, fun _ => epi_comp (α.app X) (β.app X)⟩
    have : α.app X = (α.app X ≫ β.app X) ≫ inv (β.app X) := by simp
    rw [this]; exact epi_comp _ _
  have hI : ∀ X, IsIso ((α ≫ β).app X) ↔ IsIso (α.app X) := fun X => by
    have := hβ X
    rw [NatTrans.comp_app]
    refine ⟨fun _ => ?_, fun _ => inferInstance⟩
    have : α.app X = (α.app X ≫ β.app X) ≫ inv (β.app X) := by simp
    rw [this]; infer_instance
  cases s <;> simp only [SatisfiesStatus, hM, hE, hI]

private lemma satisfiesStatus_of_iso_left
    {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D]
    {F G H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (hα : ∀ X, IsIso (α.app X)) (s : NatStatus) :
    SatisfiesStatus (α ≫ β) s ↔ SatisfiesStatus β s := by
  have hM : ∀ X, Mono ((α ≫ β).app X) ↔ Mono (β.app X) := fun X => by
    have := hα X
    rw [NatTrans.comp_app]
    refine ⟨fun _ => ?_, fun _ => mono_comp (α.app X) (β.app X)⟩
    have : β.app X = inv (α.app X) ≫ (α.app X ≫ β.app X) := by simp
    rw [this]; exact mono_comp _ _
  have hE : ∀ X, Epi ((α ≫ β).app X) ↔ Epi (β.app X) := fun X => by
    have := hα X
    rw [NatTrans.comp_app]
    exact ⟨fun _ => epi_of_epi (α.app X) (β.app X), fun _ => epi_comp (α.app X) (β.app X)⟩
  have hI : ∀ X, IsIso ((α ≫ β).app X) ↔ IsIso (β.app X) := fun X => by
    have := hα X
    rw [NatTrans.comp_app]
    refine ⟨fun _ => ?_, fun _ => inferInstance⟩
    have : β.app X = inv (α.app X) ≫ (α.app X ≫ β.app X) := by simp
    rw [this]; infer_instance
  cases s <;> simp only [SatisfiesStatus, hM, hE, hI]

private lemma satisfiesStatus_comp_unit_of_iso
    {C₁ C₂ C₃ : Type 1} [Category.{0, 1} C₁] [Category.{0, 1} C₂] [Category.{0, 1} C₃]
    {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} (adj₁ : L₁ ⊣ R₁)
    {L₂ : C₂ ⥤ C₃} {R₂ : C₃ ⥤ C₂} (adj₂ : L₂ ⊣ R₂)
    (h₂ : ∀ X, IsIso (adj₂.unit.app X)) (s : NatStatus) :
    SatisfiesStatus (adj₁.comp adj₂).unit s ↔ SatisfiesStatus adj₁.unit s := by
  have hcomp : (adj₁.comp adj₂).unit =
      adj₁.unit ≫ Functor.whiskerLeft L₁ (Functor.whiskerRight adj₂.unit R₁) := by
    ext X; simp [Adjunction.comp_unit_app]
  rw [hcomp]
  apply satisfiesStatus_of_iso_right
  intro X
  have := h₂ (L₁.obj X)
  change IsIso (R₁.map (adj₂.unit.app (L₁.obj X)))
  infer_instance

private lemma satisfiesStatus_comp_counit_of_iso
    {C₁ C₂ C₃ : Type 1} [Category.{0, 1} C₁] [Category.{0, 1} C₂] [Category.{0, 1} C₃]
    {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} (adj₁ : L₁ ⊣ R₁)
    {L₂ : C₂ ⥤ C₃} {R₂ : C₃ ⥤ C₂} (adj₂ : L₂ ⊣ R₂)
    (h₁ : ∀ Y, IsIso (adj₁.counit.app Y)) (s : NatStatus) :
    SatisfiesStatus (adj₁.comp adj₂).counit s ↔ SatisfiesStatus adj₂.counit s := by
  have hcomp : (adj₁.comp adj₂).counit =
      Functor.whiskerLeft R₂ (Functor.whiskerRight adj₁.counit L₂) ≫ adj₂.counit := by
    ext Y; simp [Adjunction.comp_counit_app]
  rw [hcomp]
  apply satisfiesStatus_of_iso_left
  intro Y
  have := h₁ (R₂.obj Y)
  change IsIso (L₂.map (adj₁.counit.app (R₂.obj Y)))
  infer_instance

/-! ### Section 4: Tiny base categories and the primitive geometric morphisms -/

/-- 1-object trivial category (`CatUnit ⥤ Type` is `Set`). -/
private inductive CatUnit : Type | pt

private instance : SmallCategory CatUnit where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

/-- 2-object discrete category (`CatBool ⥤ Type` is `Set × Set`). -/
private inductive CatBool : Type | f | t

private instance : SmallCategory CatBool where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp u v := ⟨u.down.trans v.down⟩

/-- 1-object groupoid for `ℤ/2ℤ` (`CatZ2 ⥤ Type` is `ℤ/2ℤ`-sets). -/
private inductive CatZ2 : Type | pt

private instance : SmallCategory CatZ2 where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- 1-object category for the 2-element idempotent monoid `{1, e}` with `e² = e`. -/
private inductive CatIdem : Type | pt

private instance : SmallCategory CatIdem where
  Hom _ _ := Bool
  id _ := false
  comp a b := a || b
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Walking arrow `z ⟶ o` (`CatArrow ⥤ Type` is `Set^→`). -/
private inductive CatArrow : Type | z | o

private instance : SmallCategory CatArrow where
  Hom a b := PLift (a = .z ∨ b = .o)
  id a := ⟨by cases a <;> simp⟩
  comp {a b c} u v := by
    refine ⟨?_⟩
    cases a <;> cases b <;> cases c
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases u.down with h | h <;> cases h
    · exact Or.inr rfl
    · rcases v.down with h | h <;> cases h
    · exact Or.inr rfl

/-- Disjoint union `CatZ2 ⊔ CatUnit` (`CatZ2Plus1 ⥤ Type` is `Set^(ℤ/2ℤ) × Set`). -/
private inductive CatZ2Plus1 : Type | z2 | pt

private def Z2Plus1Hom : CatZ2Plus1 → CatZ2Plus1 → Type
  | .z2, .z2 => Bool
  | .pt, .pt => Unit
  | .z2, .pt => Empty
  | .pt, .z2 => Empty

private instance : SmallCategory CatZ2Plus1 where
  Hom := Z2Plus1Hom
  id
    | .z2 => false
    | .pt => ()
  comp {a b c} u v := by
    cases a <;> cases b <;> cases c
    · exact xor u v
    · exact Empty.elim v
    · exact Empty.elim u
    · exact Empty.elim u
    · exact Empty.elim u
    · exact Empty.elim u
    · exact Empty.elim v
    · exact ()
  id_comp {a b} f := by
    cases a <;> cases b
    · cases f <;> rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · rfl
  comp_id {a b} f := by
    cases a <;> cases b
    · cases f <;> rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · rfl
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases f <;> cases g <;> cases h <;> rfl

/-- Bundled geometric morphism between presheaf topoi. -/
private structure GeomMorph (C D : Type) [SmallCategory C] [SmallCategory D] where
  fStar : (C ⥤ Type) ⥤ (D ⥤ Type)
  fLower : (D ⥤ Type) ⥤ (C ⥤ Type)
  adj : fStar ⊣ fLower
  pres : PreservesFiniteLimits fStar

private def GeomMorph.comp {C₁ C₂ C₃ : Type}
    [SmallCategory C₁] [SmallCategory C₂] [SmallCategory C₃]
    (g₁ : GeomMorph C₁ C₂) (g₂ : GeomMorph C₂ C₃) : GeomMorph C₁ C₃ where
  fStar := g₁.fStar ⋙ g₂.fStar
  fLower := g₂.fLower ⋙ g₁.fLower
  adj := g₁.adj.comp g₂.adj
  pres := by
    have := g₁.pres
    have := g₂.pres
    exact comp_preservesFiniteLimits g₁.fStar g₂.fStar

/-! #### Primitive 1: Identity `Set → Set` : `(isIso, isIso)` -/

private def gmId : GeomMorph CatUnit CatUnit where
  fStar := 𝟭 _
  fLower := 𝟭 _
  adj := Adjunction.id
  pres := inferInstance

private lemma gmId_status :
    SatisfiesStatus gmId.adj.unit .isIso ∧ SatisfiesStatus gmId.adj.counit .isIso := by
  refine ⟨fun X => inferInstanceAs (IsIso (𝟙 X)), fun Y => inferInstanceAs (IsIso (𝟙 Y))⟩

/-! #### Primitive 2: `Set^(ℤ/2ℤ) → Set` (trivial action ⊣ fixed points) : `(isIso, strictMono)` -/

private def hypStar : (CatUnit ⥤ Type) ⥤ (CatZ2 ⥤ Type) where
  obj X :=
    { obj := fun _ => X.obj .pt
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .pt
      naturality := fun _ _ _ => rfl }

private def hypLower : (CatZ2 ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj Y :=
    { obj := fun _ => { y : Y.obj .pt // Y.map (show CatZ2.pt ⟶ CatZ2.pt from true) y = y }
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map {Y₁ Y₂} u :=
    { app := fun _ => TypeCat.ofHom fun y => ⟨u.app .pt y.1, by
        have hnat := ConcreteCategory.congr_hom (u.naturality (show CatZ2.pt ⟶ CatZ2.pt from true)) y.1
        change u.app .pt (Y₁.map (show CatZ2.pt ⟶ CatZ2.pt from true) y.1) =
          Y₂.map (show CatZ2.pt ⟶ CatZ2.pt from true) (u.app .pt y.1) at hnat
        rw [← hnat, y.2]⟩
      naturality := fun _ _ _ => rfl }

private def hypAdj : hypStar ⊣ hypLower :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom fun x => ⟨x, rfl⟩
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext x
                apply Subtype.ext
                exact ConcreteCategory.congr_hom (X.map_id .pt) x }
          naturality := fun _ _ _ => by ext c x; rfl }
      counit :=
        { app := fun Y =>
            { app := fun _ => TypeCat.ofHom fun y => y.1
              naturality := fun {a b} g => by
                cases a; cases b
                ext y
                cases g
                · exact (ConcreteCategory.congr_hom (Y.map_id .pt) y.1).symm
                · exact y.2.symm }
          naturality := fun _ _ _ => by ext c y; rfl }
      left_triangle := by ext X c x; rfl
      right_triangle := by ext Y c y; rfl }

private def hypShriek : (CatZ2 ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj Y :=
    { obj := fun _ =>
        Quot (fun y₁ y₂ : Y.obj .pt => Y.map (show CatZ2.pt ⟶ CatZ2.pt from true) y₁ = y₂)
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map {Y₁ Y₂} u :=
    { app := fun _ => TypeCat.ofHom <|
        Quot.lift (fun y => Quot.mk _ (u.app .pt y)) (fun y₁ y₂ h => by
          apply Quot.sound
          have hnat := ConcreteCategory.congr_hom (u.naturality (show CatZ2.pt ⟶ CatZ2.pt from true)) y₁
          change u.app .pt (Y₁.map (show CatZ2.pt ⟶ CatZ2.pt from true) y₁) =
            Y₂.map (show CatZ2.pt ⟶ CatZ2.pt from true) (u.app .pt y₁) at hnat
          rw [← hnat, h])
      naturality := fun _ _ _ => rfl }
  map_id Y := by
    ext c q; cases c
    refine Quot.inductionOn q fun _ => rfl
  map_comp {Y₁ Y₂ Y₃} u v := by
    ext c q; cases c
    refine Quot.inductionOn q fun _ => rfl

private def hypShriekAdj : hypShriek ⊣ hypStar :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y =>
            { app := fun _ => TypeCat.ofHom fun y => Quot.mk _ y
              naturality := fun {a b} g => by
                cases a; cases b
                ext y
                cases g
                · exact congrArg (Quot.mk _) (ConcreteCategory.congr_hom (Y.map_id .pt) y)
                · exact (Quot.sound (r := fun y₁ y₂ =>
                    Y.map (show CatZ2.pt ⟶ CatZ2.pt from true) y₁ = y₂) rfl).symm }
          naturality := fun _ _ _ => by ext c y; rfl }
      counit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom (Quot.lift id (fun _ _ h => h))
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext q
                refine Quot.inductionOn q fun x => ?_
                exact (ConcreteCategory.congr_hom (X.map_id .pt) x).symm }
          naturality := fun _ _ _ => by
            ext c q; cases c
            refine Quot.inductionOn q fun _ => rfl }
      left_triangle := by
        ext Y c q; cases c
        refine Quot.inductionOn q fun _ => rfl
      right_triangle := by ext X c x; rfl }

private def gmHyp : GeomMorph CatUnit CatZ2 where
  fStar := hypStar
  fLower := hypLower
  adj := hypAdj
  pres := preservesFiniteLimits_of_isRightAdjoint hypShriekAdj

private lemma gmHyp_status :
    SatisfiesStatus gmHyp.adj.unit .isIso ∧ SatisfiesStatus gmHyp.adj.counit .strictMono := by
  refine ⟨fun X => ?_, ⟨fun Y => ?_, fun hEpi => ?_⟩⟩
  · refine ⟨⟨{ app := fun _ => TypeCat.ofHom fun y => y.1,
               naturality := fun {a b} f => by
                 cases a; cases b; cases f
                 ext y
                 exact (ConcreteCategory.congr_hom (X.map_id .pt) y.1).symm }, ?_, ?_⟩⟩
    · ext c x; rfl
    · ext c y; rfl
  · rw [mono_iff_injective]
    intro c x y h
    cases c
    exact Subtype.ext h
  · let Yreg : CatZ2 ⥤ Type :=
      { obj := fun _ => Bool
        map := fun g => TypeCat.ofHom (fun b => xor g b)
        map_id := fun _ => by ext b; cases b <;> rfl
        map_comp := fun f g => by ext b; cases f <;> cases g <;> cases b <;> rfl }
    have hSurj := (epi_iff_surjective (gmHyp.adj.counit.app Yreg)).mp (hEpi Yreg) .pt
    obtain ⟨⟨b, hb⟩, _⟩ := hSurj false
    cases b <;> cases hb

/-! #### Primitive 3: `Set^→ → Set` (constant ⊣ eval₀) : `(isIso, neither)` -/

private def connStar : (CatUnit ⥤ Type) ⥤ (CatArrow ⥤ Type) where
  obj X :=
    { obj := fun _ => X.obj .pt
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .pt
      naturality := fun _ _ _ => rfl }

private def connLower : (CatArrow ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj Y :=
    { obj := fun _ => Y.obj .z
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .z
      naturality := fun _ _ _ => rfl }

private def connAdj : connStar ⊣ connLower :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X =>
            { app := fun _ => 𝟙 _
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext x
                exact ConcreteCategory.congr_hom (X.map_id .pt) x }
          naturality := fun _ _ _ => by ext c x; rfl }
      counit :=
        { app := fun Y =>
            { app := fun a => match a with
                | .z => 𝟙 _
                | .o => Y.map (show CatArrow.z ⟶ CatArrow.o from ⟨Or.inl rfl⟩)
              naturality := fun {a b} f => by
                cases a <;> cases b
                · ext x
                  exact (ConcreteCategory.congr_hom (Y.map_id .z) x).symm
                · rfl
                · rcases f.down with h | h <;> cases h
                · ext x
                  exact (ConcreteCategory.congr_hom (Y.map_id .o) _).symm }
          naturality := fun {Y₁ Y₂} u => by
            ext a x
            cases a
            · rfl
            · exact (ConcreteCategory.congr_hom
                (u.naturality (show CatArrow.z ⟶ CatArrow.o from ⟨Or.inl rfl⟩)) x).symm }
      left_triangle := by ext X a x; cases a <;> rfl
      right_triangle := by ext Y a x; rfl }

private def connShriek : (CatArrow ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj Y :=
    { obj := fun _ => Y.obj .o
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .o
      naturality := fun _ _ _ => rfl }

private def connShriekAdj : connShriek ⊣ connStar :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y =>
            { app := fun a => match a with
                | .z => Y.map (show CatArrow.z ⟶ CatArrow.o from ⟨Or.inl rfl⟩)
                | .o => 𝟙 _
              naturality := fun {a b} f => by
                cases a <;> cases b
                · ext x
                  exact congrArg (Y.map (show CatArrow.z ⟶ CatArrow.o from ⟨Or.inl rfl⟩))
                    (ConcreteCategory.congr_hom (Y.map_id .z) x)
                · rfl
                · rcases f.down with h | h <;> cases h
                · ext x
                  exact ConcreteCategory.congr_hom (Y.map_id .o) x }
          naturality := fun {Y₁ Y₂} u => by
            ext a x
            cases a
            · exact (ConcreteCategory.congr_hom
                (u.naturality (show CatArrow.z ⟶ CatArrow.o from ⟨Or.inl rfl⟩)) x).symm
            · rfl }
      counit :=
        { app := fun X =>
            { app := fun _ => 𝟙 _
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext x
                exact (ConcreteCategory.congr_hom (X.map_id .pt) x).symm }
          naturality := fun _ _ _ => by ext c x; rfl }
      left_triangle := by ext Y a x; rfl
      right_triangle := by ext X a x; cases a <;> rfl }

private def gmConn : GeomMorph CatUnit CatArrow where
  fStar := connStar
  fLower := connLower
  adj := connAdj
  pres := preservesFiniteLimits_of_isRightAdjoint connShriekAdj

private lemma gmConn_status :
    SatisfiesStatus gmConn.adj.unit .isIso ∧ SatisfiesStatus gmConn.adj.counit .neither := by
  refine ⟨fun X => ?_, ⟨fun hMono => ?_, fun hEpi => ?_⟩⟩
  · refine ⟨⟨{ app := fun _ => 𝟙 _,
               naturality := fun {a b} f => by
                 cases a; cases b; cases f
                 ext x
                 exact (ConcreteCategory.congr_hom (X.map_id .pt) x).symm }, ?_, ?_⟩⟩ <;>
      (ext c x; rfl)
  · let Y₁ : CatArrow ⥤ Type :=
      { obj := fun a => match a with | .z => Bool | .o => Unit
        map := fun {a b} f => match a, b, f with
          | .z, .z, _ => 𝟙 _
          | .z, .o, _ => TypeCat.ofHom fun _ => ()
          | .o, .z, f => False.elim (by rcases f.down with h | h <;> cases h)
          | .o, .o, _ => 𝟙 _
        map_id := fun a => by cases a <;> rfl
        map_comp := fun {a b c} f g => by
          cases a <;> cases b <;> cases c
          · rfl
          · ext x
          · rcases g.down with h | h <;> cases h
          · ext x
          · rcases f.down with h | h <;> cases h
          · rcases f.down with h | h <;> cases h
          · rcases g.down with h | h <;> cases h
          · rfl }
    have hInj := (mono_iff_injective (gmConn.adj.counit.app Y₁)).mp (hMono Y₁) .o
    have hEq : false = true := hInj rfl
    cases hEq
  · let Y₂ : CatArrow ⥤ Type :=
      { obj := fun a => match a with | .z => Empty | .o => Unit
        map := fun {a b} f => match a, b, f with
          | .z, .z, _ => 𝟙 _
          | .z, .o, _ => TypeCat.ofHom Empty.elim
          | .o, .z, f => False.elim (by rcases f.down with h | h <;> cases h)
          | .o, .o, _ => 𝟙 _
        map_id := fun a => by cases a <;> rfl
        map_comp := fun {a b c} f g => by
          cases a <;> cases b <;> cases c
          · rfl
          · ext x
          · rcases g.down with h | h <;> cases h
          · ext x
          · rcases f.down with h | h <;> cases h
          · rcases f.down with h | h <;> cases h
          · rcases g.down with h | h <;> cases h
          · rfl }
    have hSurj := (epi_iff_surjective (gmConn.adj.counit.app Y₂)).mp (hEpi Y₂) .o
    obtain ⟨x, _⟩ := hSurj ()
    exact Empty.elim x

/-! #### Primitive 4: `Set → Set^(ℤ/2ℤ)` (forgetful ⊣ cofree) : `(strictMono, strictEpi)` -/

private def fgStar : (CatZ2 ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj X :=
    { obj := fun _ => X.obj .pt
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .pt
      naturality := fun _ _ _ => rfl }

private def fgLower : (CatUnit ⥤ Type) ⥤ (CatZ2 ⥤ Type) where
  obj Y :=
    { obj := fun _ => Bool → Y.obj .pt
      map := fun g => TypeCat.ofHom fun φ h => φ (xor g h)
      map_id := fun _ => by ext φ h; cases h <;> rfl
      map_comp := fun f g => by ext φ h; cases f <;> cases g <;> cases h <;> rfl }
  map u :=
    { app := fun _ => TypeCat.ofHom fun φ h => u.app .pt (φ h)
      naturality := fun _ _ _ => rfl }

private def fgAdj : fgStar ⊣ fgLower :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom fun x g => X.map (show CatZ2.pt ⟶ CatZ2.pt from g) x
              naturality := fun {a b} f => by
                cases a; cases b
                ext x; funext g
                exact (ConcreteCategory.congr_hom (X.map_comp (show CatZ2.pt ⟶ CatZ2.pt from f)
                  (show CatZ2.pt ⟶ CatZ2.pt from g)) x).symm }
          naturality := fun {X₁ X₂} u => by
            ext c x; cases c; funext g
            exact (ConcreteCategory.congr_hom (u.naturality (show CatZ2.pt ⟶ CatZ2.pt from g)) x).symm }
      counit :=
        { app := fun Y =>
            { app := fun _ => TypeCat.ofHom fun φ => φ false
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext φ
                exact (ConcreteCategory.congr_hom (Y.map_id .pt) (φ false)).symm }
          naturality := fun _ _ _ => by ext c φ; rfl }
      left_triangle := by
        ext X c x; cases c
        exact ConcreteCategory.congr_hom (X.map_id .pt) x
      right_triangle := by
        ext Y c φ; cases c; funext g
        cases g <;> rfl }

private def fgShriek : (CatUnit ⥤ Type) ⥤ (CatZ2 ⥤ Type) where
  obj Y :=
    { obj := fun _ => Bool × Y.obj .pt
      map := fun g => TypeCat.ofHom fun p => (xor g p.1, p.2)
      map_id := fun _ => by ext ⟨b, y⟩ <;> cases b <;> rfl
      map_comp := fun f g => by ext ⟨b, y⟩ <;> cases f <;> cases g <;> cases b <;> rfl }
  map u :=
    { app := fun _ => TypeCat.ofHom fun p => (p.1, u.app .pt p.2)
      naturality := fun _ _ _ => rfl }

private def fgShriekAdj : fgShriek ⊣ fgStar :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y =>
            { app := fun _ => TypeCat.ofHom fun y => (false, y)
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext y
                apply Prod.ext
                · rfl
                · exact ConcreteCategory.congr_hom (Y.map_id .pt) y }
          naturality := fun _ _ _ => by ext c y; rfl }
      counit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom fun p => X.map (show CatZ2.pt ⟶ CatZ2.pt from p.1) p.2
              naturality := fun {a b} f => by
                cases a; cases b
                ext ⟨g, x⟩
                change X.map (show CatZ2.pt ⟶ CatZ2.pt from xor f g) x =
                  X.map (show CatZ2.pt ⟶ CatZ2.pt from f) (X.map (show CatZ2.pt ⟶ CatZ2.pt from g) x)
                have h := ConcreteCategory.congr_hom (X.map_comp (show CatZ2.pt ⟶ CatZ2.pt from g)
                  (show CatZ2.pt ⟶ CatZ2.pt from f)) x
                have hcomm : xor f g = xor g f := by cases f <;> cases g <;> rfl
                rw [hcomm]
                exact h }
          naturality := fun {X₁ X₂} u => by
            ext c ⟨g, x⟩; cases c
            exact (ConcreteCategory.congr_hom (u.naturality (show CatZ2.pt ⟶ CatZ2.pt from g)) x).symm }
      left_triangle := by
        ext Y c ⟨g, y⟩; cases c
        change (xor g false, y) = (g, y)
        cases g <;> rfl
      right_triangle := by
        ext X c x; cases c
        exact ConcreteCategory.congr_hom (X.map_id .pt) x }

private def gmFg : GeomMorph CatZ2 CatUnit where
  fStar := fgStar
  fLower := fgLower
  adj := fgAdj
  pres := preservesFiniteLimits_of_isRightAdjoint fgShriekAdj

private lemma gmFg_status :
    SatisfiesStatus gmFg.adj.unit .strictMono ∧ SatisfiesStatus gmFg.adj.counit .strictEpi := by
  refine ⟨⟨fun X => ?_, fun hEpi => ?_⟩, ⟨fun hMono => ?_, fun Y => ?_⟩⟩
  · rw [mono_iff_injective]
    intro c x y h
    cases c
    have h0 := congrFun h false
    have hx := ConcreteCategory.congr_hom (X.map_id .pt) x
    have hy := ConcreteCategory.congr_hom (X.map_id .pt) y
    exact hx.symm.trans (h0.trans hy)
  · let Xtriv : CatZ2 ⥤ Type :=
      { obj := fun _ => Bool, map := fun _ => 𝟙 _,
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    have hSurj := (epi_iff_surjective (gmFg.adj.unit.app Xtriv)).mp (hEpi Xtriv) .pt
    obtain ⟨b, hb⟩ := hSurj id
    have h1 : b = false := congrFun hb false
    have h2 : b = true := congrFun hb true
    rw [h1] at h2; cases h2
  · let Ybool : CatUnit ⥤ Type :=
      { obj := fun _ => Bool, map := fun _ => 𝟙 _,
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    have hInj := (mono_iff_injective (gmFg.adj.counit.app Ybool)).mp (hMono Ybool) .pt
    have hEq : (fun _ : Bool => false) = (fun b : Bool => b) := hInj rfl
    have h1 := congrFun hEq true
    cases h1
  · rw [epi_iff_surjective]
    intro c y
    cases c
    exact ⟨fun _ => y, rfl⟩

/-! #### Primitive 5: `Set × Set → Set` (diagonal ⊣ product) : `(strictMono, neither)` -/

private def diagStar : (CatUnit ⥤ Type) ⥤ (CatBool ⥤ Type) where
  obj X :=
    { obj := fun _ => X.obj .pt
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .pt
      naturality := fun _ _ _ => rfl }

private def diagLower : (CatBool ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj Y :=
    { obj := fun _ => Y.obj .f × Y.obj .t
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => TypeCat.ofHom fun p => (u.app .f p.1, u.app .t p.2)
      naturality := fun _ _ _ => rfl }

private def diagAdj : diagStar ⊣ diagLower :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom fun x => (x, x)
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext x
                have h := ConcreteCategory.congr_hom (X.map_id .pt) x
                exact Prod.ext h h }
          naturality := fun _ _ _ => by ext c x; rfl }
      counit :=
        { app := fun Y =>
            { app := fun b => TypeCat.ofHom fun p => match b with | .f => p.1 | .t => p.2
              naturality := fun {a b} f => by
                rcases f with ⟨rfl⟩
                ext p
                cases a
                · exact (ConcreteCategory.congr_hom (Y.map_id .f) p.1).symm
                · exact (ConcreteCategory.congr_hom (Y.map_id .t) p.2).symm }
          naturality := fun {Y₁ Y₂} u => by ext b p; cases b <;> rfl }
      left_triangle := by ext X b x; cases b <;> rfl
      right_triangle := by ext Y c p; rfl }

private def diagShriek : (CatBool ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj Y :=
    { obj := fun _ => Y.obj .f ⊕ Y.obj .t
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => TypeCat.ofHom (Sum.map (u.app .f) (u.app .t))
      naturality := fun _ _ _ => rfl }
  map_id Y := by ext c s; cases s <;> rfl
  map_comp u v := by ext c s; cases s <;> rfl

private def diagShriekAdj : diagShriek ⊣ diagStar :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y =>
            { app := fun b => match b with | .f => TypeCat.ofHom Sum.inl | .t => TypeCat.ofHom Sum.inr
              naturality := fun {a b} f => by
                rcases f with ⟨rfl⟩
                ext x
                cases a
                · exact congrArg Sum.inl (ConcreteCategory.congr_hom (Y.map_id .f) x)
                · exact congrArg Sum.inr (ConcreteCategory.congr_hom (Y.map_id .t) x) }
          naturality := fun {Y₁ Y₂} u => by ext b x; cases b <;> rfl }
      counit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom fun s => match s with | Sum.inl x => x | Sum.inr x => x
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext s
                cases s with
                | inl x => exact (ConcreteCategory.congr_hom (X.map_id .pt) x).symm
                | inr x => exact (ConcreteCategory.congr_hom (X.map_id .pt) x).symm }
          naturality := fun _ _ _ => by ext c s; cases s <;> rfl }
      left_triangle := by ext Y c s; cases s <;> rfl
      right_triangle := by ext X b x; cases b <;> rfl }

private def gmDiag : GeomMorph CatUnit CatBool where
  fStar := diagStar
  fLower := diagLower
  adj := diagAdj
  pres := preservesFiniteLimits_of_isRightAdjoint diagShriekAdj

private lemma gmDiag_status :
    SatisfiesStatus gmDiag.adj.unit .strictMono ∧ SatisfiesStatus gmDiag.adj.counit .neither := by
  refine ⟨⟨fun X => ?_, fun hEpi => ?_⟩, ⟨fun hMono => ?_, fun hEpi => ?_⟩⟩
  · rw [mono_iff_injective]
    intro c x y h
    exact congrArg Prod.fst h
  · let Xbool : CatUnit ⥤ Type :=
      { obj := fun _ => Bool, map := fun _ => 𝟙 _,
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    have hSurj := (epi_iff_surjective (gmDiag.adj.unit.app Xbool)).mp (hEpi Xbool) .pt
    obtain ⟨b, hb⟩ := hSurj (false, true)
    have h1 : b = false := congrArg Prod.fst hb
    have h2 : b = true := congrArg Prod.snd hb
    rw [h1] at h2; cases h2
  · let Y₁ : CatBool ⥤ Type :=
      { obj := fun _ => Bool, map := fun _ => 𝟙 _,
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    have hInj := (mono_iff_injective (gmDiag.adj.counit.app Y₁)).mp (hMono Y₁) .f
    have hEq : (false, false) = (false, true) := hInj rfl
    have h2 := congrArg Prod.snd hEq
    cases h2
  · let Y₂ : CatBool ⥤ Type :=
      { obj := fun b => match b with | .f => Empty | .t => Unit
        map := fun {a b} f => by rcases f with ⟨rfl⟩; exact 𝟙 _
        map_id := fun _ => rfl
        map_comp := fun {a b c} f g => by rcases f with ⟨rfl⟩; rcases g with ⟨rfl⟩; rfl }
    have hSurj := (epi_iff_surjective (gmDiag.adj.counit.app Y₂)).mp (hEpi Y₂) .t
    obtain ⟨p, _⟩ := hSurj ()
    exact Empty.elim p.1

/-! #### Primitive 6: `Set → Set^M` (idempotent monoid `M = {1, e}`) : `(strictEpi, isIso)` -/

private def idemStar : (CatIdem ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj X :=
    { obj := fun _ => { x : X.obj .pt // X.map (show CatIdem.pt ⟶ CatIdem.pt from true) x = x }
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map {X₁ X₂} u :=
    { app := fun _ => TypeCat.ofHom fun x => ⟨u.app .pt x.1, by
        have hnat := ConcreteCategory.congr_hom (u.naturality (show CatIdem.pt ⟶ CatIdem.pt from true)) x.1
        change u.app .pt (X₁.map (show CatIdem.pt ⟶ CatIdem.pt from true) x.1) =
          X₂.map (show CatIdem.pt ⟶ CatIdem.pt from true) (u.app .pt x.1) at hnat
        rw [← hnat, x.2]⟩
      naturality := fun _ _ _ => rfl }

private def idemLower : (CatUnit ⥤ Type) ⥤ (CatIdem ⥤ Type) where
  obj Y :=
    { obj := fun _ => Y.obj .pt
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .pt
      naturality := fun _ _ _ => rfl }

private def idemAdj : idemStar ⊣ idemLower :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom fun x =>
                ⟨X.map (show CatIdem.pt ⟶ CatIdem.pt from true) x, by
                  have h := ConcreteCategory.congr_hom
                    (X.map_comp (show CatIdem.pt ⟶ CatIdem.pt from true)
                      (show CatIdem.pt ⟶ CatIdem.pt from true)) x
                  exact h.symm⟩
              naturality := fun {a b} g => by
                cases a; cases b
                ext x
                apply Subtype.ext
                cases g
                · exact congrArg (X.map (show CatIdem.pt ⟶ CatIdem.pt from true))
                    (ConcreteCategory.congr_hom (X.map_id .pt) x)
                · exact (ConcreteCategory.congr_hom
                    (X.map_comp (show CatIdem.pt ⟶ CatIdem.pt from true)
                      (show CatIdem.pt ⟶ CatIdem.pt from true)) x).symm }
          naturality := fun {X₁ X₂} u => by
            ext c x; cases c
            apply Subtype.ext
            exact (ConcreteCategory.congr_hom
              (u.naturality (show CatIdem.pt ⟶ CatIdem.pt from true)) x).symm }
      counit :=
        { app := fun Y =>
            { app := fun _ => TypeCat.ofHom fun y => y.1
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext y
                exact (ConcreteCategory.congr_hom (Y.map_id .pt) y.1).symm }
          naturality := fun _ _ _ => by ext c y; rfl }
      left_triangle := by
        ext X c x; cases c
        exact Subtype.ext x.2
      right_triangle := by ext Y c y; rfl }

private def idemLeftAdj : idemLower ⊣ idemStar :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y =>
            { app := fun _ => TypeCat.ofHom fun y => ⟨y, rfl⟩
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext y
                apply Subtype.ext
                exact ConcreteCategory.congr_hom (Y.map_id .pt) y }
          naturality := fun _ _ _ => by ext c y; rfl }
      counit :=
        { app := fun X =>
            { app := fun _ => TypeCat.ofHom fun x => x.1
              naturality := fun {a b} g => by
                cases a; cases b
                ext x
                cases g
                · exact (ConcreteCategory.congr_hom (X.map_id .pt) x.1).symm
                · exact x.2.symm }
          naturality := fun _ _ _ => by ext c x; rfl }
      left_triangle := by ext Y c y; rfl
      right_triangle := by ext X c x; rfl }

private def gmIdem : GeomMorph CatIdem CatUnit where
  fStar := idemStar
  fLower := idemLower
  adj := idemAdj
  pres := preservesFiniteLimits_of_isRightAdjoint idemLeftAdj

private lemma gmIdem_status :
    SatisfiesStatus gmIdem.adj.unit .strictEpi ∧ SatisfiesStatus gmIdem.adj.counit .isIso := by
  refine ⟨⟨fun hMono => ?_, fun X => ?_⟩, fun Y => ?_⟩
  · let Xreg : CatIdem ⥤ Type :=
      { obj := fun _ => Bool
        map := fun g => TypeCat.ofHom (fun b => g || b)
        map_id := fun _ => by ext b; cases b <;> rfl
        map_comp := fun f g => by ext b; cases f <;> cases g <;> cases b <;> rfl }
    have hInj := (mono_iff_injective (gmIdem.adj.unit.app Xreg)).mp (hMono Xreg) .pt
    have hEq : false = true := hInj rfl
    cases hEq
  · rw [epi_iff_surjective]
    intro c ⟨x, hx⟩
    cases c
    exact ⟨x, Subtype.ext hx⟩
  · refine ⟨⟨{ app := fun _ => TypeCat.ofHom fun y => ⟨y, rfl⟩,
               naturality := fun {a b} f => by
                 cases a; cases b; cases f
                 ext y
                 apply Subtype.ext
                 exact ConcreteCategory.congr_hom (Y.map_id .pt) y }, ?_, ?_⟩⟩
    · ext c y; rfl
    · ext c y; rfl

/-! #### Primitive 7: `Set → Set × Set` (projection ⊣ pad with terminal) : `(neither, isIso)` -/

private def projStar : (CatBool ⥤ Type) ⥤ (CatUnit ⥤ Type) where
  obj X :=
    { obj := fun _ => X.obj .f
      map := fun _ => 𝟙 _
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map u :=
    { app := fun _ => u.app .f
      naturality := fun _ _ _ => rfl }

private def projLower : (CatUnit ⥤ Type) ⥤ (CatBool ⥤ Type) where
  obj Y :=
    { obj := fun b => match b with | .f => Y.obj .pt | .t => Unit
      map := fun {a b} f => match a, b, f with
        | .f, .f, _ => 𝟙 _
        | .t, .t, _ => 𝟙 _
      map_id := fun a => by cases a <;> rfl
      map_comp := fun {a b c} f g => by
        rcases f with ⟨rfl⟩; rcases g with ⟨rfl⟩; cases a <;> rfl }
  map u :=
    { app := fun b => match b with | .f => u.app .pt | .t => 𝟙 _
      naturality := fun {a b} f => by rcases f with ⟨rfl⟩; cases a <;> rfl }

private def projAdj : projStar ⊣ projLower :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X =>
            { app := fun b => match b with | .f => 𝟙 _ | .t => TypeCat.ofHom fun _ => ()
              naturality := fun {a b} f => by
                rcases f with ⟨rfl⟩
                ext x
                cases a
                · exact ConcreteCategory.congr_hom (X.map_id .f) x
                · rfl }
          naturality := fun {X₁ X₂} u => by ext b x; cases b <;> rfl }
      counit :=
        { app := fun Y =>
            { app := fun _ => 𝟙 _
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext y
                exact (ConcreteCategory.congr_hom (Y.map_id .pt) y).symm }
          naturality := fun _ _ _ => by ext c y; rfl }
      left_triangle := by ext X c x; rfl
      right_triangle := by ext Y b y; cases b <;> rfl }

private def projShriek : (CatUnit ⥤ Type) ⥤ (CatBool ⥤ Type) where
  obj Y :=
    { obj := fun b => match b with | .f => Y.obj .pt | .t => Empty
      map := fun {a b} f => match a, b, f with
        | .f, .f, _ => 𝟙 _
        | .t, .t, _ => 𝟙 _
      map_id := fun a => by cases a <;> rfl
      map_comp := fun {a b c} f g => by
        rcases f with ⟨rfl⟩; rcases g with ⟨rfl⟩; cases a <;> rfl }
  map u :=
    { app := fun b => match b with | .f => u.app .pt | .t => TypeCat.ofHom Empty.elim
      naturality := fun {a b} f => by
        rcases f with ⟨rfl⟩
        cases a
        · rfl
        · ext x; exact Empty.elim x }
  map_id Y := by ext b x; cases b; rfl; exact Empty.elim x
  map_comp u v := by ext b x; cases b; rfl; exact Empty.elim x

private def projShriekAdj : projShriek ⊣ projStar :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y =>
            { app := fun _ => 𝟙 _
              naturality := fun {a b} f => by
                cases a; cases b; cases f
                ext y
                exact ConcreteCategory.congr_hom (Y.map_id .pt) y }
          naturality := fun _ _ _ => by ext c y; rfl }
      counit :=
        { app := fun X =>
            { app := fun b => match b with | .f => 𝟙 _ | .t => TypeCat.ofHom Empty.elim
              naturality := fun {a b} f => by
                rcases f with ⟨rfl⟩
                ext x
                cases a
                · exact (ConcreteCategory.congr_hom (X.map_id .f) x).symm
                · exact Empty.elim x }
          naturality := fun {X₁ X₂} u => by
            ext b x; cases b
            · rfl
            · exact Empty.elim x }
      left_triangle := by ext Y b x; cases b; rfl; exact Empty.elim x
      right_triangle := by ext X c x; rfl }

private def gmProj : GeomMorph CatBool CatUnit where
  fStar := projStar
  fLower := projLower
  adj := projAdj
  pres := preservesFiniteLimits_of_isRightAdjoint projShriekAdj

private lemma gmProj_status :
    SatisfiesStatus gmProj.adj.unit .neither ∧ SatisfiesStatus gmProj.adj.counit .isIso := by
  refine ⟨⟨fun hMono => ?_, fun hEpi => ?_⟩, fun Y => ?_⟩
  · let X₁ : CatBool ⥤ Type :=
      { obj := fun _ => Bool, map := fun _ => 𝟙 _,
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    have hInj := (mono_iff_injective (gmProj.adj.unit.app X₁)).mp (hMono X₁) .t
    have hEq : false = true := hInj rfl
    cases hEq
  · let X₂ : CatBool ⥤ Type :=
      { obj := fun b => match b with | .f => Unit | .t => Empty
        map := fun {a b} f => match a, b, f with
          | .f, .f, _ => 𝟙 _
          | .t, .t, _ => 𝟙 _
        map_id := fun a => by cases a <;> rfl
        map_comp := fun {a b c} f g => by
          rcases f with ⟨rfl⟩; rcases g with ⟨rfl⟩; cases a <;> rfl }
    have hSurj := (epi_iff_surjective (gmProj.adj.unit.app X₂)).mp (hEpi X₂) .t
    obtain ⟨x, _⟩ := hSurj ()
    exact Empty.elim x
  · refine ⟨⟨{ app := fun _ => 𝟙 _,
               naturality := fun {a b} f => by
                 cases a; cases b; cases f
                 ext y
                 exact ConcreteCategory.congr_hom (Y.map_id .pt) y }, ?_, ?_⟩⟩ <;>
      (ext c y; rfl)

/-! #### Primitive 8 (for cell `(neither, strictEpi)`): `Set^(ℤ/2ℤ) → Set^(ℤ/2ℤ) × Set` -/

private def projZ2Star : (CatZ2Plus1 ⥤ Type) ⥤ (CatZ2 ⥤ Type) where
  obj X :=
    { obj := fun _ => X.obj .z2
      map := fun g => X.map (show CatZ2Plus1.z2 ⟶ CatZ2Plus1.z2 from g)
      map_id := fun _ => X.map_id .z2
      map_comp := fun f g => X.map_comp (show CatZ2Plus1.z2 ⟶ CatZ2Plus1.z2 from f)
        (show CatZ2Plus1.z2 ⟶ CatZ2Plus1.z2 from g) }
  map u :=
    { app := fun _ => u.app .z2
      naturality := fun _ _ g => u.naturality (show CatZ2Plus1.z2 ⟶ CatZ2Plus1.z2 from g) }

private def projZ2Lower : (CatZ2 ⥤ Type) ⥤ (CatZ2Plus1 ⥤ Type) where
  obj Y :=
    { obj := fun a => match a with | .z2 => Y.obj .pt | .pt => Unit
      map := fun {a b} f => match a, b with
        | .z2, .z2 => Y.map (show CatZ2.pt ⟶ CatZ2.pt from f)
        | .pt, .pt => 𝟙 _
        | .z2, .pt => Empty.elim f
        | .pt, .z2 => Empty.elim f
      map_id := fun a => by cases a; exact Y.map_id .pt; rfl
      map_comp := fun {a b c} f g => by
        cases a <;> cases b <;> cases c <;>
          first | exact Y.map_comp (show CatZ2.pt ⟶ CatZ2.pt from f)
                    (show CatZ2.pt ⟶ CatZ2.pt from g) |
            rfl | exact Empty.elim f | exact Empty.elim g }
  map u :=
    { app := fun a => match a with | .z2 => u.app .pt | .pt => 𝟙 _
      naturality := fun {a b} f => by
        cases a <;> cases b
        · exact u.naturality (show CatZ2.pt ⟶ CatZ2.pt from f)
        · exact Empty.elim f
        · exact Empty.elim f
        · rfl }

private def projZ2Adj : projZ2Star ⊣ projZ2Lower :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X =>
            { app := fun a => match a with | .z2 => 𝟙 _ | .pt => TypeCat.ofHom fun _ => ()
              naturality := fun {a b} f => by
                cases a <;> cases b
                · rfl
                · exact Empty.elim f
                · exact Empty.elim f
                · rfl }
          naturality := fun {X₁ X₂} u => by ext a x; cases a <;> rfl }
      counit :=
        { app := fun Y => { app := fun _ => 𝟙 _, naturality := fun _ _ _ => rfl }
          naturality := fun _ _ _ => by ext c y; rfl }
      left_triangle := by ext X c x; rfl
      right_triangle := by ext Y a y; cases a <;> rfl }

private def projZ2Shriek : (CatZ2 ⥤ Type) ⥤ (CatZ2Plus1 ⥤ Type) where
  obj Y :=
    { obj := fun a => match a with | .z2 => Y.obj .pt | .pt => Empty
      map := fun {a b} f => match a, b with
        | .z2, .z2 => Y.map (show CatZ2.pt ⟶ CatZ2.pt from f)
        | .pt, .pt => TypeCat.ofHom Empty.elim
        | .z2, .pt => Empty.elim f
        | .pt, .z2 => Empty.elim f
      map_id := fun a => by
        cases a
        · exact Y.map_id .pt
        · ext x; exact Empty.elim x
      map_comp := fun {a b c} f g => by
        cases a <;> cases b <;> cases c <;>
          first | exact Y.map_comp (show CatZ2.pt ⟶ CatZ2.pt from f)
                    (show CatZ2.pt ⟶ CatZ2.pt from g) |
            (ext x; exact Empty.elim x) | exact Empty.elim f | exact Empty.elim g }
  map u :=
    { app := fun a => match a with | .z2 => u.app .pt | .pt => TypeCat.ofHom Empty.elim
      naturality := fun {a b} f => by
        cases a <;> cases b
        · exact u.naturality (show CatZ2.pt ⟶ CatZ2.pt from f)
        · exact Empty.elim f
        · exact Empty.elim f
        · ext x; exact Empty.elim x }
  map_id Y := by ext a x; cases a; rfl; exact Empty.elim x
  map_comp u v := by ext a x; cases a; rfl; exact Empty.elim x

private def projZ2ShriekAdj : projZ2Shriek ⊣ projZ2Star :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun Y => { app := fun _ => 𝟙 _, naturality := fun _ _ _ => rfl }
          naturality := fun _ _ _ => by ext c y; rfl }
      counit :=
        { app := fun X =>
            { app := fun a => match a with | .z2 => 𝟙 _ | .pt => TypeCat.ofHom Empty.elim
              naturality := fun {a b} f => by
                cases a <;> cases b
                · rfl
                · exact Empty.elim f
                · exact Empty.elim f
                · ext x; exact Empty.elim x }
          naturality := fun {X₁ X₂} u => by
            ext a x; cases a
            · rfl
            · exact Empty.elim x }
      left_triangle := by ext Y a x; cases a; rfl; exact Empty.elim x
      right_triangle := by ext X c x; rfl }

private def gmProjZ2 : GeomMorph CatZ2Plus1 CatZ2 where
  fStar := projZ2Star
  fLower := projZ2Lower
  adj := projZ2Adj
  pres := preservesFiniteLimits_of_isRightAdjoint projZ2ShriekAdj

private lemma gmProjZ2_counit_iso : ∀ Y, IsIso (gmProjZ2.adj.counit.app Y) := fun _ =>
  ⟨⟨{ app := fun _ => 𝟙 _, naturality := fun _ _ _ => rfl },
    by ext c y; rfl, by ext c y; rfl⟩⟩

private lemma gmNeitherStrictEpi_status :
    SatisfiesStatus (gmProjZ2.comp gmFg).adj.unit .neither ∧
    SatisfiesStatus (gmProjZ2.comp gmFg).adj.counit .strictEpi := by
  refine ⟨⟨fun hMono => ?_, fun hEpi => ?_⟩, ?_⟩
  · let X₁ : CatZ2Plus1 ⥤ Type :=
      { obj := fun _ => Bool
        map := fun {a b} f => by
          cases a <;> cases b
          · exact 𝟙 _
          · exact Empty.elim f
          · exact Empty.elim f
          · exact 𝟙 _
        map_id := fun a => by cases a <;> rfl
        map_comp := fun {a b c} f g => by
          cases a <;> cases b <;> cases c <;>
            first | rfl | exact Empty.elim f | exact Empty.elim g }
    have hInj := (mono_iff_injective ((gmProjZ2.comp gmFg).adj.unit.app X₁)).mp (hMono X₁) .pt
    have hEq : false = true := hInj rfl
    cases hEq
  · let X₂ : CatZ2Plus1 ⥤ Type :=
      { obj := fun a => match a with | .z2 => Unit | .pt => Empty
        map := fun {a b} f => by
          cases a <;> cases b
          · exact 𝟙 _
          · exact Empty.elim f
          · exact Empty.elim f
          · exact TypeCat.ofHom Empty.elim
        map_id := fun a => by cases a; rfl; ext x; exact Empty.elim x
        map_comp := fun {a b c} f g => by
          cases a <;> cases b <;> cases c <;>
            first | rfl | (ext x; exact Empty.elim x) |
              exact Empty.elim f | exact Empty.elim g }
    have hSurj := (epi_iff_surjective ((gmProjZ2.comp gmFg).adj.unit.app X₂)).mp (hEpi X₂) .pt
    obtain ⟨x, _⟩ := hSurj ()
    exact Empty.elim x
  · exact (satisfiesStatus_comp_counit_of_iso gmProjZ2.adj gmFg.adj
      gmProjZ2_counit_iso .strictEpi).mpr gmFg_status.2

/-! ### Section 5: Assemble all 12 realizable cells and prove `OMA.solution` -/

private lemma realize_allowed (sη sε : NatStatus) (h : Allowed sη sε) :
    ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
      (fStar : (C ⥤ Type) ⥤ (D ⥤ Type)) (fLower : (D ⥤ Type) ⥤ (C ⥤ Type))
      (adj : fStar ⊣ fLower),
      PreservesFiniteLimits fStar ∧
      SatisfiesStatus adj.unit sη ∧
      SatisfiesStatus adj.counit sε := by
  cases sη <;> cases sε
  · exact ⟨CatUnit, CatUnit, inferInstance, inferInstance, gmId.fStar, gmId.fLower,
      gmId.adj, gmId.pres, gmId_status.1, gmId_status.2⟩
  · exact ⟨CatUnit, CatZ2, inferInstance, inferInstance, gmHyp.fStar, gmHyp.fLower,
      gmHyp.adj, gmHyp.pres, gmHyp_status.1, gmHyp_status.2⟩
  · exfalso; exact h (Or.inr ⟨Or.inl rfl, rfl⟩)
  · exact ⟨CatUnit, CatArrow, inferInstance, inferInstance, gmConn.fStar, gmConn.fLower,
      gmConn.adj, gmConn.pres, gmConn_status.1, gmConn_status.2⟩
  · exfalso; exact h (Or.inl ⟨rfl, Or.inl rfl⟩)
  · exfalso; exact h (Or.inl ⟨rfl, Or.inr rfl⟩)
  · exact ⟨CatZ2, CatUnit, inferInstance, inferInstance, gmFg.fStar, gmFg.fLower,
      gmFg.adj, gmFg.pres, gmFg_status.1, gmFg_status.2⟩
  · exact ⟨CatUnit, CatBool, inferInstance, inferInstance, gmDiag.fStar, gmDiag.fLower,
      gmDiag.adj, gmDiag.pres, gmDiag_status.1, gmDiag_status.2⟩
  · exact ⟨CatIdem, CatUnit, inferInstance, inferInstance, gmIdem.fStar, gmIdem.fLower,
      gmIdem.adj, gmIdem.pres, gmIdem_status.1, gmIdem_status.2⟩
  · let g := gmIdem.comp gmHyp
    exact ⟨CatIdem, CatZ2, inferInstance, inferInstance, g.fStar, g.fLower, g.adj, g.pres,
      (satisfiesStatus_comp_unit_of_iso gmIdem.adj gmHyp.adj gmHyp_status.1 .strictEpi).mpr
        gmIdem_status.1,
      (satisfiesStatus_comp_counit_of_iso gmIdem.adj gmHyp.adj gmIdem_status.2 .strictMono).mpr
        gmHyp_status.2⟩
  · exfalso; exact h (Or.inr ⟨Or.inr rfl, rfl⟩)
  · let g := gmIdem.comp gmConn
    exact ⟨CatIdem, CatArrow, inferInstance, inferInstance, g.fStar, g.fLower, g.adj, g.pres,
      (satisfiesStatus_comp_unit_of_iso gmIdem.adj gmConn.adj gmConn_status.1 .strictEpi).mpr
        gmIdem_status.1,
      (satisfiesStatus_comp_counit_of_iso gmIdem.adj gmConn.adj gmIdem_status.2 .neither).mpr
        gmConn_status.2⟩
  · exact ⟨CatBool, CatUnit, inferInstance, inferInstance, gmProj.fStar, gmProj.fLower,
      gmProj.adj, gmProj.pres, gmProj_status.1, gmProj_status.2⟩
  · let g := gmProj.comp gmHyp
    exact ⟨CatBool, CatZ2, inferInstance, inferInstance, g.fStar, g.fLower, g.adj, g.pres,
      (satisfiesStatus_comp_unit_of_iso gmProj.adj gmHyp.adj gmHyp_status.1 .neither).mpr
        gmProj_status.1,
      (satisfiesStatus_comp_counit_of_iso gmProj.adj gmHyp.adj gmProj_status.2 .strictMono).mpr
        gmHyp_status.2⟩
  · let g := gmProjZ2.comp gmFg
    exact ⟨CatZ2Plus1, CatUnit, inferInstance, inferInstance, g.fStar, g.fLower, g.adj, g.pres,
      gmNeitherStrictEpi_status.1, gmNeitherStrictEpi_status.2⟩
  · let g := gmProj.comp gmConn
    exact ⟨CatBool, CatArrow, inferInstance, inferInstance, g.fStar, g.fLower, g.adj, g.pres,
      (satisfiesStatus_comp_unit_of_iso gmProj.adj gmConn.adj gmConn_status.1 .neither).mpr
        gmProj_status.1,
      (satisfiesStatus_comp_counit_of_iso gmProj.adj gmConn.adj gmProj_status.2 .neither).mpr
        gmConn_status.2⟩

end OMA.P_mo_495960

theorem OMA.solution : type_of% @OMA.S_mo_495960.main := by
  refine ⟨?_, ?_⟩
  · intro E F _ _ _ _ fStar fLower adj
    exact ⟨OMA.P_mo_495960.epi_counit_iff_faithful_right adj,
           OMA.P_mo_495960.mono_unit_iff_faithful_left adj,
           OMA.P_mo_495960.idempotent_of_epi_unit adj,
           OMA.P_mo_495960.idempotent_of_mono_counit adj,
           fun _ _ hη hε => OMA.P_mo_495960.allowed_of_satisfiesStatus adj hη hε⟩
  · intro sη sε
    constructor
    · exact OMA.P_mo_495960.realize_allowed sη sε
    · rintro ⟨C, D, _, _, fStar, fLower, adj, _, hη, hε⟩
      have := OMA.P_mo_495960.balanced_functor_type C
      have := OMA.P_mo_495960.balanced_functor_type D
      exact OMA.P_mo_495960.allowed_of_satisfiesStatus adj hη hε
