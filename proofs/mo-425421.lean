import OMAStatements.S_mo_425421

open CategoryTheory
open scoped Bicategory

namespace OMA.S_mo_425421

section Helpers

lemma isoCommaHom_ext {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    {F : C₁ ⥤ D} {G : C₂ ⥤ D} {x y : IsoComma F G} {m₁ m₂ : x ⟶ y}
    (hl : m₁.left = m₂.left) (hr : m₁.right = m₂.right) : m₁ = m₂ := by
  cases m₁
  cases m₂
  congr

/-- Construct an isomorphism in `IsoComma F G` from component isomorphisms satisfying the
compatibility square. -/
def isoCommaIsoMk {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
    {F : C₁ ⥤ D} {G : C₂ ⥤ D} {x y : IsoComma F G}
    (el : x.left ≅ y.left) (er : x.right ≅ y.right)
    (hw : F.map el.hom ≫ y.iso.hom = x.iso.hom ≫ G.map er.hom) : x ≅ y where
  hom := { left := el.hom, right := er.hom, w := hw }
  inv :=
    { left := el.inv
      right := er.inv
      w := by
        have h1 : F.map el.inv ≫ x.iso.hom = y.iso.hom ≫ G.map er.inv := by
          calc
            F.map el.inv ≫ x.iso.hom
                = F.map el.inv ≫ (x.iso.hom ≫ G.map er.hom) ≫ G.map er.inv := by
                  rw [Category.assoc, ← G.map_comp, er.hom_inv_id, G.map_id, Category.comp_id]
            _ = F.map el.inv ≫ (F.map el.hom ≫ y.iso.hom) ≫ G.map er.inv := by
                  rw [← hw]
            _ = (F.map (el.inv ≫ el.hom)) ≫ y.iso.hom ≫ G.map er.inv := by
                  rw [F.map_comp, Category.assoc, Category.assoc]
            _ = y.iso.hom ≫ G.map er.inv := by
                  rw [el.inv_hom_id, F.map_id, Category.id_comp]
        exact h1 }
  hom_inv_id := isoCommaHom_ext el.hom_inv_id er.hom_inv_id
  inv_hom_id := isoCommaHom_ext el.inv_hom_id er.inv_hom_id

end Helpers

section Part1Equivalence

/-- Part 1: In any bicategory `C`, the concise Hom-category definition of a 2-fiber product
is logically equivalent to the elementary Stacks Project / nLab definition. -/
lemma concise_iff_stacks {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) :
    IsConciseTwoFiberProduct c ↔ IsStacksTwoFiberProduct c := by
  constructor
  · intro hconc
    refine ⟨?_, ?_⟩
    · intro Z a b ψ
      have : (twoFiberComparison c Z).IsEquivalence := hconc Z
      let y : IsoComma (postcompFunctor Z f) (postcompFunctor Z g) :=
        { left := a, right := b, iso := ψ }
      let h : Z ⟶ c.pt := (twoFiberComparison c Z).objPreimage y
      let e : (twoFiberComparison c Z).obj h ≅ y := (twoFiberComparison c Z).objObjPreimageIso y
      let α : h ≫ c.fst ≅ a :=
        { hom := e.hom.left
          inv := e.inv.left
          hom_inv_id := congrArg IsoCommaHom.left e.hom_inv_id
          inv_hom_id := congrArg IsoCommaHom.left e.inv_hom_id }
      let β : h ≫ c.snd ≅ b :=
        { hom := e.hom.right
          inv := e.inv.right
          hom_inv_id := congrArg IsoCommaHom.right e.hom_inv_id
          inv_hom_id := congrArg IsoCommaHom.right e.inv_hom_id }
      refine ⟨h, α, β, ?_⟩
      have hw := e.hom.w
      dsimp [twoFiberComparison, postcompFunctor, y] at hw
      rw [Bicategory.whiskerLeftIso_hom, Category.assoc, Category.assoc] at hw
      exact hw.symm
    · intro Z h₁ h₂ σ τ hcompat
      have : (twoFiberComparison c Z).IsEquivalence := hconc Z
      let m : (twoFiberComparison c Z).obj h₁ ⟶ (twoFiberComparison c Z).obj h₂ :=
        { left := σ
          right := τ
          w := by
            dsimp [twoFiberComparison, postcompFunctor]
            rw [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom,
                Category.assoc, Category.assoc]
            exact hcompat }
      refine ⟨(twoFiberComparison c Z).preimage m, ?_, ?_⟩
      · have hmap := (twoFiberComparison c Z).map_preimage m
        exact ⟨congrArg IsoCommaHom.left hmap, congrArg IsoCommaHom.right hmap⟩
      · intro η' ⟨hσ', hτ'⟩
        apply (twoFiberComparison c Z).map_injective
        rw [(twoFiberComparison c Z).map_preimage m]
        exact isoCommaHom_ext hσ' hτ'
  · rintro ⟨hex, huniq⟩ Z
    have hfaith : (twoFiberComparison c Z).Faithful :=
      { map_injective := fun {h₁ h₂} {η₁ η₂} heq => by
          have hl : η₁ ▷ c.fst = η₂ ▷ c.fst := congrArg IsoCommaHom.left heq
          have hr : η₁ ▷ c.snd = η₂ ▷ c.snd := congrArg IsoCommaHom.right heq
          have hcompat :
              ((η₁ ▷ c.fst) ▷ f) ≫ (α_ h₂ c.fst f).hom ≫ (h₂ ◁ c.iso.hom) ≫ (α_ h₂ c.snd g).inv =
                (α_ h₁ c.fst f).hom ≫ (h₁ ◁ c.iso.hom) ≫ (α_ h₁ c.snd g).inv ≫ ((η₁ ▷ c.snd) ▷ g) := by
            have hw := ((twoFiberComparison c Z).map η₁).w
            dsimp [twoFiberComparison, postcompFunctor] at hw
            rw [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom,
                Category.assoc, Category.assoc] at hw
            exact hw
          obtain ⟨η₀, _, hη₀⟩ := huniq Z h₁ h₂ (η₁ ▷ c.fst) (η₁ ▷ c.snd) hcompat
          have e1 : η₁ = η₀ := hη₀ η₁ ⟨rfl, rfl⟩
          have e2 : η₂ = η₀ := hη₀ η₂ ⟨hl.symm, hr.symm⟩
          exact e1.trans e2.symm }
    have hfull : (twoFiberComparison c Z).Full :=
      { map_surjective := fun {h₁ h₂} m => by
          have hcompat :
              (m.left ▷ f) ≫ (α_ h₂ c.fst f).hom ≫ (h₂ ◁ c.iso.hom) ≫ (α_ h₂ c.snd g).inv =
                (α_ h₁ c.fst f).hom ≫ (h₁ ◁ c.iso.hom) ≫ (α_ h₁ c.snd g).inv ≫ (m.right ▷ g) := by
            have hw := m.w
            dsimp [twoFiberComparison, postcompFunctor] at hw
            rw [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom,
                Category.assoc, Category.assoc] at hw
            exact hw
          obtain ⟨η, ⟨hσ, hτ⟩, _⟩ := huniq Z h₁ h₂ m.left m.right hcompat
          exact ⟨η, isoCommaHom_ext hσ hτ⟩ }
    have hess : (twoFiberComparison c Z).EssSurj :=
      { mem_essImage := fun y => by
          obtain ⟨h, α, β, hw⟩ := hex Z y.left y.right y.iso
          refine ⟨h, ⟨isoCommaIsoMk α β ?_⟩⟩
          dsimp [twoFiberComparison, postcompFunctor]
          rw [Bicategory.whiskerLeftIso_hom, Category.assoc, Category.assoc]
          exact hw.symm }
    exact { faithful := hfaith, full := hfull, essSurj := hess }

end Part1Equivalence

section Part2CatExistence

/-- Part 2: In `Cat`, the canonical iso-comma cone `catIsoCommaCone f g` satisfies the
concise 2-fiber product universal property. -/
lemma catIsoCommaCone_isConcise {X Y S : Cat.{0, 0}} (f : X ⟶ S) (g : Y ⟶ S) :
    IsConciseTwoFiberProduct (catIsoCommaCone f g) := by
  rw [concise_iff_stacks]
  refine ⟨?_, ?_⟩
  · intro Z a b ψ
    let hF : Z ⥤ IsoComma f.toFunctor g.toFunctor :=
      { obj := fun z =>
          { left := a.toFunctor.obj z
            right := b.toFunctor.obj z
            iso :=
              { hom := ψ.hom.toNatTrans.app z
                inv := ψ.inv.toNatTrans.app z
                hom_inv_id := by
                  have h := congrArg (fun t => t.toNatTrans.app z) ψ.hom_inv_id
                  exact h
                inv_hom_id := by
                  have h := congrArg (fun t => t.toNatTrans.app z) ψ.inv_hom_id
                  exact h } }
        map := fun u =>
          { left := a.toFunctor.map u
            right := b.toFunctor.map u
            w := ψ.hom.toNatTrans.naturality u }
        map_id := fun z => isoCommaHom_ext (a.toFunctor.map_id z) (b.toFunctor.map_id z)
        map_comp := fun u v =>
          isoCommaHom_ext (a.toFunctor.map_comp u v) (b.toFunctor.map_comp u v) }
    let h : Z ⟶ (catIsoCommaCone f g).pt := Cat.Hom.ofFunctor hF
    refine ⟨h, Iso.refl a, Iso.refl b, ?_⟩
    apply congrArg Cat.Hom₂.ofNatTrans
    ext z
    change 𝟙 (f.toFunctor.obj (a.toFunctor.obj z)) ≫
        (ψ.hom.toNatTrans.app z ≫ 𝟙 (g.toFunctor.obj (b.toFunctor.obj z)) ≫
          g.toFunctor.map (𝟙 (b.toFunctor.obj z))) =
      f.toFunctor.map (𝟙 (a.toFunctor.obj z)) ≫ ψ.hom.toNatTrans.app z
    simp
    exact Category.comp_id _
  · intro Z h₁ h₂ σ τ hcompat
    have hnat : ∀ z : Z,
        f.toFunctor.map (σ.toNatTrans.app z) ≫ (h₂.toFunctor.obj z).iso.hom =
          (h₁.toFunctor.obj z).iso.hom ≫ g.toFunctor.map (τ.toNatTrans.app z) := by
      intro z
      have hz := congrArg (fun t => t.toNatTrans.app z) hcompat
      change f.toFunctor.map (σ.toNatTrans.app z) ≫
            𝟙 _ ≫ (h₂.toFunctor.obj z).iso.hom ≫ 𝟙 _ =
          𝟙 _ ≫ (h₁.toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫
            g.toFunctor.map (τ.toNatTrans.app z) at hz
      simp only [Category.id_comp] at hz
      exact (congrArg (f.toFunctor.map (σ.toNatTrans.app z) ≫ ·)
        (Category.comp_id (h₂.toFunctor.obj z).iso.hom)).symm.trans hz
    let ηN : h₁.toFunctor ⟶ h₂.toFunctor :=
      { app := fun z =>
          { left := σ.toNatTrans.app z
            right := τ.toNatTrans.app z
            w := hnat z }
        naturality := fun z₁ z₂ u =>
          isoCommaHom_ext (σ.toNatTrans.naturality u) (τ.toNatTrans.naturality u) }
    let η : h₁ ⟶ h₂ := Cat.Hom₂.ofNatTrans ηN
    refine ⟨η, ⟨?_, ?_⟩, ?_⟩
    · apply congrArg Cat.Hom₂.ofNatTrans
      ext z
      rfl
    · apply congrArg Cat.Hom₂.ofNatTrans
      ext z
      rfl
    · intro η' ⟨hσ', hτ'⟩
      apply congrArg Cat.Hom₂.ofNatTrans
      ext z
      have hl := congrArg (fun t => t.toNatTrans.app z) hσ'
      have hr := congrArg (fun t => t.toNatTrans.app z) hτ'
      exact isoCommaHom_ext hl hr

end Part2CatExistence

section Part3Uniqueness

/-- Given mediating 1-morphisms `u : c₁.pt ⟶ c₂.pt` and `v : c₂.pt ⟶ c₁.pt` with compatible
2-isomorphisms on projections, the composite `u ≫ v` has the same image as `𝟙 c₁.pt` up to
isomorphism in the iso-comma category `IsoComma (postcompFunctor c₁.pt f) (postcompFunctor c₁.pt g)`. -/
def compIdIsoInIsoComma {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c₁ c₂ : TwoFiberCone f g)
    (u : c₁.pt ⟶ c₂.pt) (α₁ : u ≫ c₂.fst ≅ c₁.fst) (β₁ : u ≫ c₂.snd ≅ c₁.snd)
    (hw₁ : (α_ u c₂.fst f).hom ≫ (u ◁ c₂.iso.hom) ≫ (α_ u c₂.snd g).inv ≫ (β₁.hom ▷ g) =
      (α₁.hom ▷ f) ≫ c₁.iso.hom)
    (v : c₂.pt ⟶ c₁.pt) (α₂ : v ≫ c₁.fst ≅ c₂.fst) (β₂ : v ≫ c₁.snd ≅ c₂.snd)
    (hw₂ : (α_ v c₁.fst f).hom ≫ (v ◁ c₁.iso.hom) ≫ (α_ v c₁.snd g).inv ≫ (β₂.hom ▷ g) =
      (α₂.hom ▷ f) ≫ c₂.iso.hom) :
    (twoFiberComparison c₁ c₁.pt).obj (u ≫ v) ≅
      (twoFiberComparison c₁ c₁.pt).obj (𝟙 c₁.pt) := by
  let el : (u ≫ v) ≫ c₁.fst ≅ 𝟙 c₁.pt ≫ c₁.fst :=
    (α_ u v c₁.fst) ≪≫ (Bicategory.whiskerLeftIso u α₂) ≪≫ α₁ ≪≫ (λ_ c₁.fst).symm
  let er : (u ≫ v) ≫ c₁.snd ≅ 𝟙 c₁.pt ≫ c₁.snd :=
    (α_ u v c₁.snd) ≪≫ (Bicategory.whiskerLeftIso u β₂) ≪≫ β₁ ≪≫ (λ_ c₁.snd).symm
  refine isoCommaIsoMk el er ?_
  dsimp [twoFiberComparison, postcompFunctor, el, er]
  rw [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_hom]
  have hunit :
      ((λ_ c₁.fst).inv ▷ f) ≫ (α_ (𝟙 c₁.pt) c₁.fst f).hom ≫ (𝟙 c₁.pt ◁ c₁.iso.hom) ≫
        (α_ (𝟙 c₁.pt) c₁.snd g).inv =
      c₁.iso.hom ≫ ((λ_ c₁.snd).inv ▷ g) := by
    rw [← Category.assoc, ← Bicategory.leftUnitor_comp_inv,
        ← Bicategory.leftUnitor_inv_naturality_assoc,
        Bicategory.leftUnitor_comp_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 :
      (u ◁ ((α_ v c₁.fst f).hom ≫ (v ◁ c₁.iso.hom) ≫ (α_ v c₁.snd g).inv ≫ (β₂.hom ▷ g))) =
      (u ◁ ((α₂.hom ▷ f) ≫ c₂.iso.hom)) :=
    congrArg (u ◁ ·) hw₂
  simp only [Bicategory.whiskerLeft_comp] at h1
  calc
    (((α_ u v c₁.fst).hom ≫ (u ◁ α₂.hom) ≫ α₁.hom ≫ (λ_ c₁.fst).inv) ▷ f) ≫
      ((α_ (𝟙 c₁.pt) c₁.fst f).hom ≫ (𝟙 c₁.pt ◁ c₁.iso.hom) ≫ (α_ (𝟙 c₁.pt) c₁.snd g).inv)
        = ((α_ u v c₁.fst).hom ▷ f) ≫ ((u ◁ α₂.hom) ▷ f) ≫ (α₁.hom ▷ f) ≫
          ((λ_ c₁.fst).inv ▷ f) ≫ (α_ (𝟙 c₁.pt) c₁.fst f).hom ≫ (𝟙 c₁.pt ◁ c₁.iso.hom) ≫
          (α_ (𝟙 c₁.pt) c₁.snd g).inv := by
          simp only [Bicategory.comp_whiskerRight, Category.assoc]
    _ = ((α_ u v c₁.fst).hom ▷ f) ≫ ((u ◁ α₂.hom) ▷ f) ≫ ((α₁.hom ▷ f) ≫ c₁.iso.hom) ≫
          ((λ_ c₁.snd).inv ▷ g) := by
          rw [hunit]; simp only [Category.assoc]
    _ = ((α_ u v c₁.fst).hom ▷ f) ≫ ((u ◁ α₂.hom) ▷ f) ≫
          (α_ u c₂.fst f).hom ≫ (u ◁ c₂.iso.hom) ≫ (α_ u c₂.snd g).inv ≫ (β₁.hom ▷ g) ≫
          ((λ_ c₁.snd).inv ▷ g) := by
          rw [← hw₁]; simp only [Category.assoc]
    _ = ((α_ u v c₁.fst).hom ▷ f) ≫ (α_ u (v ≫ c₁.fst) f).hom ≫
          (u ◁ (α₂.hom ▷ f) ≫ u ◁ c₂.iso.hom) ≫ (α_ u c₂.snd g).inv ≫ (β₁.hom ▷ g) ≫
          ((λ_ c₁.snd).inv ▷ g) := by
          rw [Bicategory.associator_naturality_middle_assoc]; simp only [Category.assoc]
    _ = ((α_ u v c₁.fst).hom ▷ f) ≫ (α_ u (v ≫ c₁.fst) f).hom ≫
          (u ◁ (α_ v c₁.fst f).hom ≫ u ◁ (v ◁ c₁.iso.hom) ≫ u ◁ (α_ v c₁.snd g).inv ≫
            u ◁ (β₂.hom ▷ g)) ≫ (α_ u c₂.snd g).inv ≫ (β₁.hom ▷ g) ≫
          ((λ_ c₁.snd).inv ▷ g) := by
          rw [← h1]
    _ = (α_ (u ≫ v) c₁.fst f).hom ≫ (α_ u v (c₁.fst ≫ f)).hom ≫
          (u ◁ (v ◁ c₁.iso.hom)) ≫ (u ◁ (α_ v c₁.snd g).inv) ≫ (α_ u (v ≫ c₁.snd) g).inv ≫
          ((u ◁ β₂.hom) ▷ g) ≫ (β₁.hom ▷ g) ≫ ((λ_ c₁.snd).inv ▷ g) := by
          simp only [Category.assoc]
          rw [Bicategory.pentagon_assoc, Bicategory.associator_inv_naturality_middle_assoc]
    _ = (α_ (u ≫ v) c₁.fst f).hom ≫ ((u ≫ v) ◁ c₁.iso.hom) ≫
          (α_ u v (c₁.snd ≫ g)).hom ≫ (u ◁ (α_ v c₁.snd g).inv) ≫ (α_ u (v ≫ c₁.snd) g).inv ≫
          ((u ◁ β₂.hom) ▷ g) ≫ (β₁.hom ▷ g) ≫ ((λ_ c₁.snd).inv ▷ g) := by
          rw [Bicategory.associator_naturality_right_assoc]
    _ = (α_ (u ≫ v) c₁.fst f).hom ≫ ((u ≫ v) ◁ c₁.iso.hom) ≫
          (α_ (u ≫ v) c₁.snd g).inv ≫ ((α_ u v c₁.snd).hom ▷ g) ≫
          ((u ◁ β₂.hom) ▷ g) ≫ (β₁.hom ▷ g) ≫ ((λ_ c₁.snd).inv ▷ g) := by
          have hpent :
              (α_ u v (c₁.snd ≫ g)).hom ≫ (u ◁ (α_ v c₁.snd g).inv) ≫ (α_ u (v ≫ c₁.snd) g).inv =
              (α_ (u ≫ v) c₁.snd g).inv ≫ ((α_ u v c₁.snd).hom ▷ g) := by
            rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq,
                ← Bicategory.whiskerLeftIso_inv, Iso.comp_inv_eq, Bicategory.whiskerLeftIso_hom,
                Category.assoc]
            exact (Bicategory.pentagon u v c₁.snd g).symm
          rw [← Category.assoc (α_ u v (c₁.snd ≫ g)).hom,
              ← Category.assoc ((α_ u v (c₁.snd ≫ g)).hom ≫ _),
              Category.assoc (α_ u v (c₁.snd ≫ g)).hom, hpent]
          simp only [Category.assoc]
    _ = ((α_ (u ≫ v) c₁.fst f).hom ≫ ((u ≫ v) ◁ c₁.iso.hom) ≫ (α_ (u ≫ v) c₁.snd g).inv) ≫
          (((α_ u v c₁.snd).hom ≫ (u ◁ β₂.hom) ≫ β₁.hom ≫ (λ_ c₁.snd).inv) ▷ g) := by
          simp only [Bicategory.comp_whiskerRight, Category.assoc]

/-- Part 3: Any two 2-fiber products of the same cospan in a bicategory `C` are internally
equivalent in `C`. -/
lemma twoFiberProduct_unique_equiv {C : Type*} [Bicategory C] {X Y S : C}
    {f : X ⟶ S} {g : Y ⟶ S} (c₁ c₂ : TwoFiberCone f g)
    (hc₁ : IsConciseTwoFiberProduct c₁) (hc₂ : IsConciseTwoFiberProduct c₂) :
    Nonempty (BicategoryEquiv c₁.pt c₂.pt) := by
  have hs₁ := (concise_iff_stacks c₁).mp hc₁
  have hs₂ := (concise_iff_stacks c₂).mp hc₂
  obtain ⟨u, α₁, β₁, hw₁⟩ := hs₂.1 c₁.pt c₁.fst c₁.snd c₁.iso
  obtain ⟨v, α₂, β₂, hw₂⟩ := hs₁.1 c₂.pt c₂.fst c₂.snd c₂.iso
  have : (twoFiberComparison c₁ c₁.pt).IsEquivalence := hc₁ c₁.pt
  have : (twoFiberComparison c₂ c₂.pt).IsEquivalence := hc₂ c₂.pt
  let e₁ := compIdIsoInIsoComma c₁ c₂ u α₁ β₁ hw₁ v α₂ β₂ hw₂
  let e₂ := compIdIsoInIsoComma c₂ c₁ v α₂ β₂ hw₂ u α₁ β₁ hw₁
  exact ⟨{ hom := u
           inv := v
           homInvId := (twoFiberComparison c₁ c₁.pt).preimageIso e₁
           invHomId := (twoFiberComparison c₂ c₂.pt).preimageIso e₂ }⟩

end Part3Uniqueness

section Part4StrictVsWeak

/-- Part 4a: Every strict iso-comma object is a 2-fiber product. -/
lemma strict_implies_concise {C : Type*} [Bicategory C] {X Y S : C} {f : X ⟶ S} {g : Y ⟶ S}
    (c : TwoFiberCone f g) (hstrict : IsStrictIsoCommaObject c) :
    IsConciseTwoFiberProduct c := by
  intro Z
  rcases hstrict Z with ⟨hbij, hfull, hfaith⟩
  have hess : (twoFiberComparison c Z).EssSurj :=
    { mem_essImage := fun y => by
        obtain ⟨h, hh⟩ := hbij.2 y
        exact ⟨h, ⟨eqToIso hh⟩⟩ }
  exact { faithful := hfaith, full := hfull, essSurj := hess }

/-- The terminal category with one object and one morphism. -/
def UnitCat : Type := PUnit

instance : Category.{0} UnitCat where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The chaotic (indiscrete) category on `Bool`: two distinct objects that are uniquely
isomorphic. -/
def ChaoticBool : Type := Bool

instance : Category.{0} ChaoticBool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The unique functor from any category to `UnitCat`. -/
def toUnitCat (Z : Type) [Category.{0} Z] : Z ⥤ UnitCat where
  obj _ := PUnit.unit
  map _ := PUnit.unit

/-- Constant functor into `ChaoticBool` at a chosen boolean `b`. -/
def constChaoticBool (Z : Type) [Category.{0} Z] (b : Bool) : Z ⥤ ChaoticBool where
  obj _ := b
  map _ := PUnit.unit

/-- Part 4b: There exists a 2-fiber product in `Cat` that is not a strict iso-comma object. -/
lemma exists_concise_not_strict :
    ∃ (X Y S : Cat.{0, 0}) (f : X ⟶ S) (g : Y ⟶ S) (c : TwoFiberCone f g),
      IsConciseTwoFiberProduct c ∧ ¬ IsStrictIsoCommaObject c := by
  let U : Cat.{0, 0} := Cat.of UnitCat
  let B : Cat.{0, 0} := Cat.of ChaoticBool
  let p : B ⟶ U := Cat.Hom.ofFunctor (toUnitCat ChaoticBool)
  let c : TwoFiberCone (𝟙 U) (𝟙 U) :=
    { pt := B
      fst := p
      snd := p
      iso := Iso.refl (p ≫ 𝟙 U) }
  refine ⟨U, U, U, 𝟙 U, 𝟙 U, c, ?_, ?_⟩
  · rw [concise_iff_stacks]
    refine ⟨?_, ?_⟩
    · intro Z a b _
      let h : Z ⟶ B := Cat.Hom.ofFunctor (constChaoticBool Z false)
      let α : h ≫ p ≅ a :=
        { hom := Cat.Hom₂.ofNatTrans { app := fun _ => PUnit.unit }
          inv := Cat.Hom₂.ofNatTrans { app := fun _ => PUnit.unit } }
      let β : h ≫ p ≅ b :=
        { hom := Cat.Hom₂.ofNatTrans { app := fun _ => PUnit.unit }
          inv := Cat.Hom₂.ofNatTrans { app := fun _ => PUnit.unit } }
      exact ⟨h, α, β, by apply congrArg Cat.Hom₂.ofNatTrans; ext z; rfl⟩
    · intro Z h₁ h₂ σ τ _
      let η : h₁ ⟶ h₂ := Cat.Hom₂.ofNatTrans { app := fun _ => PUnit.unit }
      refine ⟨η, ⟨?_, ?_⟩, ?_⟩
      · apply congrArg Cat.Hom₂.ofNatTrans; ext z; rfl
      · apply congrArg Cat.Hom₂.ofNatTrans; ext z; rfl
      · intro η' _
        apply congrArg Cat.Hom₂.ofNatTrans; ext z; rfl
  · intro hstrict
    have hinj := (hstrict U).1.1
    let hFalse : U ⟶ B := Cat.Hom.ofFunctor (constChaoticBool UnitCat false)
    let hTrue : U ⟶ B := Cat.Hom.ofFunctor (constChaoticBool UnitCat true)
    have hobj :
        (twoFiberComparison c U).obj hFalse = (twoFiberComparison c U).obj hTrue := by
      have hl : hFalse ≫ c.fst = hTrue ≫ c.fst := by
        apply Cat.ext
        apply Functor.ext (fun _ => rfl) (fun _ _ _ => rfl)
      have hsub : ∀ (x y : IsoComma (postcompFunctor U (𝟙 U)) (postcompFunctor U (𝟙 U))),
          x.left = y.left → x.right = y.right → x = y := by
        rintro ⟨l₁, r₁, i₁⟩ ⟨l₂, r₂, i₂⟩ rfl rfl
        congr 1
        apply Iso.ext
        apply congrArg Cat.Hom₂.ofNatTrans
        ext _
        rfl
      exact hsub _ _ hl hl
    have heq : hFalse = hTrue := hinj hobj
    have hbool : false = true :=
      congrArg (fun k : U ⟶ B => k.toFunctor.obj PUnit.unit) heq
    exact Bool.noConfusion hbool

end Part4StrictVsWeak

end OMA.S_mo_425421

theorem OMA.solution : type_of% @OMA.S_mo_425421.main :=
  ⟨fun c => OMA.S_mo_425421.concise_iff_stacks c,
   fun f g => OMA.S_mo_425421.catIsoCommaCone_isConcise f g,
   fun c₁ c₂ hc₁ hc₂ => OMA.S_mo_425421.twoFiberProduct_unique_equiv c₁ c₂ hc₁ hc₂,
   ⟨fun c h => OMA.S_mo_425421.strict_implies_concise c h,
    OMA.S_mo_425421.exists_concise_not_strict⟩⟩
