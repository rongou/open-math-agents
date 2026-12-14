import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Adjunction.Basic

namespace OMA.S_mo_466698

open CategoryTheory

structure StrictDoubleCat where
  Obj : Type 0
  vCat : Category.{0, 0} Obj
  hCat : Category.{0, 0} Obj
  Cell : ∀ {a b c d : Obj}, @hCat.Hom a b → @hCat.Hom c d → @vCat.Hom a c → @vCat.Hom b d → Type 0
  vid : ∀ {a b : Obj} (f : @hCat.Hom a b), Cell f f (vCat.id a) (vCat.id b)
  vcomp : ∀ {a b c d e f : Obj} {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom c d} {h₃ : @hCat.Hom e f}
    {u₁ : @vCat.Hom a c} {v₁ : @vCat.Hom b d} {u₂ : @vCat.Hom c e} {v₂ : @vCat.Hom d f},
    Cell h₁ h₂ u₁ v₁ → Cell h₂ h₃ u₂ v₂ →
    Cell h₁ h₃ (vCat.comp u₁ u₂) (vCat.comp v₁ v₂)
  hid : ∀ {a b : Obj} (u : @vCat.Hom a b), Cell (hCat.id a) (hCat.id b) u u
  hcomp : ∀ {a b c d e f : Obj} {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom b c}
    {g₁ : @hCat.Hom d e} {g₂ : @hCat.Hom e f} {u : @vCat.Hom a d} {v : @vCat.Hom b e} {w : @vCat.Hom c f},
    Cell h₁ g₁ u v → Cell h₂ g₂ v w →
    Cell (hCat.comp h₁ h₂) (hCat.comp g₁ g₂) u w
  vid_vcomp : ∀ {a b c d : Obj} {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom c d}
    {u : @vCat.Hom a c} {v : @vCat.Hom b d} (α : Cell h₁ h₂ u v),
    HEq (vcomp (vid h₁) α) α
  vcomp_vid : ∀ {a b c d : Obj} {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom c d}
    {u : @vCat.Hom a c} {v : @vCat.Hom b d} (α : Cell h₁ h₂ u v),
    HEq (vcomp α (vid h₂)) α
  vcomp_assoc : ∀ {a b c d e f p q : Obj}
    {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom c d} {h₃ : @hCat.Hom e f} {h₄ : @hCat.Hom p q}
    {u₁ : @vCat.Hom a c} {v₁ : @vCat.Hom b d} {u₂ : @vCat.Hom c e} {v₂ : @vCat.Hom d f}
    {u₃ : @vCat.Hom e p} {v₃ : @vCat.Hom f q}
    (α : Cell h₁ h₂ u₁ v₁) (β : Cell h₂ h₃ u₂ v₂) (γ : Cell h₃ h₄ u₃ v₃),
    HEq (vcomp (vcomp α β) γ) (vcomp α (vcomp β γ))
  hid_hcomp : ∀ {a b c d : Obj} {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom c d}
    {u : @vCat.Hom a c} {v : @vCat.Hom b d} (α : Cell h₁ h₂ u v),
    HEq (hcomp (hid u) α) α
  hcomp_hid : ∀ {a b c d : Obj} {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom c d}
    {u : @vCat.Hom a c} {v : @vCat.Hom b d} (α : Cell h₁ h₂ u v),
    HEq (hcomp α (hid v)) α
  hcomp_assoc : ∀ {a b c d e f p q : Obj}
    {h₁ : @hCat.Hom a b} {h₂ : @hCat.Hom b c} {h₃ : @hCat.Hom c d}
    {g₁ : @hCat.Hom e f} {g₂ : @hCat.Hom f p} {g₃ : @hCat.Hom p q}
    {u : @vCat.Hom a e} {v : @vCat.Hom b f} {w : @vCat.Hom c p} {z : @vCat.Hom d q}
    (α : Cell h₁ g₁ u v) (β : Cell h₂ g₂ v w) (γ : Cell h₃ g₃ w z),
    HEq (hcomp (hcomp α β) γ) (hcomp α (hcomp β γ))
  interchange : ∀ {a b c d e f p q r : Obj}
    {f₁ : @hCat.Hom a b} {f₂ : @hCat.Hom b c} {g₁ : @hCat.Hom d e} {g₂ : @hCat.Hom e f}
    {h₁ : @hCat.Hom p q} {h₂ : @hCat.Hom q r}
    {u₁ : @vCat.Hom a d} {v₁ : @vCat.Hom b e} {w₁ : @vCat.Hom c f}
    {u₂ : @vCat.Hom d p} {v₂ : @vCat.Hom e q} {w₂ : @vCat.Hom f r}
    (α : Cell f₁ g₁ u₁ v₁) (β : Cell f₂ g₂ v₁ w₁)
    (γ : Cell g₁ h₁ u₂ v₂) (δ : Cell g₂ h₂ v₂ w₂),
    vcomp (hcomp α β) (hcomp γ δ) = hcomp (vcomp α γ) (vcomp β δ)

structure EdgeSymDoubleCat extends StrictDoubleCat where
  edgeIso : ∀ {a b : Obj}, @vCat.Hom a b ≃ @hCat.Hom a b
  edgeIso_id : ∀ (a : Obj), edgeIso (vCat.id a) = hCat.id a
  edgeIso_comp : ∀ {a b c : Obj} (u : @vCat.Hom a b) (v : @vCat.Hom b c),
    edgeIso (vCat.comp u v) = hCat.comp (edgeIso u) (edgeIso v)

structure DoubleFunctor (D E : StrictDoubleCat) where
  obj : D.Obj → E.Obj
  mapV : ∀ {a b : D.Obj}, @D.vCat.Hom a b → @E.vCat.Hom (obj a) (obj b)
  mapH : ∀ {a b : D.Obj}, @D.hCat.Hom a b → @E.hCat.Hom (obj a) (obj b)
  mapCell : ∀ {a b c d : D.Obj} {f : @D.hCat.Hom a b} {g : @D.hCat.Hom c d}
    {u : @D.vCat.Hom a c} {v : @D.vCat.Hom b d},
    D.Cell f g u v → E.Cell (mapH f) (mapH g) (mapV u) (mapV v)
  mapV_id : ∀ (a : D.Obj), mapV (D.vCat.id a) = E.vCat.id (obj a)
  mapV_comp : ∀ {a b c : D.Obj} (u : @D.vCat.Hom a b) (v : @D.vCat.Hom b c),
    mapV (D.vCat.comp u v) = E.vCat.comp (mapV u) (mapV v)
  mapH_id : ∀ (a : D.Obj), mapH (D.hCat.id a) = E.hCat.id (obj a)
  mapH_comp : ∀ {a b c : D.Obj} (f : @D.hCat.Hom a b) (g : @D.hCat.Hom b c),
    mapH (D.hCat.comp f g) = E.hCat.comp (mapH f) (mapH g)
  mapCell_vid : ∀ {a b : D.Obj} (f : @D.hCat.Hom a b),
    HEq (mapCell (D.vid f)) (E.vid (mapH f))
  mapCell_vcomp : ∀ {a b c d e f : D.Obj} {h₁ : @D.hCat.Hom a b} {h₂ : @D.hCat.Hom c d}
    {h₃ : @D.hCat.Hom e f} {u₁ : @D.vCat.Hom a c} {v₁ : @D.vCat.Hom b d}
    {u₂ : @D.vCat.Hom c e} {v₂ : @D.vCat.Hom d f}
    (α : D.Cell h₁ h₂ u₁ v₁) (β : D.Cell h₂ h₃ u₂ v₂),
    HEq (mapCell (D.vcomp α β)) (E.vcomp (mapCell α) (mapCell β))
  mapCell_hid : ∀ {a b : D.Obj} (u : @D.vCat.Hom a b),
    HEq (mapCell (D.hid u)) (E.hid (mapV u))
  mapCell_hcomp : ∀ {a b c d e f : D.Obj} {h₁ : @D.hCat.Hom a b} {h₂ : @D.hCat.Hom b c}
    {g₁ : @D.hCat.Hom d e} {g₂ : @D.hCat.Hom e f} {u : @D.vCat.Hom a d} {v : @D.vCat.Hom b e} {w : @D.vCat.Hom c f}
    (α : D.Cell h₁ g₁ u v) (β : D.Cell h₂ g₂ v w),
    HEq (mapCell (D.hcomp α β)) (E.hcomp (mapCell α) (mapCell β))

structure ESDoubleFunctor (D E : EdgeSymDoubleCat) extends
    DoubleFunctor D.toStrictDoubleCat E.toStrictDoubleCat where
  map_edgeIso : ∀ {a b : D.Obj} (u : @D.vCat.Hom a b),
    mapH (D.edgeIso u) = E.edgeIso (mapV u)

def DoubleFunctor.toVFunctor {D E : StrictDoubleCat} (F : DoubleFunctor D E) :
    @Functor D.Obj D.vCat E.Obj E.vCat :=
  let _ := D.vCat
  let _ := E.vCat
  { obj := F.obj
    map := F.mapV
    map_id := F.mapV_id
    map_comp := F.mapV_comp }

def ESDoubleFunctor.id (D : EdgeSymDoubleCat) : ESDoubleFunctor D D where
  obj a := a
  mapV u := u
  mapH f := f
  mapCell α := α
  mapV_id _ := rfl
  mapV_comp _ _ := rfl
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  mapCell_vid _ := HEq.rfl
  mapCell_vcomp _ _ := HEq.rfl
  mapCell_hid _ := HEq.rfl
  mapCell_hcomp _ _ := HEq.rfl
  map_edgeIso _ := rfl

def ESDoubleFunctor.comp {D E F : EdgeSymDoubleCat}
    (H : ESDoubleFunctor E F) (G : ESDoubleFunctor D E) : ESDoubleFunctor D F where
  obj a := H.obj (G.obj a)
  mapV u := H.mapV (G.mapV u)
  mapH f := H.mapH (G.mapH f)
  mapCell α := H.mapCell (G.mapCell α)
  mapV_id a := by rw [G.mapV_id, H.mapV_id]
  mapV_comp u v := by rw [G.mapV_comp, H.mapV_comp]
  mapH_id a := by rw [G.mapH_id, H.mapH_id]
  mapH_comp f g := by rw [G.mapH_comp, H.mapH_comp]
  mapCell_vid f := by
    refine HEq.trans ?_ (H.mapCell_vid (G.mapH f))
    exact ((fun {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
      {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
      (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
      {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂} (hxy : HEq x y) => by
        subst hf hg hu hv; have h := eq_of_heq hxy; subst h; rfl) :
      ∀ {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
        {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
        (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
        {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂},
        HEq x y → HEq (H.mapCell x) (H.mapCell y)) rfl rfl (G.mapV_id _) (G.mapV_id _) (G.mapCell_vid f)
  mapCell_vcomp α β := by
    refine HEq.trans ?_ (H.mapCell_vcomp (G.mapCell α) (G.mapCell β))
    exact ((fun {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
      {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
      (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
      {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂} (hxy : HEq x y) => by
        subst hf hg hu hv; have h := eq_of_heq hxy; subst h; rfl) :
      ∀ {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
        {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
        (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
        {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂},
        HEq x y → HEq (H.mapCell x) (H.mapCell y)) rfl rfl (G.mapV_comp _ _) (G.mapV_comp _ _) (G.mapCell_vcomp α β)
  mapCell_hid u := by
    refine HEq.trans ?_ (H.mapCell_hid (G.mapV u))
    exact ((fun {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
      {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
      (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
      {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂} (hxy : HEq x y) => by
        subst hf hg hu hv; have h := eq_of_heq hxy; subst h; rfl) :
      ∀ {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
        {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
        (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
        {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂},
        HEq x y → HEq (H.mapCell x) (H.mapCell y)) (G.mapH_id _) (G.mapH_id _) rfl rfl (G.mapCell_hid u)
  mapCell_hcomp α β := by
    refine HEq.trans ?_ (H.mapCell_hcomp (G.mapCell α) (G.mapCell β))
    exact ((fun {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
      {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
      (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
      {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂} (hxy : HEq x y) => by
        subst hf hg hu hv; have h := eq_of_heq hxy; subst h; rfl) :
      ∀ {a b c d : E.Obj} {f₁ f₂ : @E.hCat.Hom a b} {g₁ g₂ : @E.hCat.Hom c d}
        {u₁ u₂ : @E.vCat.Hom a c} {v₁ v₂ : @E.vCat.Hom b d}
        (hf : f₁ = f₂) (hg : g₁ = g₂) (hu : u₁ = u₂) (hv : v₁ = v₂)
        {x : E.Cell f₁ g₁ u₁ v₁} {y : E.Cell f₂ g₂ u₂ v₂},
        HEq x y → HEq (H.mapCell x) (H.mapCell y)) (G.mapH_comp _ _) (G.mapH_comp _ _) rfl rfl (G.mapCell_hcomp α β)
  map_edgeIso u := by rw [G.map_edgeIso, H.map_edgeIso]

instance : Category.{0, 1} EdgeSymDoubleCat where
  Hom D E := ESDoubleFunctor D E
  id := ESDoubleFunctor.id
  comp G H := ESDoubleFunctor.comp H G
  id_comp F := by cases F with | mk F _ => cases F; rfl
  comp_id F := by cases F with | mk F _ => cases F; rfl
  assoc _ _ _ := rfl

def sqDoubleCat (C : Cat.{0, 0}) : EdgeSymDoubleCat where
  Obj := C
  vCat := inferInstance
  hCat := inferInstance
  Cell _ _ _ _ := PUnit
  vid _ := PUnit.unit
  vcomp _ _ := PUnit.unit
  hid _ := PUnit.unit
  hcomp _ _ := PUnit.unit
  vid_vcomp _ := HEq.rfl
  vcomp_vid _ := HEq.rfl
  vcomp_assoc _ _ _ := HEq.rfl
  hid_hcomp _ := HEq.rfl
  hcomp_hid _ := HEq.rfl
  hcomp_assoc _ _ _ := HEq.rfl
  interchange _ _ _ _ := rfl
  edgeIso := Equiv.refl _
  edgeIso_id _ := rfl
  edgeIso_comp _ _ := rfl

def comSqDoubleCat (C : Cat.{0, 0}) : EdgeSymDoubleCat where
  Obj := C
  vCat := inferInstance
  hCat := inferInstance
  Cell f g u v := PLift (f ≫ v = u ≫ g)
  vid f := ⟨by simp⟩
  vcomp {a b c d e f h₁ h₂ h₃ u₁ v₁ u₂ v₂} α β := ⟨by
    have hα := α.down
    have hβ := β.down
    change h₁ ≫ (v₁ ≫ v₂) = (u₁ ≫ u₂) ≫ h₃
    rw [← Category.assoc, hα, Category.assoc, hβ, ← Category.assoc]⟩
  hid u := ⟨by simp⟩
  hcomp {a b c d e f h₁ h₂ g₁ g₂ u v w} α β := ⟨by
    have hα := α.down
    have hβ := β.down
    change (h₁ ≫ h₂) ≫ w = u ≫ (g₁ ≫ g₂)
    rw [Category.assoc, hβ, ← Category.assoc, hα, Category.assoc]⟩
  vid_vcomp α := by
    have hp : (∀ p q : Prop, p = q → ∀ (a : PLift p) (b : PLift q), HEq a b) :=
      fun _ _ h a b => by subst h; cases a; cases b; rfl
    exact hp _ _ (by simp) _ α
  vcomp_vid α := by
    have hp : (∀ p q : Prop, p = q → ∀ (a : PLift p) (b : PLift q), HEq a b) :=
      fun _ _ h a b => by subst h; cases a; cases b; rfl
    exact hp _ _ (by simp) _ α
  vcomp_assoc α β γ := by
    have hp : (∀ p q : Prop, p = q → ∀ (a : PLift p) (b : PLift q), HEq a b) :=
      fun _ _ h a b => by subst h; cases a; cases b; rfl
    exact hp _ _ (by simp [Category.assoc]) _ _
  hid_hcomp α := by
    have hp : (∀ p q : Prop, p = q → ∀ (a : PLift p) (b : PLift q), HEq a b) :=
      fun _ _ h a b => by subst h; cases a; cases b; rfl
    exact hp _ _ (by simp) _ α
  hcomp_hid α := by
    have hp : (∀ p q : Prop, p = q → ∀ (a : PLift p) (b : PLift q), HEq a b) :=
      fun _ _ h a b => by subst h; cases a; cases b; rfl
    exact hp _ _ (by simp) _ α
  hcomp_assoc α β γ := by
    have hp : (∀ p q : Prop, p = q → ∀ (a : PLift p) (b : PLift q), HEq a b) :=
      fun _ _ h a b => by subst h; cases a; cases b; rfl
    exact hp _ _ (by simp [Category.assoc]) _ _
  interchange _ _ _ _ := rfl
  edgeIso := Equiv.refl _
  edgeIso_id _ := rfl
  edgeIso_comp _ _ := rfl

def edgeFunctor : EdgeSymDoubleCat ⥤ Cat.{0, 0} where
  obj D := @Cat.of D.Obj D.vCat
  map Φ := { toFunctor := Φ.toVFunctor }
  map_id _ := rfl
  map_comp _ _ := rfl

def sqFunctor : Cat.{0, 0} ⥤ EdgeSymDoubleCat where
  obj C := sqDoubleCat C
  map F :=
    { obj := F.toFunctor.obj
      mapV := F.toFunctor.map
      mapH := F.toFunctor.map
      mapCell _ := PUnit.unit
      mapV_id := F.toFunctor.map_id
      mapV_comp := F.toFunctor.map_comp
      mapH_id := F.toFunctor.map_id
      mapH_comp := F.toFunctor.map_comp
      mapCell_vid _ := HEq.rfl
      mapCell_vcomp _ _ := HEq.rfl
      mapCell_hid _ := HEq.rfl
      mapCell_hcomp _ _ := HEq.rfl
      map_edgeIso _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main :
    Nonempty (edgeFunctor ⊣ sqFunctor) ∧
    (∀ (D : EdgeSymDoubleCat) (C : Cat.{0, 0}) (F : edgeFunctor.obj D ⥤ C),
      Nonempty (Unique { Φ : D ⟶ sqFunctor.obj C // (edgeFunctor.map Φ).toFunctor = F })) ∧
    (∃ (C : Cat.{0, 0}),
      ¬ ∃ (Φ : sqDoubleCat C ⟶ comSqDoubleCat C),
        Φ.toVFunctor = 𝟭 C) := by
  sorry

end OMA.S_mo_466698
