import Mathlib.Logic.Equiv.Defs

/-!
# Can we simplify the definition of a biadjunction using coherence for bicategories?

Problem ID: mo-387546

In Gurski's *Biequivalences in Tricategories*, a biadjunction between bicategories
`C` and `D` consists of pseudofunctors `F : C → D`, `G : D → C`, pseudonatural
transformations `η : id_C ⇒ G ∘ F`, `ε : F ∘ G ⇒ id_D`, and invertible modifications
`Γ`, `Σ` whose boundaries include the tricategorical associator and unitor
pseudonatural transformations `λ_F`, `ρ_F⁻¹`, `α⁻¹_{F,G,F}`, `λ_G`, `ρ_G⁻¹`, `α_{G,F,G}`
of `Bicat` (each having identity 1-cell components), satisfying Gurski's two swallowtail
identities.

We formalize both Gurski's full definition (`GurskiBiadjunction`) and the simplified
Gray-category-style definition (`SimpleBiadjunction`) that drops those identity 1-cell
associators and unitors, and state that coherence for bicategories yields bijections
between both the underlying invertible modification pairs and the full biadjunction
structures.
-/

namespace OMA.S_mo_387546

universe u

/-- A bicategory with objects, 1-cells, 2-cells, vertical and horizontal composition,
associator, left and right unitors, and standard bicategory axioms (pentagon, triangle,
naturality, and interchange). -/
structure Bicat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  TwoCell : {a b : Obj} → Hom a b → Hom a b → Type u
  id2 : {a b : Obj} → (f : Hom a b) → TwoCell f f
  vcomp : {a b : Obj} → {f g h : Hom a b} → TwoCell f g → TwoCell g h → TwoCell f h
  id1 : (a : Obj) → Hom a a
  comp1 : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  hcomp : {a b c : Obj} → {g₁ g₂ : Hom b c} → {f₁ f₂ : Hom a b} →
    TwoCell g₁ g₂ → TwoCell f₁ f₂ → TwoCell (comp1 g₁ f₁) (comp1 g₂ f₂)
  assocHom : {a b c d : Obj} → (h : Hom c d) → (g : Hom b c) → (f : Hom a b) →
    TwoCell (comp1 (comp1 h g) f) (comp1 h (comp1 g f))
  assocInv : {a b c d : Obj} → (h : Hom c d) → (g : Hom b c) → (f : Hom a b) →
    TwoCell (comp1 h (comp1 g f)) (comp1 (comp1 h g) f)
  lunitHom : {a b : Obj} → (f : Hom a b) → TwoCell (comp1 (id1 b) f) f
  lunitInv : {a b : Obj} → (f : Hom a b) → TwoCell f (comp1 (id1 b) f)
  runitHom : {a b : Obj} → (f : Hom a b) → TwoCell (comp1 f (id1 a)) f
  runitInv : {a b : Obj} → (f : Hom a b) → TwoCell f (comp1 f (id1 a))
  vcomp_id_left : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g),
    vcomp (id2 f) α = α
  vcomp_id_right : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g),
    vcomp α (id2 g) = α
  vcomp_assoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (α : TwoCell f g) (β : TwoCell g h) (γ : TwoCell h k),
    vcomp (vcomp α β) γ = vcomp α (vcomp β γ)
  hcomp_id : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  hcomp_vcomp : ∀ {a b c : Obj} {g₁ g₂ g₃ : Hom b c} {f₁ f₂ f₃ : Hom a b}
    (β₁ : TwoCell g₁ g₂) (β₂ : TwoCell g₂ g₃) (α₁ : TwoCell f₁ f₂) (α₂ : TwoCell f₂ f₃),
    hcomp (vcomp β₁ β₂) (vcomp α₁ α₂) = vcomp (hcomp β₁ α₁) (hcomp β₂ α₂)
  assoc_hom_inv : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    vcomp (assocHom h g f) (assocInv h g f) = id2 (comp1 (comp1 h g) f)
  assoc_inv_hom : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    vcomp (assocInv h g f) (assocHom h g f) = id2 (comp1 h (comp1 g f))
  lunit_hom_inv : ∀ {a b : Obj} (f : Hom a b),
    vcomp (lunitHom f) (lunitInv f) = id2 (comp1 (id1 b) f)
  lunit_inv_hom : ∀ {a b : Obj} (f : Hom a b),
    vcomp (lunitInv f) (lunitHom f) = id2 f
  runit_hom_inv : ∀ {a b : Obj} (f : Hom a b),
    vcomp (runitHom f) (runitInv f) = id2 (comp1 f (id1 a))
  runit_inv_hom : ∀ {a b : Obj} (f : Hom a b),
    vcomp (runitInv f) (runitHom f) = id2 f
  assoc_nat : ∀ {a b c d : Obj} {h₁ h₂ : Hom c d} {g₁ g₂ : Hom b c} {f₁ f₂ : Hom a b}
    (γ : TwoCell h₁ h₂) (β : TwoCell g₁ g₂) (α : TwoCell f₁ f₂),
    vcomp (hcomp (hcomp γ β) α) (assocHom h₂ g₂ f₂) =
    vcomp (assocHom h₁ g₁ f₁) (hcomp γ (hcomp β α))
  lunit_nat : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g),
    vcomp (hcomp (id2 (id1 b)) α) (lunitHom g) = vcomp (lunitHom f) α
  runit_nat : ∀ {a b : Obj} {f g : Hom a b} (α : TwoCell f g),
    vcomp (hcomp α (id2 (id1 a))) (runitHom g) = vcomp (runitHom f) α
  pentagon : ∀ {a b c d e : Obj}
    (k : Hom d e) (h : Hom c d) (g : Hom b c) (f : Hom a b),
    vcomp (hcomp (assocHom k h g) (id2 f))
      (vcomp (assocHom k (comp1 h g) f) (hcomp (id2 k) (assocHom h g f))) =
    vcomp (assocHom (comp1 k h) g f) (assocHom k h (comp1 g f))
  triangle : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    vcomp (assocHom g (id1 b) f) (hcomp (id2 g) (lunitHom f)) =
    hcomp (runitHom g) (id2 f)

/-- Underlying data of a pseudofunctor between bicategories. -/
structure PseudofunctorData (C D : Bicat.{u}) where
  obj : C.Obj → D.Obj
  map1 : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map2 : {a b : C.Obj} → {f g : C.Hom a b} → C.TwoCell f g → D.TwoCell (map1 f) (map1 g)
  mapCompHom : {a b c : C.Obj} → (g : C.Hom b c) → (f : C.Hom a b) →
    D.TwoCell (D.comp1 (map1 g) (map1 f)) (map1 (C.comp1 g f))
  mapCompInv : {a b c : C.Obj} → (g : C.Hom b c) → (f : C.Hom a b) →
    D.TwoCell (map1 (C.comp1 g f)) (D.comp1 (map1 g) (map1 f))
  mapIdHom : (a : C.Obj) → D.TwoCell (D.id1 (obj a)) (map1 (C.id1 a))
  mapIdInv : (a : C.Obj) → D.TwoCell (map1 (C.id1 a)) (D.id1 (obj a))

/-- Pseudofunctor coherence axioms. -/
structure IsPseudofunctor (C D : Bicat.{u}) (F : PseudofunctorData C D) : Prop where
  map2_id : ∀ {a b : C.Obj} (f : C.Hom a b),
    F.map2 (C.id2 f) = D.id2 (F.map1 f)
  map2_vcomp : ∀ {a b : C.Obj} {f g h : C.Hom a b}
    (α : C.TwoCell f g) (β : C.TwoCell g h),
    F.map2 (C.vcomp α β) = D.vcomp (F.map2 α) (F.map2 β)
  mapComp_hom_inv : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    D.vcomp (F.mapCompHom g f) (F.mapCompInv g f) = D.id2 (D.comp1 (F.map1 g) (F.map1 f))
  mapComp_inv_hom : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    D.vcomp (F.mapCompInv g f) (F.mapCompHom g f) = D.id2 (F.map1 (C.comp1 g f))
  mapId_hom_inv : ∀ (a : C.Obj),
    D.vcomp (F.mapIdHom a) (F.mapIdInv a) = D.id2 (D.id1 (F.obj a))
  mapId_inv_hom : ∀ (a : C.Obj),
    D.vcomp (F.mapIdInv a) (F.mapIdHom a) = D.id2 (F.map1 (C.id1 a))
  mapComp_nat : ∀ {a b c : C.Obj} {g₁ g₂ : C.Hom b c} {f₁ f₂ : C.Hom a b}
    (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂),
    D.vcomp (D.hcomp (F.map2 β) (F.map2 α)) (F.mapCompHom g₂ f₂) =
    D.vcomp (F.mapCompHom g₁ f₁) (F.map2 (C.hcomp β α))
  map_assoc : ∀ {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b),
    D.vcomp (D.hcomp (F.mapCompHom h g) (D.id2 (F.map1 f)))
      (D.vcomp (F.mapCompHom (C.comp1 h g) f) (F.map2 (C.assocHom h g f))) =
    D.vcomp (D.assocHom (F.map1 h) (F.map1 g) (F.map1 f))
      (D.vcomp (D.hcomp (D.id2 (F.map1 h)) (F.mapCompHom g f))
        (F.mapCompHom h (C.comp1 g f)))
  map_lunit : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (D.hcomp (F.mapIdHom b) (D.id2 (F.map1 f)))
      (D.vcomp (F.mapCompHom (C.id1 b) f) (F.map2 (C.lunitHom f))) =
    D.lunitHom (F.map1 f)
  map_runit : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (D.hcomp (D.id2 (F.map1 f)) (F.mapIdHom a))
      (D.vcomp (F.mapCompHom f (C.id1 a)) (F.map2 (C.runitHom f))) =
    D.runitHom (F.map1 f)

/-- Identity pseudofunctor data. -/
def psId (C : Bicat.{u}) : PseudofunctorData C C where
  obj := fun a => a
  map1 := fun f => f
  map2 := fun α => α
  mapCompHom := fun g f => C.id2 (C.comp1 g f)
  mapCompInv := fun g f => C.id2 (C.comp1 g f)
  mapIdHom := fun a => C.id2 (C.id1 a)
  mapIdInv := fun a => C.id2 (C.id1 a)

/-- Composite pseudofunctor data `G ∘ F`. -/
def psComp {C D E : Bicat.{u}}
    (G : PseudofunctorData D E) (F : PseudofunctorData C D) : PseudofunctorData C E where
  obj := fun a => G.obj (F.obj a)
  map1 := fun f => G.map1 (F.map1 f)
  map2 := fun α => G.map2 (F.map2 α)
  mapCompHom := fun g f => E.vcomp (G.mapCompHom (F.map1 g) (F.map1 f)) (G.map2 (F.mapCompHom g f))
  mapCompInv := fun g f => E.vcomp (G.map2 (F.mapCompInv g f)) (G.mapCompInv (F.map1 g) (F.map1 f))
  mapIdHom := fun a => E.vcomp (G.mapIdHom (F.obj a)) (G.map2 (F.mapIdHom a))
  mapIdInv := fun a => E.vcomp (G.map2 (F.mapIdInv a)) (G.mapIdInv (F.obj a))

/-- Underlying data of a pseudonatural transformation `H ⇒ K`. -/
structure PseudonatData (C D : Bicat.{u})
    (H K : PseudofunctorData C D) where
  app : (a : C.Obj) → D.Hom (H.obj a) (K.obj a)
  natHom : {a b : C.Obj} → (f : C.Hom a b) →
    D.TwoCell (D.comp1 (K.map1 f) (app a)) (D.comp1 (app b) (H.map1 f))
  natInv : {a b : C.Obj} → (f : C.Hom a b) →
    D.TwoCell (D.comp1 (app b) (H.map1 f)) (D.comp1 (K.map1 f) (app a))

/-- Pseudonaturality coherence axioms. -/
structure IsPseudonat (C D : Bicat.{u})
    (H K : PseudofunctorData C D) (α : PseudonatData C D H K) : Prop where
  nat_hom_inv : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (α.natHom f) (α.natInv f) = D.id2 (D.comp1 (K.map1 f) (α.app a))
  nat_inv_hom : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (α.natInv f) (α.natHom f) = D.id2 (D.comp1 (α.app b) (H.map1 f))
  nat_two : ∀ {a b : C.Obj} {f g : C.Hom a b} (φ : C.TwoCell f g),
    D.vcomp (D.hcomp (K.map2 φ) (D.id2 (α.app a))) (α.natHom g) =
    D.vcomp (α.natHom f) (D.hcomp (D.id2 (α.app b)) (H.map2 φ))
  nat_id : ∀ (a : C.Obj),
    D.vcomp (D.hcomp (K.mapIdHom a) (D.id2 (α.app a))) (α.natHom (C.id1 a)) =
    D.vcomp (D.lunitHom (α.app a))
      (D.vcomp (D.runitInv (α.app a)) (D.hcomp (D.id2 (α.app a)) (H.mapIdHom a)))
  nat_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    D.vcomp (D.hcomp (K.mapCompHom g f) (D.id2 (α.app a))) (α.natHom (C.comp1 g f)) =
    D.vcomp (D.assocHom (K.map1 g) (K.map1 f) (α.app a))
      (D.vcomp (D.hcomp (D.id2 (K.map1 g)) (α.natHom f))
        (D.vcomp (D.assocInv (K.map1 g) (α.app b) (H.map1 f))
          (D.vcomp (D.hcomp (α.natHom g) (D.id2 (H.map1 f)))
            (D.vcomp (D.assocHom (α.app c) (H.map1 g) (H.map1 f))
              (D.hcomp (D.id2 (α.app c)) (H.mapCompHom g f))))))

/-- Identity pseudonatural transformation `id_H : H ⇒ H`. -/
def pnatId {C D : Bicat.{u}} (H : PseudofunctorData C D) : PseudonatData C D H H where
  app := fun a => D.id1 (H.obj a)
  natHom := fun f => D.vcomp (D.runitHom (H.map1 f)) (D.lunitInv (H.map1 f))
  natInv := fun f => D.vcomp (D.lunitHom (H.map1 f)) (D.runitInv (H.map1 f))

/-- Vertical composition `β ∘ α : H ⇒ L` of pseudonatural transformations. -/
def pnatComp {C D : Bicat.{u}} {H K L : PseudofunctorData C D}
    (β : PseudonatData C D K L) (α : PseudonatData C D H K) : PseudonatData C D H L where
  app := fun a => D.comp1 (β.app a) (α.app a)
  natHom := fun f =>
    D.vcomp (D.assocInv (L.map1 f) (β.app _) (α.app _))
      (D.vcomp (D.hcomp (β.natHom f) (D.id2 (α.app _)))
        (D.vcomp (D.assocHom (β.app _) (K.map1 f) (α.app _))
          (D.vcomp (D.hcomp (D.id2 (β.app _)) (α.natHom f))
            (D.assocInv (β.app _) (α.app _) (H.map1 f)))))
  natInv := fun f =>
    D.vcomp (D.assocHom (β.app _) (α.app _) (H.map1 f))
      (D.vcomp (D.hcomp (D.id2 (β.app _)) (α.natInv f))
        (D.vcomp (D.assocInv (β.app _) (K.map1 f) (α.app _))
          (D.vcomp (D.hcomp (β.natInv f) (D.id2 (α.app _)))
            (D.assocHom (L.map1 f) (β.app _) (α.app _)))))

/-- Left whiskering `F * α : F ∘ H ⇒ F ∘ K` of a pseudonatural transformation by a pseudofunctor. -/
def whiskerLeftPnat {C D E : Bicat.{u}} {H K : PseudofunctorData C D}
    (F : PseudofunctorData D E) (α : PseudonatData C D H K) :
    PseudonatData C E (psComp F H) (psComp F K) where
  app := fun a => F.map1 (α.app a)
  natHom := fun f =>
    E.vcomp (F.mapCompHom (K.map1 f) (α.app _))
      (E.vcomp (F.map2 (α.natHom f)) (F.mapCompInv (α.app _) (H.map1 f)))
  natInv := fun f =>
    E.vcomp (F.mapCompHom (α.app _) (H.map1 f))
      (E.vcomp (F.map2 (α.natInv f)) (F.mapCompInv (K.map1 f) (α.app _)))

/-- Right whiskering `α * F : H ∘ F ⇒ K ∘ F` of a pseudonatural transformation by a pseudofunctor. -/
def whiskerRightPnat {C D E : Bicat.{u}} {H K : PseudofunctorData D E}
    (α : PseudonatData D E H K) (F : PseudofunctorData C D) :
    PseudonatData C E (psComp H F) (psComp K F) where
  app := fun a => α.app (F.obj a)
  natHom := fun f => α.natHom (F.map1 f)
  natInv := fun f => α.natInv (F.map1 f)

/-- The tricategorical left unitor `λ_F : id_D ∘ F ⇒ F` in `Bicat`, whose 1-cell components
are identities. -/
def pnatLambda {C D : Bicat.{u}} (F : PseudofunctorData C D) :
    PseudonatData C D (psComp (psId D) F) F where
  app := fun a => D.id1 (F.obj a)
  natHom := fun f => D.vcomp (D.runitHom (F.map1 f)) (D.lunitInv (F.map1 f))
  natInv := fun f => D.vcomp (D.lunitHom (F.map1 f)) (D.runitInv (F.map1 f))

/-- The inverse tricategorical right unitor `ρ_F⁻¹ : F ⇒ F ∘ id_C` in `Bicat`, whose 1-cell
components are identities. -/
def pnatRhoInv {C D : Bicat.{u}} (F : PseudofunctorData C D) :
    PseudonatData C D F (psComp F (psId C)) where
  app := fun a => D.id1 (F.obj a)
  natHom := fun f => D.vcomp (D.runitHom (F.map1 f)) (D.lunitInv (F.map1 f))
  natInv := fun f => D.vcomp (D.lunitHom (F.map1 f)) (D.runitInv (F.map1 f))

/-- The inverse tricategorical left unitor `λ_F⁻¹ : F ⇒ id_D ∘ F` in `Bicat`, whose 1-cell
components are identities. -/
def pnatLambdaInv {C D : Bicat.{u}} (F : PseudofunctorData C D) :
    PseudonatData C D F (psComp (psId D) F) where
  app := fun a => D.id1 (F.obj a)
  natHom := fun f => D.vcomp (D.runitHom (F.map1 f)) (D.lunitInv (F.map1 f))
  natInv := fun f => D.vcomp (D.lunitHom (F.map1 f)) (D.runitInv (F.map1 f))

/-- The tricategorical right unitor `ρ_F : F ∘ id_C ⇒ F` in `Bicat`, whose 1-cell
components are identities. -/
def pnatRho {C D : Bicat.{u}} (F : PseudofunctorData C D) :
    PseudonatData C D (psComp F (psId C)) F where
  app := fun a => D.id1 (F.obj a)
  natHom := fun f => D.vcomp (D.runitHom (F.map1 f)) (D.lunitInv (F.map1 f))
  natInv := fun f => D.vcomp (D.lunitHom (F.map1 f)) (D.runitInv (F.map1 f))

/-- The inverse tricategorical associator `α⁻¹_{H,G,F} : H ∘ (G ∘ F) ⇒ (H ∘ G) ∘ F` in `Bicat`,
whose 1-cell components are identities. -/
def pnatAlphaInv {C D E B : Bicat.{u}}
    (H : PseudofunctorData E B) (G : PseudofunctorData D E) (F : PseudofunctorData C D) :
    PseudonatData C B (psComp H (psComp G F)) (psComp (psComp H G) F) where
  app := fun a => B.id1 (H.obj (G.obj (F.obj a)))
  natHom := fun f =>
    B.vcomp (B.runitHom (H.map1 (G.map1 (F.map1 f)))) (B.lunitInv (H.map1 (G.map1 (F.map1 f))))
  natInv := fun f =>
    B.vcomp (B.lunitHom (H.map1 (G.map1 (F.map1 f)))) (B.runitInv (H.map1 (G.map1 (F.map1 f))))

/-- The tricategorical associator `α_{H,G,F} : (H ∘ G) ∘ F ⇒ H ∘ (G ∘ F)` in `Bicat`,
whose 1-cell components are identities. -/
def pnatAlpha {C D E B : Bicat.{u}}
    (H : PseudofunctorData E B) (G : PseudofunctorData D E) (F : PseudofunctorData C D) :
    PseudonatData C B (psComp (psComp H G) F) (psComp H (psComp G F)) where
  app := fun a => B.id1 (H.obj (G.obj (F.obj a)))
  natHom := fun f =>
    B.vcomp (B.runitHom (H.map1 (G.map1 (F.map1 f)))) (B.lunitInv (H.map1 (G.map1 (F.map1 f))))
  natInv := fun f =>
    B.vcomp (B.lunitHom (H.map1 (G.map1 (F.map1 f)))) (B.runitInv (H.map1 (G.map1 (F.map1 f))))

/-- A modification `α ⇛ β` between pseudonatural transformations `α, β : H ⇒ K`. -/
structure Modification {C D : Bicat.{u}} {H K : PseudofunctorData C D}
    (α β : PseudonatData C D H K) where
  app : (a : C.Obj) → D.TwoCell (α.app a) (β.app a)
  nat : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (D.hcomp (D.id2 (K.map1 f)) (app a)) (β.natHom f) =
    D.vcomp (α.natHom f) (D.hcomp (app b) (D.id2 (H.map1 f)))

/-- An invertible modification `α ≅ β`. -/
structure IsoModification {C D : Bicat.{u}} {H K : PseudofunctorData C D}
    (α β : PseudonatData C D H K) where
  hom : Modification α β
  inv : Modification β α
  hom_inv : ∀ (a : C.Obj), D.vcomp (hom.app a) (inv.app a) = D.id2 (α.app a)
  inv_hom : ∀ (a : C.Obj), D.vcomp (inv.app a) (hom.app a) = D.id2 (β.app a)

/-- Gurski's source pseudonatural transformation for `Γ`:
`λ_F ∘ (ε * F) ∘ α⁻¹_{F,G,F} ∘ (F * η) ∘ ρ⁻¹_F : F ⇒ F`. -/
def gurskiSourceGam {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    PseudonatData C D F F :=
  pnatComp
    (pnatComp
      (pnatComp
        (pnatComp (pnatLambda F) (whiskerRightPnat ε F))
        (pnatAlphaInv F G F))
      (whiskerLeftPnat F η))
    (pnatRhoInv F)

/-- Simplified Gray-category-style source pseudonatural transformation for `Γ`:
`(ε * F) ∘ (F * η) : F ⇒ F`, dropping the identity-component associator and unitors. -/
def simpleSourceGam {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    PseudonatData C D F F where
  app := fun a => D.comp1 (ε.app (F.obj a)) (F.map1 (η.app a))
  natHom := fun f =>
    D.vcomp (D.assocInv (F.map1 f) (ε.app (F.obj _)) (F.map1 (η.app _)))
      (D.vcomp (D.hcomp (ε.natHom (F.map1 f)) (D.id2 (F.map1 (η.app _))))
        (D.vcomp (D.assocHom (ε.app (F.obj _)) (F.map1 (G.map1 (F.map1 f))) (F.map1 (η.app _)))
          (D.vcomp
            (D.hcomp (D.id2 (ε.app (F.obj _)))
              ((whiskerLeftPnat F η).natHom f))
            (D.assocInv (ε.app (F.obj _)) (F.map1 (η.app _)) (F.map1 f)))))
  natInv := fun f =>
    D.vcomp (D.assocHom (ε.app (F.obj _)) (F.map1 (η.app _)) (F.map1 f))
      (D.vcomp
        (D.hcomp (D.id2 (ε.app (F.obj _)))
          ((whiskerLeftPnat F η).natInv f))
        (D.vcomp (D.assocInv (ε.app (F.obj _)) (F.map1 (G.map1 (F.map1 f))) (F.map1 (η.app _)))
          (D.vcomp (D.hcomp (ε.natInv (F.map1 f)) (D.id2 (F.map1 (η.app _))))
            (D.assocHom (F.map1 f) (ε.app (F.obj _)) (F.map1 (η.app _))))))

/-- Gurski's target pseudonatural transformation for `Σ`:
`ρ_G ∘ (G * ε) ∘ α_{G,F,G} ∘ (η * G) ∘ λ⁻¹_G : G ⇒ G`. -/
def gurskiTargetSig {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    PseudonatData D C G G :=
  pnatComp
    (pnatComp
      (pnatComp
        (pnatComp (pnatRho G) (whiskerLeftPnat G ε))
        (pnatAlpha G F G))
      (whiskerRightPnat η G))
    (pnatLambdaInv G)

/-- Simplified Gray-category-style target pseudonatural transformation for `Σ`:
`(G * ε) ∘ (η * G) : G ⇒ G`, dropping the identity-component associator and unitors. -/
def simpleTargetSig {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) :
    PseudonatData D C G G where
  app := fun b => C.comp1 (G.map1 (ε.app b)) (η.app (G.obj b))
  natHom := fun g =>
    C.vcomp (C.assocInv (G.map1 g) (G.map1 (ε.app _)) (η.app (G.obj _)))
      (C.vcomp (C.hcomp ((whiskerLeftPnat G ε).natHom g) (C.id2 (η.app (G.obj _))))
        (C.vcomp (C.assocHom (G.map1 (ε.app _)) (G.map1 (F.map1 (G.map1 g))) (η.app (G.obj _)))
          (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app _))) (η.natHom (G.map1 g)))
            (C.assocInv (G.map1 (ε.app _)) (η.app (G.obj _)) (G.map1 g)))))
  natInv := fun g =>
    C.vcomp (C.assocHom (G.map1 (ε.app _)) (η.app (G.obj _)) (G.map1 g))
      (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app _))) (η.natInv (G.map1 g)))
        (C.vcomp (C.assocInv (G.map1 (ε.app _)) (G.map1 (F.map1 (G.map1 g))) (η.app (G.obj _)))
          (C.vcomp (C.hcomp ((whiskerLeftPnat G ε).natInv g) (C.id2 (η.app (G.obj _))))
            (C.assocHom (G.map1 g) (G.map1 (ε.app _)) (η.app (G.obj _))))))

/-- Unpacking a 5-fold unit-padded composite under a pseudofunctor `K` using `mapCompInv`,
`mapIdInv`, and the bicategory unitors. -/
def unpackUnder {C D : Bicat.{u}} (K : PseudofunctorData C D)
    {a b c : C.Obj} (u : C.Hom b c) (v : C.Hom a b) :
    D.TwoCell
      (K.map1 (C.comp1 (C.comp1 (C.comp1 (C.comp1 (C.id1 c) u) (C.id1 b)) v) (C.id1 a)))
      (D.comp1 (K.map1 u) (K.map1 v)) :=
  D.vcomp (K.mapCompInv _ (C.id1 a))
    (D.vcomp (D.hcomp (D.id2 _) (K.mapIdInv a))
      (D.vcomp (D.runitHom _)
        (D.vcomp (K.mapCompInv _ v)
          (D.hcomp
            (D.vcomp (K.mapCompInv _ (C.id1 b))
              (D.vcomp (D.hcomp (D.id2 _) (K.mapIdInv b))
                (D.vcomp (D.runitHom _)
                  (D.vcomp (K.mapCompInv (C.id1 c) u)
                    (D.vcomp (D.hcomp (K.mapIdInv c) (D.id2 (K.map1 u)))
                      (D.lunitHom (K.map1 u)))))))
            (D.id2 (K.map1 v))))))

/-- Packing a 2-fold composite into a 5-fold unit-padded composite using bicategory unitors. -/
def packUnit5 (B : Bicat.{u}) {a b c : B.Obj} (u : B.Hom b c) (v : B.Hom a b) :
    B.TwoCell
      (B.comp1 u v)
      (B.comp1 (B.comp1 (B.comp1 (B.comp1 (B.id1 c) u) (B.id1 b)) v) (B.id1 a)) :=
  B.vcomp (B.hcomp (B.lunitInv u) (B.id2 v))
    (B.vcomp (B.hcomp (B.runitInv (B.comp1 (B.id1 c) u)) (B.id2 v))
      (B.runitInv (B.comp1 (B.comp1 (B.comp1 (B.id1 c) u) (B.id1 b)) v)))

/-- Pair of invertible triangulator modifications `(Γ, Σ)` in Gurski's full form. -/
structure GurskiModPair {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) where
  gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F)
  sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)

/-- Pair of invertible triangulator modifications `(Γ, Σ)` in the simplified Gray-style form. -/
structure SimpleModPair {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) where
  gam : IsoModification (simpleSourceGam F G η ε) (pnatId F)
  sig : IsoModification (pnatId G) (simpleTargetSig F G η ε)

/-- Gurski's first swallowtail identity (on `ε_b` in `D`). -/
def GurskiSwallowtail1 {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D))
    (gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)) : Prop :=
  ∀ (b : D.Obj),
    D.vcomp
      (D.hcomp (D.id2 (ε.app b))
        (D.vcomp (F.mapIdHom (G.obj b))
          (D.vcomp (F.map2 (sig.hom.app b))
            (unpackUnder F (G.map1 (ε.app b)) (η.app (G.obj b))))))
      (D.vcomp (D.assocInv (ε.app b) (F.map1 (G.map1 (ε.app b))) (F.map1 (η.app (G.obj b))))
        (D.vcomp (D.hcomp (ε.natInv (ε.app b)) (D.id2 (F.map1 (η.app (G.obj b)))))
          (D.vcomp (D.assocHom (ε.app b) (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b))))
            (D.vcomp
              (D.hcomp (D.id2 (ε.app b))
                (packUnit5 D (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b)))))
              (D.hcomp (D.id2 (ε.app b)) (gam.hom.app (G.obj b))))))) =
    D.id2 (D.comp1 (ε.app b) (D.id1 (F.obj (G.obj b))))

/-- Gurski's second swallowtail identity (on `η_a` in `C`). -/
def GurskiSwallowtail2 {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D))
    (gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)) : Prop :=
  ∀ (a : C.Obj),
    C.vcomp
      (C.hcomp (sig.hom.app (F.obj a)) (C.id2 (η.app a)))
      (C.vcomp
        (C.hcomp
          (C.vcomp (C.runitHom _)
            (C.vcomp (C.hcomp (C.runitHom _) (C.id2 (η.app (G.obj (F.obj a)))))
              (C.hcomp (C.lunitHom (G.map1 (ε.app (F.obj a)))) (C.id2 (η.app (G.obj (F.obj a)))))))
          (C.id2 (η.app a)))
        (C.vcomp (C.assocHom (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))) (η.app a))
          (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app (F.obj a)))) (η.natInv (η.app a)))
            (C.vcomp (C.assocInv (G.map1 (ε.app (F.obj a))) (G.map1 (F.map1 (η.app a))) (η.app a))
              (C.hcomp
                (C.vcomp (G.mapCompHom (ε.app (F.obj a)) (F.map1 (η.app a)))
                  (C.vcomp (G.map2 (packUnit5 D (ε.app (F.obj a)) (F.map1 (η.app a))))
                    (C.vcomp (G.map2 (gam.hom.app a)) (G.mapIdInv (F.obj a)))))
                (C.id2 (η.app a))))))) =
    C.id2 (C.comp1 (C.id1 (G.obj (F.obj a))) (η.app a))

/-- Simplified Gray-category-style first swallowtail identity (on `ε_b` in `D`). -/
def SimpleSwallowtail1 {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D))
    (gam : IsoModification (simpleSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (simpleTargetSig F G η ε)) : Prop :=
  ∀ (b : D.Obj),
    D.vcomp
      (D.hcomp (D.id2 (ε.app b))
        (D.vcomp (F.mapIdHom (G.obj b))
          (D.vcomp (F.map2 (sig.hom.app b))
            (F.mapCompInv (G.map1 (ε.app b)) (η.app (G.obj b))))))
      (D.vcomp (D.assocInv (ε.app b) (F.map1 (G.map1 (ε.app b))) (F.map1 (η.app (G.obj b))))
        (D.vcomp (D.hcomp (ε.natInv (ε.app b)) (D.id2 (F.map1 (η.app (G.obj b)))))
          (D.vcomp (D.assocHom (ε.app b) (ε.app (F.obj (G.obj b))) (F.map1 (η.app (G.obj b))))
            (D.hcomp (D.id2 (ε.app b)) (gam.hom.app (G.obj b)))))) =
    D.id2 (D.comp1 (ε.app b) (D.id1 (F.obj (G.obj b))))

/-- Simplified Gray-category-style second swallowtail identity (on `η_a` in `C`). -/
def SimpleSwallowtail2 {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D))
    (gam : IsoModification (simpleSourceGam F G η ε) (pnatId F))
    (sig : IsoModification (pnatId G) (simpleTargetSig F G η ε)) : Prop :=
  ∀ (a : C.Obj),
    C.vcomp
      (C.hcomp (sig.hom.app (F.obj a)) (C.id2 (η.app a)))
      (C.vcomp (C.assocHom (G.map1 (ε.app (F.obj a))) (η.app (G.obj (F.obj a))) (η.app a))
        (C.vcomp (C.hcomp (C.id2 (G.map1 (ε.app (F.obj a)))) (η.natInv (η.app a)))
          (C.vcomp (C.assocInv (G.map1 (ε.app (F.obj a))) (G.map1 (F.map1 (η.app a))) (η.app a))
            (C.hcomp
              (C.vcomp (G.mapCompHom (ε.app (F.obj a)) (F.map1 (η.app a)))
                (C.vcomp (G.map2 (gam.hom.app a)) (G.mapIdInv (F.obj a))))
              (C.id2 (η.app a)))))) =
    C.id2 (C.comp1 (C.id1 (G.obj (F.obj a))) (η.app a))

/-- A full Gurski biadjunction structure on fixed `(F, G, η, ε)`. -/
structure GurskiBiadjunction {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) where
  gam : IsoModification (gurskiSourceGam F G η ε) (pnatId F)
  sig : IsoModification (pnatId G) (gurskiTargetSig F G η ε)
  swallowtail1 : GurskiSwallowtail1 F G η ε gam sig
  swallowtail2 : GurskiSwallowtail2 F G η ε gam sig

/-- A simplified Gray-category-style biadjunction structure on fixed `(F, G, η, ε)`. -/
structure SimpleBiadjunction {C D : Bicat.{u}}
    (F : PseudofunctorData C D) (G : PseudofunctorData D C)
    (η : PseudonatData C C (psId C) (psComp G F))
    (ε : PseudonatData D D (psComp F G) (psId D)) where
  gam : IsoModification (simpleSourceGam F G η ε) (pnatId F)
  sig : IsoModification (pnatId G) (simpleTargetSig F G η ε)
  swallowtail1 : SimpleSwallowtail1 F G η ε gam sig
  swallowtail2 : SimpleSwallowtail2 F G η ε gam sig

/-- Coherence for bicategories implies that for any pseudofunctors `F : C → D`, `G : D → C`
and pseudonatural transformations `η : id_C ⇒ G ∘ F`, `ε : F ∘ G ⇒ id_D`:
1. The set of Gurski invertible modification pairs `(Γ, Σ)` is in bijection with the set of
   simplified Gray-style invertible modification pairs.
2. The set of full Gurski biadjunctions (satisfying Gurski's two swallowtail identities) is
   in bijection with the set of simplified Gray-style biadjunctions (satisfying the Gray-style
   swallowtail identities). -/
theorem main :
    ∀ (C D : Bicat.{u})
      (F : PseudofunctorData C D) (G : PseudofunctorData D C)
      (_hF : IsPseudofunctor C D F) (_hG : IsPseudofunctor D C G)
      (η : PseudonatData C C (psId C) (psComp G F))
      (ε : PseudonatData D D (psComp F G) (psId D))
      (_hη : IsPseudonat C C (psId C) (psComp G F) η)
      (_hε : IsPseudonat D D (psComp F G) (psId D) ε),
      Nonempty (GurskiModPair F G η ε ≃ SimpleModPair F G η ε) ∧
      Nonempty (GurskiBiadjunction F G η ε ≃ SimpleBiadjunction F G η ε) := by
  sorry

end OMA.S_mo_387546
