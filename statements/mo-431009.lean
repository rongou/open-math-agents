import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_431009

/-!
# Unitors and Identity Morphisms in Double Bicategories (Morton / Verity)

This file formalizes the precise role of identity 1-morphisms (`Obj → 1-Mor`)
and left/right unitors (`1-Mor → 2-Iso`) in a bicategory and in a double
bicategory (a bicategory internal to `Bicat`, following Verity and Morton):

1. **Kelly coherence for unitors in a bicategory**: from identity 1-morphisms
   `id₁ : (A : Obj) → Hom A A`, an associator `assoc`, and left/right unitors
   `lunit, runit : (f : Hom A B) → TwoIso ...` satisfying the pentagon and
   middle triangle axioms, the two outer triangle identities and the equality
   `lunit (id₁ A) = runit (id₁ A)` follow automatically.
2. **Uniqueness of identity 1-morphisms**: any alternative identity candidate
   `e : Hom A A` equipped with coherent natural left/right unitors is related
   to `id₁ A` by a unique coherent 2-isomorphism.
3. **Square unitors and globular embedding in a double bicategory**: in a
   double bicategory `(H, V, Sq)`, the horizontal and vertical identity squares
   `hSqId` and `vSqId` satisfy left and right unit laws governed precisely by
   the boundary action of the 1-morphism-to-2-isomorphism unitors of `H` and
   `V`, their actions agree on the identity square of an object, and horizontal
   2-cells embed functorially into squares.
4. **Non-strict witness**: there exists a concrete weak double bicategory in
   which `H.hcomp (H.id₁ B) h ≠ h` and `V.hcomp (V.id₁ B) v ≠ v`, witnessing
   that unitors genuinely live in 2-morphisms rather than 1-morphisms.
-/

/-- A 2-isomorphism between parallel 1-morphisms in a bicategory structure. -/
structure TwoIso {Hom : Type} (TwoMor : Hom → Hom → Type)
    (id₂ : (f : Hom) → TwoMor f f)
    (vcomp : {f g h : Hom} → TwoMor g h → TwoMor f g → TwoMor f h)
    (f g : Hom) where
  to : TwoMor f g
  inv : TwoMor g f
  to_inv : vcomp to inv = id₂ g
  inv_to : vcomp inv to = id₂ f

/-- A bicategory on a fixed type of objects `Obj`, explicitly distinguishing
identity 1-morphisms `id₁ : (A : Obj) → Hom A A` from left and right unitors
`lunit, runit : Hom A B → TwoIso ...`. -/
structure BicatOn (Obj : Type) where
  Hom : Obj → Obj → Type
  TwoMor : {A B : Obj} → Hom A B → Hom A B → Type
  id₂ : {A B : Obj} → (f : Hom A B) → TwoMor f f
  vcomp : {A B : Obj} → {f g h : Hom A B} → TwoMor g h → TwoMor f g → TwoMor f h
  vcomp_id_left : {A B : Obj} → {f g : Hom A B} → (α : TwoMor f g) →
    vcomp (id₂ g) α = α
  vcomp_id_right : {A B : Obj} → {f g : Hom A B} → (α : TwoMor f g) →
    vcomp α (id₂ f) = α
  vcomp_assoc : {A B : Obj} → {f g h k : Hom A B} →
    (γ : TwoMor h k) → (β : TwoMor g h) → (α : TwoMor f g) →
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  id₁ : (A : Obj) → Hom A A
  hcomp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  hcomp₂ : {A B C : Obj} → {g g' : Hom B C} → {f f' : Hom A B} →
    TwoMor g g' → TwoMor f f' → TwoMor (hcomp g f) (hcomp g' f')
  hcomp₂_id : {A B C : Obj} → (g : Hom B C) → (f : Hom A B) →
    hcomp₂ (id₂ g) (id₂ f) = id₂ (hcomp g f)
  interchange : {A B C : Obj} → {g g' g'' : Hom B C} → {f f' f'' : Hom A B} →
    (β₂ : TwoMor g' g'') → (β₁ : TwoMor g g') →
    (α₂ : TwoMor f' f'') → (α₁ : TwoMor f f') →
    hcomp₂ (vcomp β₂ β₁) (vcomp α₂ α₁) = vcomp (hcomp₂ β₂ α₂) (hcomp₂ β₁ α₁)
  assoc : {A B C D : Obj} → (h : Hom C D) → (g : Hom B C) → (f : Hom A B) →
    TwoIso TwoMor id₂ vcomp (hcomp (hcomp h g) f) (hcomp h (hcomp g f))
  assoc_nat : {A B C D : Obj} →
    {h h' : Hom C D} → {g g' : Hom B C} → {f f' : Hom A B} →
    (γ : TwoMor h h') → (β : TwoMor g g') → (α : TwoMor f f') →
    vcomp (assoc h' g' f').to (hcomp₂ (hcomp₂ γ β) α) =
      vcomp (hcomp₂ γ (hcomp₂ β α)) (assoc h g f).to
  pentagon : {A B C D E : Obj} →
    (k : Hom D E) → (h : Hom C D) → (g : Hom B C) → (f : Hom A B) →
    vcomp (hcomp₂ (id₂ k) (assoc h g f).to)
      (vcomp (assoc k (hcomp h g) f).to (hcomp₂ (assoc k h g).to (id₂ f))) =
      vcomp (assoc k h (hcomp g f)).to (assoc (hcomp k h) g f).to
  lunit : {A B : Obj} → (f : Hom A B) →
    TwoIso TwoMor id₂ vcomp (hcomp (id₁ B) f) f
  runit : {A B : Obj} → (f : Hom A B) →
    TwoIso TwoMor id₂ vcomp (hcomp f (id₁ A)) f
  lunit_nat : {A B : Obj} → {f g : Hom A B} → (α : TwoMor f g) →
    vcomp (lunit g).to (hcomp₂ (id₂ (id₁ B)) α) = vcomp α (lunit f).to
  runit_nat : {A B : Obj} → {f g : Hom A B} → (α : TwoMor f g) →
    vcomp (runit g).to (hcomp₂ α (id₂ (id₁ A))) = vcomp α (runit f).to
  triangle : {A B C : Obj} → (g : Hom B C) → (f : Hom A B) →
    vcomp (hcomp₂ (id₂ g) (lunit f).to) (assoc g (id₁ B) f).to =
      hcomp₂ (runit g).to (id₂ f)

/-- An alternative candidate identity 1-morphism on an object `A` of a
bicategory, equipped with coherent natural left and right unitors. -/
structure AltUnit {Obj : Type} (B : BicatOn Obj) (A : Obj) where
  e : B.Hom A A
  lunit' : {X : Obj} → (f : B.Hom X A) →
    TwoIso B.TwoMor B.id₂ B.vcomp (B.hcomp e f) f
  runit' : {Y : Obj} → (g : B.Hom A Y) →
    TwoIso B.TwoMor B.id₂ B.vcomp (B.hcomp g e) g
  lunit'_nat : {X : Obj} → {f g : B.Hom X A} → (α : B.TwoMor f g) →
    B.vcomp (lunit' g).to (B.hcomp₂ (B.id₂ e) α) = B.vcomp α (lunit' f).to
  runit'_nat : {Y : Obj} → {f g : B.Hom A Y} → (α : B.TwoMor f g) →
    B.vcomp (runit' g).to (B.hcomp₂ α (B.id₂ e)) = B.vcomp α (runit' f).to
  triangle' : {X Y : Obj} → (g : B.Hom A Y) → (f : B.Hom X A) →
    B.vcomp (B.hcomp₂ (B.id₂ g) (lunit' f).to) (B.assoc g e f).to =
      B.hcomp₂ (runit' g).to (B.id₂ f)

/-- A double bicategory (Verity / Morton) with shared objects `Obj`, horizontal
bicategory `H`, vertical bicategory `V`, squares `Sq`, horizontal and vertical
square composition and identities, globular boundary action `act`, interchange,
and square unit laws induced by the 1-morphism-to-2-isomorphism unitors of `H`
and `V`. -/
structure DoubleBicat where
  Obj : Type
  H : BicatOn Obj
  V : BicatOn Obj
  Sq : {A B C D : Obj} → H.Hom A B → H.Hom C D → V.Hom A C → V.Hom B D → Type
  hSqComp : {A B C D E F : Obj} →
    {h₂ : H.Hom B C} → {k₂ : H.Hom E F} → {v₂ : V.Hom B E} → {v₃ : V.Hom C F} →
    {h₁ : H.Hom A B} → {k₁ : H.Hom D E} → {v₁ : V.Hom A D} →
    Sq h₂ k₂ v₂ v₃ → Sq h₁ k₁ v₁ v₂ → Sq (H.hcomp h₂ h₁) (H.hcomp k₂ k₁) v₁ v₃
  vSqComp : {A B C D E F : Obj} →
    {h₁ : H.Hom A B} → {h₂ : H.Hom C D} → {h₃ : H.Hom E F} →
    {v₁ : V.Hom A C} → {v₂ : V.Hom B D} → {v₁' : V.Hom C E} → {v₂' : V.Hom D F} →
    Sq h₂ h₃ v₁' v₂' → Sq h₁ h₂ v₁ v₂ → Sq h₁ h₃ (V.hcomp v₁' v₁) (V.hcomp v₂' v₂)
  hSqId : {A C : Obj} → (v : V.Hom A C) → Sq (H.id₁ A) (H.id₁ C) v v
  vSqId : {A B : Obj} → (h : H.Hom A B) → Sq h h (V.id₁ A) (V.id₁ B)
  act : {A B C D : Obj} →
    {h₁ h₁' : H.Hom A B} → {h₂ h₂' : H.Hom C D} →
    {v₁ v₁' : V.Hom A C} → {v₂ v₂' : V.Hom B D} →
    H.TwoMor h₁ h₁' → H.TwoMor h₂ h₂' → V.TwoMor v₁ v₁' → V.TwoMor v₂ v₂' →
    Sq h₁ h₂ v₁ v₂ → Sq h₁' h₂' v₁' v₂'
  act_id : {A B C D : Obj} →
    {h₁ : H.Hom A B} → {h₂ : H.Hom C D} → {v₁ : V.Hom A C} → {v₂ : V.Hom B D} →
    (σ : Sq h₁ h₂ v₁ v₂) →
    act (H.id₂ h₁) (H.id₂ h₂) (V.id₂ v₁) (V.id₂ v₂) σ = σ
  act_comp : {A B C D : Obj} →
    {h₁ h₁' h₁'' : H.Hom A B} → {h₂ h₂' h₂'' : H.Hom C D} →
    {v₁ v₁' v₁'' : V.Hom A C} → {v₂ v₂' v₂'' : V.Hom B D} →
    (α₁' : H.TwoMor h₁' h₁'') → (α₁ : H.TwoMor h₁ h₁') →
    (α₂' : H.TwoMor h₂' h₂'') → (α₂ : H.TwoMor h₂ h₂') →
    (β₁' : V.TwoMor v₁' v₁'') → (β₁ : V.TwoMor v₁ v₁') →
    (β₂' : V.TwoMor v₂' v₂'') → (β₂ : V.TwoMor v₂ v₂') →
    (σ : Sq h₁ h₂ v₁ v₂) →
    act α₁' α₂' β₁' β₂' (act α₁ α₂ β₁ β₂ σ) =
      act (H.vcomp α₁' α₁) (H.vcomp α₂' α₂) (V.vcomp β₁' β₁) (V.vcomp β₂' β₂) σ
  sq_interchange : {A B C D E F G I J : Obj} →
    {h₁ : H.Hom A B} → {h₂ : H.Hom B C} →
    {m₁ : H.Hom D E} → {m₂ : H.Hom E F} →
    {k₁ : H.Hom G I} → {k₂ : H.Hom I J} →
    {v₁ : V.Hom A D} → {v₂ : V.Hom B E} → {v₃ : V.Hom C F} →
    {w₁ : V.Hom D G} → {w₂ : V.Hom E I} → {w₃ : V.Hom F J} →
    (σ₂₂ : Sq m₂ k₂ w₂ w₃) → (σ₂₁ : Sq m₁ k₁ w₁ w₂) →
    (σ₁₂ : Sq h₂ m₂ v₂ v₃) → (σ₁₁ : Sq h₁ m₁ v₁ v₂) →
    vSqComp (hSqComp σ₂₂ σ₂₁) (hSqComp σ₁₂ σ₁₁) =
      hSqComp (vSqComp σ₂₂ σ₁₂) (vSqComp σ₂₁ σ₁₁)
  hSq_lunit : {A B C D : Obj} →
    {h₁ : H.Hom A B} → {h₂ : H.Hom C D} → {v₁ : V.Hom A C} → {v₂ : V.Hom B D} →
    (σ : Sq h₁ h₂ v₁ v₂) →
    hSqComp (hSqId v₂) σ =
      act (H.lunit h₁).inv (H.lunit h₂).inv (V.id₂ v₁) (V.id₂ v₂) σ
  hSq_runit : {A B C D : Obj} →
    {h₁ : H.Hom A B} → {h₂ : H.Hom C D} → {v₁ : V.Hom A C} → {v₂ : V.Hom B D} →
    (σ : Sq h₁ h₂ v₁ v₂) →
    hSqComp σ (hSqId v₁) =
      act (H.runit h₁).inv (H.runit h₂).inv (V.id₂ v₁) (V.id₂ v₂) σ
  vSq_lunit : {A B C D : Obj} →
    {h₁ : H.Hom A B} → {h₂ : H.Hom C D} → {v₁ : V.Hom A C} → {v₂ : V.Hom B D} →
    (σ : Sq h₁ h₂ v₁ v₂) →
    vSqComp (vSqId h₂) σ =
      act (H.id₂ h₁) (H.id₂ h₂) (V.lunit v₁).inv (V.lunit v₂).inv σ
  vSq_runit : {A B C D : Obj} →
    {h₁ : H.Hom A B} → {h₂ : H.Hom C D} → {v₁ : V.Hom A C} → {v₂ : V.Hom B D} →
    (σ : Sq h₁ h₂ v₁ v₂) →
    vSqComp σ (vSqId h₁) =
      act (H.id₂ h₁) (H.id₂ h₂) (V.runit v₁).inv (V.runit v₂).inv σ
  id_sq_compat : (A : Obj) → hSqId (V.id₁ A) = vSqId (H.id₁ A)

/-- Canonical globular embedding of a horizontal 2-cell into a square with
vertical identity boundaries. -/
def embedH (D : DoubleBicat) {A B : D.Obj} {h h' : D.H.Hom A B}
    (α : D.H.TwoMor h h') : D.Sq h h' (D.V.id₁ A) (D.V.id₁ B) :=
  D.act (D.H.id₂ h) α (D.V.id₂ (D.V.id₁ A)) (D.V.id₂ (D.V.id₁ B)) (D.vSqId h)

theorem main :
    -- 1. Kelly coherence for unitors (1-Mor → 2-Iso) in any bicategory:
    (∀ (Obj : Type) (B : BicatOn Obj),
      (∀ {A B' C : Obj} (g : B.Hom B' C) (f : B.Hom A B'),
        B.vcomp (B.lunit (B.hcomp g f)).to (B.assoc (B.id₁ C) g f).to =
          B.hcomp₂ (B.lunit g).to (B.id₂ f)) ∧
      (∀ {A B' C : Obj} (g : B.Hom B' C) (f : B.Hom A B'),
        B.vcomp (B.hcomp₂ (B.id₂ g) (B.runit f).to) (B.assoc g f (B.id₁ A)).to =
          (B.runit (B.hcomp g f)).to) ∧
      (∀ (A : Obj), (B.lunit (B.id₁ A)).to = (B.runit (B.id₁ A)).to)) ∧
    -- 2. Uniqueness of identity 1-morphisms up to unique coherent 2-isomorphism:
    (∀ (Obj : Type) (B : BicatOn Obj) (A : Obj) (U : AltUnit B A),
      ∃ (φ : TwoIso B.TwoMor B.id₂ B.vcomp (B.id₁ A) U.e),
        (∀ {X : Obj} (f : B.Hom X A),
          B.vcomp (U.lunit' f).to (B.hcomp₂ φ.to (B.id₂ f)) = (B.lunit f).to) ∧
        (∀ {Y : Obj} (g : B.Hom A Y),
          B.vcomp (U.runit' g).to (B.hcomp₂ (B.id₂ g) φ.to) = (B.runit g).to) ∧
        (∀ (ψ : B.TwoMor (B.id₁ A) U.e),
          B.vcomp (U.lunit' (B.id₁ A)).to (B.hcomp₂ ψ (B.id₂ (B.id₁ A))) =
            (B.lunit (B.id₁ A)).to →
          ψ = φ.to)) ∧
    -- 3. Double bicategory square unit restoration, identity compatibility,
    --    globular embedding functoriality, and interchange with identity squares:
    (∀ (D : DoubleBicat),
      (∀ {A B C D' : D.Obj} {h₁ : D.H.Hom A B} {h₂ : D.H.Hom C D'}
          {v₁ : D.V.Hom A C} {v₂ : D.V.Hom B D'} (σ : D.Sq h₁ h₂ v₁ v₂),
        D.act (D.H.lunit h₁).to (D.H.lunit h₂).to (D.V.id₂ v₁) (D.V.id₂ v₂)
          (D.hSqComp (D.hSqId v₂) σ) = σ ∧
        D.act (D.H.runit h₁).to (D.H.runit h₂).to (D.V.id₂ v₁) (D.V.id₂ v₂)
          (D.hSqComp σ (D.hSqId v₁)) = σ ∧
        D.act (D.H.id₂ h₁) (D.H.id₂ h₂) (D.V.lunit v₁).to (D.V.lunit v₂).to
          (D.vSqComp (D.vSqId h₂) σ) = σ ∧
        D.act (D.H.id₂ h₁) (D.H.id₂ h₂) (D.V.runit v₁).to (D.V.runit v₂).to
          (D.vSqComp σ (D.vSqId h₁)) = σ) ∧
      (∀ (A : D.Obj),
        D.hSqComp (D.hSqId (D.V.id₁ A)) (D.vSqId (D.H.id₁ A)) =
          D.hSqComp (D.vSqId (D.H.id₁ A)) (D.hSqId (D.V.id₁ A))) ∧
      (∀ {A B : D.Obj} (h : D.H.Hom A B),
        embedH D (D.H.id₂ h) = D.vSqId h) ∧
      (∀ {A B : D.Obj} {h h' h'' : D.H.Hom A B}
          (β : D.H.TwoMor h' h'') (α : D.H.TwoMor h h'),
        D.act (D.H.id₂ h) β (D.V.id₂ (D.V.id₁ A)) (D.V.id₂ (D.V.id₁ B))
          (embedH D α) = embedH D (D.H.vcomp β α)) ∧
      (∀ {A B C D' E F : D.Obj}
          {h : D.H.Hom A B} {m : D.H.Hom C D'} {k : D.H.Hom E F}
          {v₁ : D.V.Hom A C} {v₂ : D.V.Hom B D'}
          {w₁ : D.V.Hom C E} {w₂ : D.V.Hom D' F}
          (σ₂ : D.Sq m k w₁ w₂) (σ₁ : D.Sq h m v₁ v₂),
        D.vSqComp (D.hSqComp (D.hSqId w₂) σ₂) (D.hSqComp (D.hSqId v₂) σ₁) =
          D.hSqComp (D.vSqComp (D.hSqId w₂) (D.hSqId v₂))
            (D.vSqComp σ₂ σ₁))) ∧
    -- 4. Non-strict double bicategory witness:
    (∃ (D : DoubleBicat) (A B : D.Obj) (h : D.H.Hom A B) (v : D.V.Hom A B),
      D.H.hcomp (D.H.id₁ B) h ≠ h ∧ D.V.hcomp (D.V.id₁ B) v ≠ v) := by
  sorry

end OMA.S_mo_431009
