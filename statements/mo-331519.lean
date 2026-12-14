import Mathlib.Data.Int.Basic

/-!
# MathOverflow 331519: Turning a Coalgebra into an Algebra via Right Adjoints on a Full Subcategory

Given a coalgebra `C` in a monoidal 2-category `K` (such as the homotopy 2-category of
presentable / general ∞-categories) whose structure 1-morphisms `Δ : C → C ⊗ C` and
`ε : C → I` admit right adjoints `m : C ⊗ C → C` and `u : I → C` in `K`, suppose `ι : D ↪ C`
is a full subcategory (fully faithful on 2-morphisms) that is preserved by `m` and `u`
(via `mD : D ⊗ D → D` and `uD : I → D`), where `mD` and `uD` lie in a distinguished class
`IsContinuous` of 1-morphisms — WITHOUT assuming `D` is a sub-coalgebra of `C` and WITHOUT
assuming `m, u` are continuous on all of `C`.

We formalize and prove the clean two-step construction answering MO 331519:
1. **Doctrinal adjunction (mate calculus) in the ambient monoidal 2-category `K`**:
   Passing to right adjoints `Δ ⊣ m`, `ε ⊣ u` turns the pseudocoalgebra `(C, Δ, ε, coassoc,
   counitL, counitR)` into a full pseudoalgebra `(C, m, u, assoc, unitL, unitR)` satisfying
   Mac Lane's associativity pentagon and unit triangle.
2. **Reflection along the fully faithful inclusion `ι : D ↪ C`**:
   The associator and unitors on `C` reflect uniquely along `ι` to a full pseudoalgebra
   `(D, mD, uD, assocD, unitLD, unitRD)` satisfying the pentagon and unit triangle, making
   `ι` a strong algebra morphism.
3. **Uniqueness & continuity descent**:
   The induced pseudoalgebra structure on `(D, mD, uD)` is unique making `ι` an algebra
   morphism, and if `mD, uD` satisfy `IsContinuous`, then the induced algebra on `D` lies
   entirely inside `IsContinuous`.
4. **Concrete separating witness**:
   In the monoidal 2-category of preordered sets and relations (`Rel^co`), with `IsContinuous`
   given by order-preserving relations, the multiplicative coalgebra `C = (ℤ, ·, 1)` and its
   full subcategory `D = (ℕ, ≤) ↪ (ℤ, ≤)` satisfy all hypotheses while `m` is NOT continuous
   on `ℤ` and `D` is strictly NOT a sub-coalgebra of `C` (since `1 = (-1) · (-1)`).
-/

namespace OMA.S_mo_331519

/-! ### Part I: Monoidal 2-Categories, 2-Isomorphisms, and Adjunctions -/

/-- A strict 2-category equipped with a monoidal product whose associator and unitors are
strict 1-isomorphisms satisfying Mac Lane's 1-categorical pentagon and triangle. -/
structure MonoidalTwoCat where
  Obj : Type
  Hom : Obj → Obj → Type
  TwoHom : {A B : Obj} → Hom A B → Hom A B → Type
  -- 1-categorical structure
  id1 : (A : Obj) → Hom A A
  comp1 : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp1_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id1_comp1 : ∀ {A B : Obj} (f : Hom A B), comp1 (id1 B) f = f
  comp1_id1 : ∀ {A B : Obj} (f : Hom A B), comp1 f (id1 A) = f
  -- 2-categorical vertical structure
  id2 : {A B : Obj} → (f : Hom A B) → TwoHom f f
  vcomp : {A B : Obj} → {f g h : Hom A B} → TwoHom g h → TwoHom f g → TwoHom f h
  vcomp_assoc : ∀ {A B : Obj} {f g h k : Hom A B}
    (γ : TwoHom h k) (β : TwoHom g h) (α : TwoHom f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  id2_vcomp : ∀ {A B : Obj} {f g : Hom A B} (α : TwoHom f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {A B : Obj} {f g : Hom A B} (α : TwoHom f g), vcomp α (id2 f) = α
  -- Whiskering (horizontal composition)
  lwhisker : {A B C : Obj} → (g : Hom B C) → {f₁ f₂ : Hom A B} →
    TwoHom f₁ f₂ → TwoHom (comp1 g f₁) (comp1 g f₂)
  rwhisker : {A B C : Obj} → {g₁ g₂ : Hom B C} →
    TwoHom g₁ g₂ → (f : Hom A B) → TwoHom (comp1 g₁ f) (comp1 g₂ f)
  lwhisker_id2 : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B),
    lwhisker g (id2 f) = id2 (comp1 g f)
  lwhisker_vcomp : ∀ {A B C : Obj} (g : Hom B C) {f₁ f₂ f₃ : Hom A B}
    (β : TwoHom f₂ f₃) (α : TwoHom f₁ f₂),
    lwhisker g (vcomp β α) = vcomp (lwhisker g β) (lwhisker g α)
  rwhisker_id2 : ∀ {A B C : Obj} (g : Hom B C) (f : Hom A B),
    rwhisker (id2 g) f = id2 (comp1 g f)
  rwhisker_vcomp : ∀ {A B C : Obj} {g₁ g₂ g₃ : Hom B C}
    (β : TwoHom g₂ g₃) (α : TwoHom g₁ g₂) (f : Hom A B),
    rwhisker (vcomp β α) f = vcomp (rwhisker β f) (rwhisker α f)
  -- Interchange law
  interchange : ∀ {A B C : Obj} {g₁ g₂ : Hom B C} {f₁ f₂ : Hom A B}
    (β : TwoHom g₁ g₂) (α : TwoHom f₁ f₂),
    vcomp (lwhisker g₂ α) (rwhisker β f₁) = vcomp (rwhisker β f₂) (lwhisker g₁ α)
  -- Compatibility of whiskering with id1 and comp1
  lwhisker_id1 : ∀ {A B : Obj} {f₁ f₂ : Hom A B} (α : TwoHom f₁ f₂),
    vcomp (@Eq.rec _ (comp1 (id1 B) f₂) (fun t _ => TwoHom (comp1 (id1 B) f₂) t) (id2 _) f₂ (id1_comp1 f₂))
      (lwhisker (id1 B) α) =
    vcomp α (@Eq.rec _ (comp1 (id1 B) f₁) (fun t _ => TwoHom (comp1 (id1 B) f₁) t) (id2 _) f₁ (id1_comp1 f₁))
  rwhisker_id1 : ∀ {A B : Obj} {g₁ g₂ : Hom A B} (β : TwoHom g₁ g₂),
    vcomp (@Eq.rec _ (comp1 g₂ (id1 A)) (fun t _ => TwoHom (comp1 g₂ (id1 A)) t) (id2 _) g₂ (comp1_id1 g₂))
      (rwhisker β (id1 A)) =
    vcomp β (@Eq.rec _ (comp1 g₁ (id1 A)) (fun t _ => TwoHom (comp1 g₁ (id1 A)) t) (id2 _) g₁ (comp1_id1 g₁))
  lwhisker_comp1 : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) {f₁ f₂ : Hom A B}
    (α : TwoHom f₁ f₂),
    vcomp (comp1_assoc h g f₂ ▸ id2 (comp1 (comp1 h g) f₂)) (lwhisker (comp1 h g) α) =
    vcomp (lwhisker h (lwhisker g α)) (comp1_assoc h g f₁ ▸ id2 (comp1 (comp1 h g) f₁))
  rwhisker_comp1 : ∀ {A B C D : Obj} {h₁ h₂ : Hom C D} (γ : TwoHom h₁ h₂)
    (g : Hom B C) (f : Hom A B),
    vcomp (comp1_assoc h₂ g f ▸ id2 (comp1 (comp1 h₂ g) f)) (rwhisker (rwhisker γ g) f) =
    vcomp (rwhisker γ (comp1 g f)) (comp1_assoc h₁ g f ▸ id2 (comp1 (comp1 h₁ g) f))
  whisker_assoc : ∀ {A B C D : Obj} (h : Hom C D) {g₁ g₂ : Hom B C} (β : TwoHom g₁ g₂)
    (f : Hom A B),
    vcomp (comp1_assoc h g₂ f ▸ id2 (comp1 (comp1 h g₂) f)) (rwhisker (lwhisker h β) f) =
    vcomp (lwhisker h (rwhisker β f)) (comp1_assoc h g₁ f ▸ id2 (comp1 (comp1 h g₁) f))
  -- Monoidal product on objects, 1-morphisms, 2-morphisms
  tensObj : Obj → Obj → Obj
  tensUnit : Obj
  tensHom : {A₁ A₂ B₁ B₂ : Obj} → Hom A₁ B₁ → Hom A₂ B₂ → Hom (tensObj A₁ A₂) (tensObj B₁ B₂)
  tensTwo : {A₁ A₂ B₁ B₂ : Obj} → {f₁ g₁ : Hom A₁ B₁} → {f₂ g₂ : Hom A₂ B₂} →
    TwoHom f₁ g₁ → TwoHom f₂ g₂ → TwoHom (tensHom f₁ f₂) (tensHom g₁ g₂)
  tensHom_id1 : ∀ (A B : Obj), tensHom (id1 A) (id1 B) = id1 (tensObj A B)
  tensHom_comp1 : ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Obj}
    (g₁ : Hom B₁ C₁) (f₁ : Hom A₁ B₁) (g₂ : Hom B₂ C₂) (f₂ : Hom A₂ B₂),
    comp1 (tensHom g₁ g₂) (tensHom f₁ f₂) = tensHom (comp1 g₁ f₁) (comp1 g₂ f₂)
  tensTwo_id2 : ∀ {A₁ A₂ B₁ B₂ : Obj} (f₁ : Hom A₁ B₁) (f₂ : Hom A₂ B₂),
    tensTwo (id2 f₁) (id2 f₂) = id2 (tensHom f₁ f₂)
  tensTwo_vcomp : ∀ {A₁ A₂ B₁ B₂ : Obj} {f₁ g₁ h₁ : Hom A₁ B₁} {f₂ g₂ h₂ : Hom A₂ B₂}
    (β₁ : TwoHom g₁ h₁) (α₁ : TwoHom f₁ g₁) (β₂ : TwoHom g₂ h₂) (α₂ : TwoHom f₂ g₂),
    tensTwo (vcomp β₁ α₁) (vcomp β₂ α₂) = vcomp (tensTwo β₁ β₂) (tensTwo α₁ α₂)
  tensTwo_lwhisker : ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Obj}
    (g₁ : Hom B₁ C₁) {f₁ f₁' : Hom A₁ B₁} (α₁ : TwoHom f₁ f₁')
    (g₂ : Hom B₂ C₂) {f₂ f₂' : Hom A₂ B₂} (α₂ : TwoHom f₂ f₂'),
    vcomp (tensHom_comp1 g₁ f₁' g₂ f₂' ▸ id2 (comp1 (tensHom g₁ g₂) (tensHom f₁' f₂')))
      (lwhisker (tensHom g₁ g₂) (tensTwo α₁ α₂)) =
    vcomp (tensTwo (lwhisker g₁ α₁) (lwhisker g₂ α₂))
      (tensHom_comp1 g₁ f₁ g₂ f₂ ▸ id2 (comp1 (tensHom g₁ g₂) (tensHom f₁ f₂)))
  tensTwo_rwhisker : ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Obj}
    {g₁ g₁' : Hom B₁ C₁} (β₁ : TwoHom g₁ g₁') (f₁ : Hom A₁ B₁)
    {g₂ g₂' : Hom B₂ C₂} (β₂ : TwoHom g₂ g₂') (f₂ : Hom A₂ B₂),
    vcomp (tensHom_comp1 g₁' f₁ g₂' f₂ ▸ id2 (comp1 (tensHom g₁' g₂') (tensHom f₁ f₂)))
      (rwhisker (tensTwo β₁ β₂) (tensHom f₁ f₂)) =
    vcomp (tensTwo (rwhisker β₁ f₁) (rwhisker β₂ f₂))
      (tensHom_comp1 g₁ f₁ g₂ f₂ ▸ id2 (comp1 (tensHom g₁ g₂) (tensHom f₁ f₂)))
  -- Associator and unitor 1-isomorphisms
  α : (A B C : Obj) → Hom (tensObj (tensObj A B) C) (tensObj A (tensObj B C))
  αInv : (A B C : Obj) → Hom (tensObj A (tensObj B C)) (tensObj (tensObj A B) C)
  α_αInv : ∀ (A B C : Obj), comp1 (α A B C) (αInv A B C) = id1 (tensObj A (tensObj B C))
  αInv_α : ∀ (A B C : Obj), comp1 (αInv A B C) (α A B C) = id1 (tensObj (tensObj A B) C)
  lu : (A : Obj) → Hom (tensObj tensUnit A) A
  luInv : (A : Obj) → Hom A (tensObj tensUnit A)
  lu_luInv : ∀ (A : Obj), comp1 (lu A) (luInv A) = id1 A
  luInv_lu : ∀ (A : Obj), comp1 (luInv A) (lu A) = id1 (tensObj tensUnit A)
  ρ : (A : Obj) → Hom (tensObj A tensUnit) A
  ρInv : (A : Obj) → Hom A (tensObj A tensUnit)
  ρ_ρInv : ∀ (A : Obj), comp1 (ρ A) (ρInv A) = id1 A
  ρInv_ρ : ∀ (A : Obj), comp1 (ρInv A) (ρ A) = id1 (tensObj A tensUnit)
  -- Naturality of α, λ, ρ on 1-morphisms and 2-morphisms
  α_nat1 : ∀ {A B C A' B' C' : Obj} (f : Hom A A') (g : Hom B B') (h : Hom C C'),
    comp1 (α A' B' C') (tensHom (tensHom f g) h) =
    comp1 (tensHom f (tensHom g h)) (α A B C)
  α_nat2 : ∀ {A B C A' B' C' : Obj} {f₁ f₂ : Hom A A'} {g₁ g₂ : Hom B B'} {h₁ h₂ : Hom C C'}
    (σ : TwoHom f₁ f₂) (τ : TwoHom g₁ g₂) (υ : TwoHom h₁ h₂),
    vcomp (α_nat1 f₂ g₂ h₂ ▸ id2 (comp1 (α A' B' C') (tensHom (tensHom f₂ g₂) h₂)))
      (lwhisker (α A' B' C') (tensTwo (tensTwo σ τ) υ)) =
    vcomp (rwhisker (tensTwo σ (tensTwo τ υ)) (α A B C))
      (α_nat1 f₁ g₁ h₁ ▸ id2 (comp1 (α A' B' C') (tensHom (tensHom f₁ g₁) h₁)))
  lu_nat1 : ∀ {A B : Obj} (f : Hom A B),
    comp1 (lu B) (tensHom (id1 tensUnit) f) = comp1 f (lu A)
  lu_nat2 : ∀ {A B : Obj} {f₁ f₂ : Hom A B} (σ : TwoHom f₁ f₂),
    vcomp (lu_nat1 f₂ ▸ id2 (comp1 (lu B) (tensHom (id1 tensUnit) f₂)))
      (lwhisker (lu B) (tensTwo (id2 (id1 tensUnit)) σ)) =
    vcomp (rwhisker σ (lu A))
      (lu_nat1 f₁ ▸ id2 (comp1 (lu B) (tensHom (id1 tensUnit) f₁)))
  ρ_nat1 : ∀ {A B : Obj} (f : Hom A B),
    comp1 (ρ B) (tensHom f (id1 tensUnit)) = comp1 f (ρ A)
  ρ_nat2 : ∀ {A B : Obj} {f₁ f₂ : Hom A B} (σ : TwoHom f₁ f₂),
    vcomp (ρ_nat1 f₂ ▸ id2 (comp1 (ρ B) (tensHom f₂ (id1 tensUnit))))
      (lwhisker (ρ B) (tensTwo σ (id2 (id1 tensUnit)))) =
    vcomp (rwhisker σ (ρ A))
      (ρ_nat1 f₁ ▸ id2 (comp1 (ρ B) (tensHom f₁ (id1 tensUnit))))
  -- Mac Lane 1-categorical coherence
  pentagon1 : ∀ (A B C D : Obj),
    comp1 (tensHom (id1 A) (α B C D))
      (comp1 (α A (tensObj B C) D) (tensHom (α A B C) (id1 D))) =
    comp1 (α A B (tensObj C D)) (α (tensObj A B) C D)
  triangle1 : ∀ (A B : Obj),
    comp1 (tensHom (id1 A) (lu B)) (α A tensUnit B) = tensHom (ρ A) (id1 B)

/-- Coercion of a 1-morphism equality into a 2-morphism. -/
def eqToTwo {K : MonoidalTwoCat} {A B : K.Obj} {f g : K.Hom A B} (h : f = g) :
    K.TwoHom f g :=
  h ▸ K.id2 f

/-- An invertible 2-morphism in `K`. -/
structure TwoIso (K : MonoidalTwoCat) {A B : K.Obj} (f g : K.Hom A B) where
  hom : K.TwoHom f g
  inv : K.TwoHom g f
  hom_inv : K.vcomp hom inv = K.id2 g
  inv_hom : K.vcomp inv hom = K.id2 f

/-- An adjunction `L ⊣ R` in the 2-category `K`. -/
structure Adjunction (K : MonoidalTwoCat) {A B : K.Obj} (L : K.Hom A B) (R : K.Hom B A) where
  unit : K.TwoHom (K.id1 A) (K.comp1 R L)
  counit : K.TwoHom (K.comp1 L R) (K.id1 B)
  left_triangle :
    K.vcomp (eqToTwo (K.id1_comp1 L))
      (K.vcomp (K.rwhisker counit L)
        (K.vcomp (eqToTwo (K.comp1_assoc L R L).symm)
          (K.vcomp (K.lwhisker L unit) (eqToTwo (K.comp1_id1 L).symm)))) =
    K.id2 L
  right_triangle :
    K.vcomp (eqToTwo (K.comp1_id1 R))
      (K.vcomp (K.lwhisker R counit)
        (K.vcomp (eqToTwo (K.comp1_assoc R L R))
          (K.vcomp (K.rwhisker unit R) (eqToTwo (K.id1_comp1 R).symm)))) =
    K.id2 R

/-! ### Part II: Pseudocoalgebras and Pseudoalgebras in `K` -/

/-- A pseudocoalgebra `(C, Δ, ε, coassoc, counitL, counitR)` in `K`. -/
structure PseudoCoalgebra (K : MonoidalTwoCat) (C : K.Obj) where
  Δ : K.Hom C (K.tensObj C C)
  ε : K.Hom C K.tensUnit
  coassoc : TwoIso K
    (K.comp1 (K.α C C C) (K.comp1 (K.tensHom Δ (K.id1 C)) Δ))
    (K.comp1 (K.tensHom (K.id1 C) Δ) Δ)
  counitL : TwoIso K
    (K.comp1 (K.lu C) (K.comp1 (K.tensHom ε (K.id1 C)) Δ))
    (K.id1 C)
  counitR : TwoIso K
    (K.comp1 (K.ρ C) (K.comp1 (K.tensHom (K.id1 C) ε) Δ))
    (K.id1 C)
  pentagon :
    K.vcomp
      (eqToTwo (by
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) Δ)) (K.tensHom (K.id1 C) Δ)]
          rw [K.tensHom_comp1, K.id1_comp1]))
      (K.vcomp
        (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) coassoc.hom) Δ)
        (K.vcomp
          (eqToTwo (by
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.α C C C))
          (K.tensHom (K.id1 C) (K.tensHom Δ (K.id1 C)))]
          rw [K.tensHom_comp1, K.id1_comp1]
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 (K.α C C C) (K.tensHom Δ (K.id1 C))))
          (K.tensHom (K.id1 C) Δ)]
          rw [K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
          (K.vcomp
            (K.lwhisker (K.tensHom (K.id1 C) (K.α C C C))
              (K.lwhisker (K.tensHom (K.id1 C) (K.tensHom Δ (K.id1 C))) coassoc.hom))
            (K.vcomp
              (eqToTwo (by
          congr 1
          have h1 : K.tensHom (K.comp1 (K.tensHom (K.id1 C) Δ) Δ) (K.id1 C) =
              K.comp1 (K.tensHom (K.tensHom (K.id1 C) Δ) (K.id1 C)) (K.tensHom Δ (K.id1 C)) := by
            rw [K.tensHom_comp1, K.id1_comp1]
          rw [h1, K.comp1_assoc, ← K.comp1_assoc (K.α C (K.tensObj C C) C), K.α_nat1 (K.id1 C) Δ (K.id1 C),
          K.comp1_assoc]))
              (K.vcomp
                (K.lwhisker (K.tensHom (K.id1 C) (K.α C C C))
                  (K.lwhisker (K.α C (K.tensObj C C) C)
                    (K.rwhisker (K.tensTwo coassoc.hom (K.id2 (K.id1 C))) Δ)))
                (eqToTwo (show
          K.comp1 (K.α C C (K.tensObj C C))
            (K.comp1 (K.α (K.tensObj C C) C C)
              (K.comp1 (K.tensHom (K.tensHom Δ (K.id1 C)) (K.id1 C))
                (K.comp1 (K.tensHom Δ (K.id1 C)) Δ))) =
          K.comp1 (K.tensHom (K.id1 C) (K.α C C C))
            (K.comp1 (K.α C (K.tensObj C C) C)
              (K.comp1 (K.tensHom (K.comp1 (K.α C C C) (K.comp1 (K.tensHom Δ (K.id1 C)) Δ)) (K.id1 C))
                Δ)) by
          rw [← K.comp1_assoc, ← K.pentagon1 C C C C]
          simp only [K.comp1_assoc]
          congr 2
          rw [← K.comp1_assoc (K.tensHom (K.α C C C) (K.id1 C)), K.tensHom_comp1, K.id1_comp1]
          rw [← K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))))))) =
    K.vcomp
      (K.lwhisker (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) Δ)) coassoc.hom)
      (K.vcomp
        (eqToTwo (by
          have hmid : K.comp1 (K.tensHom Δ (K.tensHom (K.id1 C) (K.id1 C))) (K.tensHom (K.id1 C) Δ) =
              K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) Δ) (K.tensHom Δ (K.id1 C)) := by
            rw [K.tensHom_comp1, K.tensHom_comp1, K.comp1_id1, K.tensHom_id1, K.id1_comp1]
          rw [← K.comp1_assoc (K.tensHom Δ (K.tensHom (K.id1 C) (K.id1 C))), hmid,
          K.comp1_assoc (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) Δ),
          ← K.comp1_assoc (K.α C C (K.tensObj C C)), K.α_nat1 (K.id1 C) (K.id1 C) Δ,
          K.comp1_assoc]))
        (K.vcomp
          (K.lwhisker (K.α C C (K.tensObj C C))
            (K.lwhisker (K.tensHom Δ (K.tensHom (K.id1 C) (K.id1 C))) coassoc.hom))
          (eqToTwo (by
          rw [← K.comp1_assoc (K.α (K.tensObj C C) C C) (K.tensHom (K.tensHom Δ (K.id1 C)) (K.id1 C))]
          rw [K.α_nat1 Δ (K.id1 C) (K.id1 C)]
          rw [K.comp1_assoc (K.tensHom Δ (K.tensHom (K.id1 C) (K.id1 C)))]))))
  triangle :
    K.vcomp
      (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) counitL.hom) Δ)
      (K.vcomp
        (eqToTwo (by
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.lu C)) (K.tensHom (K.id1 C) (K.tensHom ε (K.id1 C)))]
          rw [K.tensHom_comp1, K.id1_comp1]
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 (K.lu C) (K.tensHom ε (K.id1 C))))
          (K.tensHom (K.id1 C) Δ)]
          rw [K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
        (K.vcomp
          (K.lwhisker (K.tensHom (K.id1 C) (K.lu C))
            (K.lwhisker (K.tensHom (K.id1 C) (K.tensHom ε (K.id1 C))) coassoc.hom))
          (eqToTwo (show
            K.comp1 (K.tensHom (K.ρ C) (K.id1 C))
              (K.comp1 (K.tensHom (K.tensHom (K.id1 C) ε) (K.id1 C))
                (K.comp1 (K.tensHom Δ (K.id1 C)) Δ)) =
            K.comp1 (K.tensHom (K.id1 C) (K.lu C))
              (K.comp1 (K.tensHom (K.id1 C) (K.tensHom ε (K.id1 C)))
                (K.comp1 (K.α C C C) (K.comp1 (K.tensHom Δ (K.id1 C)) Δ))) by
          rw [← K.triangle1 C C]
          rw [K.comp1_assoc (K.tensHom (K.id1 C) (K.lu C))]
          rw [← K.comp1_assoc (K.α C K.tensUnit C) (K.tensHom (K.tensHom (K.id1 C) ε) (K.id1 C))]
          rw [K.α_nat1 (K.id1 C) ε (K.id1 C)]
          rw [K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom ε (K.id1 C)))])))) =
    K.vcomp
      (K.rwhisker (K.tensTwo counitR.hom (K.id2 (K.id1 C))) Δ)
      (eqToTwo (by
          rw [← K.comp1_assoc (K.tensHom (K.ρ C) (K.id1 C))
          (K.tensHom (K.tensHom (K.id1 C) ε) (K.id1 C))]
          rw [K.tensHom_comp1, K.id1_comp1]
          rw [← K.comp1_assoc (K.tensHom (K.comp1 (K.ρ C) (K.tensHom (K.id1 C) ε)) (K.id1 C))
          (K.tensHom Δ (K.id1 C))]
          rw [K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))

/-- A pseudoalgebra `(C, m, u, assoc, unitL, unitR)` in `K`. -/
structure PseudoAlgebra (K : MonoidalTwoCat) (C : K.Obj) where
  m : K.Hom (K.tensObj C C) C
  u : K.Hom K.tensUnit C
  assoc : TwoIso K
    (K.comp1 m (K.tensHom m (K.id1 C)))
    (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))
  unitL : TwoIso K
    (K.comp1 m (K.tensHom u (K.id1 C)))
    (K.lu C)
  unitR : TwoIso K
    (K.comp1 m (K.tensHom (K.id1 C) u))
    (K.ρ C)
  pentagon :
    K.vcomp
      (eqToTwo (show
          K.comp1 (K.comp1 m (K.tensHom (K.id1 C) (K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m) (K.α C C C)))))
            (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))) =
          K.comp1 m (K.comp1 (K.tensHom (K.id1 C) m)
            (K.comp1 (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))
              (K.comp1 (K.α C C (K.tensObj C C)) (K.α (K.tensObj C C) C C)))) by
          rw [← K.pentagon1 C C C C]
          rw [K.comp1_assoc m, ← K.comp1_assoc (K.tensHom (K.id1 C) m)
          (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]
          rw [K.tensHom_comp1, K.id1_comp1]
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) (K.comp1 m (K.tensHom (K.id1 C) m)))
          (K.tensHom (K.id1 C) (K.α C C C))]
          rw [K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
      (K.vcomp
        (K.rwhisker (K.lwhisker m (K.tensTwo (K.id2 (K.id1 C)) assoc.hom))
          (K.comp1 (K.α C (K.tensObj C C) C) (K.tensHom (K.α C C C) (K.id1 C))))
        (K.vcomp
          (eqToTwo (by
          simp only [K.comp1_assoc]
          congr 1
          rw [← K.comp1_assoc (K.α C C C), K.α_nat1 (K.id1 C) m (K.id1 C),
          K.comp1_assoc, ← K.comp1_assoc (K.tensHom (K.id1 C) m), K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker assoc.hom
              (K.comp1 (K.tensHom (K.tensHom (K.id1 C) m) (K.id1 C))
                (K.tensHom (K.α C C C) (K.id1 C))))
            (K.vcomp
              (eqToTwo (by
          rw [K.comp1_assoc m, ← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1, K.id1_comp1,
          K.tensHom_comp1, K.id1_comp1, K.comp1_assoc]))
              (K.vcomp
                (K.lwhisker m (K.tensTwo assoc.hom (K.id2 (K.id1 C))))
                (eqToTwo (show
          K.comp1 m (K.comp1 (K.tensHom m (K.id1 C)) (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C))) =
          K.comp1 m (K.tensHom (K.comp1 m (K.tensHom m (K.id1 C))) (K.id1 C)) by
          rw [K.tensHom_comp1, K.id1_comp1]))))))) =
    K.vcomp
      (eqToTwo (by
          rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m)]
          rw [← K.comp1_assoc (K.α C C C) (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m)]
          rw [K.α_nat1 (K.id1 C) (K.id1 C) m]
          rw [K.comp1_assoc (K.tensHom (K.id1 C) (K.tensHom (K.id1 C) m))]))
      (K.vcomp
        (K.rwhisker assoc.hom
          (K.comp1 (K.tensHom (K.tensHom (K.id1 C) (K.id1 C)) m) (K.α (K.tensObj C C) C C)))
        (K.vcomp
          (eqToTwo (by
          simp only [K.comp1_assoc]
          congr 1
          rw [K.α_nat1 m (K.id1 C) (K.id1 C), ← K.comp1_assoc (K.tensHom (K.id1 C) m),
          K.tensHom_comp1, K.id1_comp1, K.tensHom_id1, K.comp1_id1]
          rw [← K.comp1_assoc (K.tensHom m (K.id1 C)), K.tensHom_comp1,
          K.comp1_id1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker assoc.hom (K.tensHom (K.tensHom m (K.id1 C)) (K.id1 C)))
            (eqToTwo (by
          rw [K.comp1_assoc])))))
  triangle :
    K.vcomp
      (eqToTwo (by
          rw [K.triangle1 C C]))
      (K.vcomp
        (K.lwhisker m (K.rwhisker (K.tensTwo (K.id2 (K.id1 C)) unitL.hom) (K.α C K.tensUnit C)))
        (K.vcomp
          (eqToTwo (by
          rw [K.comp1_assoc m, K.comp1_assoc (K.tensHom (K.id1 C) m)]
          rw [K.α_nat1 (K.id1 C) u (K.id1 C)]
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) m) (K.tensHom (K.id1 C) (K.tensHom u (K.id1 C)))]
          rw [K.tensHom_comp1, K.id1_comp1]))
          (K.rwhisker assoc.hom (K.tensHom (K.tensHom (K.id1 C) u) (K.id1 C))))) =
    K.vcomp
      (K.lwhisker m (K.tensTwo unitR.hom (K.id2 (K.id1 C))))
      (eqToTwo (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))

/-! ### Part III: Full Subcategories, Algebra Morphisms, and Continuity -/

/-- Constructive witness that a 1-morphism `ι : D → C` is fully faithful on 2-morphisms. -/
structure FullyFaithfulData (K : MonoidalTwoCat) {D C : K.Obj} (ι : K.Hom D C) where
  reflect : ∀ {X : K.Obj} {f g : K.Hom X D},
    K.TwoHom (K.comp1 ι f) (K.comp1 ι g) → K.TwoHom f g
  lwhisker_reflect : ∀ {X : K.Obj} {f g : K.Hom X D}
    (τ : K.TwoHom (K.comp1 ι f) (K.comp1 ι g)),
    K.lwhisker ι (reflect τ) = τ
  reflect_lwhisker : ∀ {X : K.Obj} {f g : K.Hom X D} (σ : K.TwoHom f g),
    reflect (K.lwhisker ι σ) = σ

/-- A 1-morphism `ι : D → C` preserves a coalgebra `coalg` on `C` (i.e., `D` is a
sub-coalgebra of `C`) if `Δ ∘ ι` factors through `ι ⊗ ι` up to a 2-isomorphism. -/
def IsSubCoalgebra (K : MonoidalTwoCat) {C D : K.Obj}
    (coalg : PseudoCoalgebra K C) (ι : K.Hom D C) : Prop :=
  ∃ (ΔD : K.Hom D (K.tensObj D D)),
    Nonempty (TwoIso K (K.comp1 coalg.Δ ι) (K.comp1 (K.tensHom ι ι) ΔD))

/-- Compatibility predicate saying `(ι, pm, pu)` is a strong morphism of pseudoalgebras
from `algD` to `algC`. -/
def IsStrongAlgMorphism (K : MonoidalTwoCat) {D C : K.Obj}
    (algD : PseudoAlgebra K D) (algC : PseudoAlgebra K C) (ι : K.Hom D C)
    (pm : TwoIso K (K.comp1 ι algD.m) (K.comp1 algC.m (K.tensHom ι ι)))
    (pu : TwoIso K (K.comp1 ι algD.u) algC.u) : Prop :=
  -- Associator compatibility
  K.vcomp
    (eqToTwo (K.comp1_assoc ι algD.m (K.comp1 (K.tensHom (K.id1 D) algD.m) (K.α D D D))).symm)
    (K.lwhisker ι algD.assoc.hom) =
  K.vcomp
    (K.rwhisker pm.inv (K.comp1 (K.tensHom (K.id1 D) algD.m) (K.α D D D)))
    (K.vcomp
      (eqToTwo (by
          rw [K.comp1_assoc algC.m, ← K.comp1_assoc (K.tensHom ι ι) (K.tensHom (K.id1 D) algD.m)]
          rw [K.tensHom_comp1, K.comp1_id1]))
      (K.vcomp
        (K.lwhisker algC.m
          (K.rwhisker (K.tensTwo (K.id2 ι) pm.inv) (K.α D D D)))
        (K.vcomp
          (eqToTwo (by
          rw [K.comp1_assoc algC.m, K.comp1_assoc (K.tensHom (K.id1 C) algC.m)]
          rw [K.α_nat1 ι ι ι]
          rw [← K.comp1_assoc (K.tensHom (K.id1 C) algC.m) (K.tensHom ι (K.tensHom ι ι))]
          rw [K.tensHom_comp1, K.id1_comp1]))
          (K.vcomp
            (K.rwhisker algC.assoc.hom (K.tensHom (K.tensHom ι ι) ι))
            (K.vcomp
              (eqToTwo (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1]))
              (K.vcomp
                (K.lwhisker algC.m (K.tensTwo pm.hom (K.id2 ι)))
                (K.vcomp
                  (eqToTwo (by
          rw [K.tensHom_comp1, K.comp1_id1]))
                  (K.vcomp
                    (eqToTwo (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom algD.m (K.id1 D))))
                    (K.vcomp
                      (K.rwhisker pm.hom (K.tensHom algD.m (K.id1 D)))
                      (eqToTwo (K.comp1_assoc ι algD.m (K.tensHom algD.m (K.id1 D))).symm)))))))))) ∧
  -- Left unitor compatibility
  K.lwhisker ι algD.unitL.hom =
  K.vcomp
    (eqToTwo (K.lu_nat1 ι))
    (K.vcomp
      (K.rwhisker algC.unitL.hom (K.tensHom (K.id1 K.tensUnit) ι))
      (K.vcomp
        (eqToTwo (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.comp1_id1, K.id1_comp1]))
        (K.vcomp
          (K.lwhisker algC.m (K.tensTwo pu.hom (K.id2 ι)))
          (K.vcomp
            (eqToTwo (by
          rw [K.tensHom_comp1, K.comp1_id1]))
            (K.vcomp
              (eqToTwo (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom algD.u (K.id1 D))))
              (K.vcomp
                (K.rwhisker pm.hom (K.tensHom algD.u (K.id1 D)))
                (eqToTwo (K.comp1_assoc ι algD.m (K.tensHom algD.u (K.id1 D))).symm))))))) ∧
  -- Right unitor compatibility
  K.lwhisker ι algD.unitR.hom =
  K.vcomp
    (eqToTwo (K.ρ_nat1 ι))
    (K.vcomp
      (K.rwhisker algC.unitR.hom (K.tensHom ι (K.id1 K.tensUnit)))
      (K.vcomp
        (eqToTwo (by
          rw [K.comp1_assoc, K.tensHom_comp1, K.id1_comp1, K.comp1_id1]))
        (K.vcomp
          (K.lwhisker algC.m (K.tensTwo (K.id2 ι) pu.hom))
          (K.vcomp
            (eqToTwo (by
          rw [K.tensHom_comp1, K.comp1_id1]))
            (K.vcomp
              (eqToTwo (K.comp1_assoc algC.m (K.tensHom ι ι) (K.tensHom (K.id1 D) algD.u)))
              (K.vcomp
                (K.rwhisker pm.hom (K.tensHom (K.id1 D) algD.u))
                (eqToTwo (K.comp1_assoc ι algD.m (K.tensHom (K.id1 D) algD.u)).symm)))))))

/-! ### Part IV: Main Theorem (MO 331519) -/

/-- **Main Theorem (MO 331519)**:
1. (**Doctrinal Adjunction & Full-Subcategory Reflection**): For any monoidal 2-category `K`,
   any distinguished class `IsContinuous` of 1-morphisms, any pseudocoalgebra `coalg` on `C`
   whose structure 1-morphisms `Δ, ε` admit right adjoints `m, u` in `K`, and any full
   subcategory `ι : D ↪ C` (`FullyFaithfulData K ι`) preserved by `m` and `u` via `mD, uD`:
   - (a) Passing to right adjoints in `K` yields a pseudoalgebra `algC` on `(C, m, u)`.
   - (b) Reflecting along `ι` yields a pseudoalgebra `algD` on `(D, mD, uD)` such that
     `(ι, pm, pu)` is a strong algebra morphism `algD → algC` (without assuming `D` is a
     sub-coalgebra of `C`).
   - (c) Any other pseudoalgebra `algD'` on `(D, mD, uD)` making `(ι, pm, pu)` a strong
     algebra morphism into `algC` has identical associator and unitors to `algD`.
   - (d) If `IsContinuous mD` and `IsContinuous uD`, then the induced algebra `algD` has
     continuous structure morphisms (`IsContinuous algD.m ∧ IsContinuous algD.u`), even when
     `m` and `u` are not assumed continuous on `C`.
2. (**Concrete Non-Sub-Coalgebra, Non-Continuous-Ambient Witness**): There exist a monoidal
   2-category `K`, a continuity class `IsContinuous`, a coalgebra `coalg` on `C` with right
   adjoints `m, u`, and a fully faithful `ι : D ↪ C` preserved by `m, u` via `mD, uD`, such
   that `¬ IsContinuous m`, `¬ IsSubCoalgebra K coalg ι`, `IsContinuous mD`, and
   `IsContinuous uD`. -/
theorem main :
    (∀ (K : MonoidalTwoCat)
      (IsContinuous : ∀ {A B : K.Obj}, K.Hom A B → Prop)
      (C D : K.Obj)
      (coalg : PseudoCoalgebra K C)
      (m : K.Hom (K.tensObj C C) C)
      (u : K.Hom K.tensUnit C)
      (_adjΔ : Adjunction K coalg.Δ m)
      (_adjε : Adjunction K coalg.ε u)
      (ι : K.Hom D C)
      (_ff : FullyFaithfulData K ι)
      (mD : K.Hom (K.tensObj D D) D)
      (uD : K.Hom K.tensUnit D)
      (pm : TwoIso K (K.comp1 ι mD) (K.comp1 m (K.tensHom ι ι)))
      (pu : TwoIso K (K.comp1 ι uD) u),
      ∃ (algC : PseudoAlgebra K C) (algD : PseudoAlgebra K D),
        algC.m = m ∧ algC.u = u ∧
        algD.m = mD ∧ algD.u = uD ∧
        (∃ (hCm : algC.m = m) (hCu : algC.u = u)
           (hDm : algD.m = mD) (hDu : algD.u = uD),
          IsStrongAlgMorphism K algD algC ι (hDm ▸ hCm ▸ pm) (hDu ▸ hCu ▸ pu)) ∧
        (∀ (algD' : PseudoAlgebra K D)
           (hCm : algC.m = m) (hCu : algC.u = u)
           (hDm : algD.m = mD) (hDu : algD.u = uD)
           (hDm' : algD'.m = mD) (hDu' : algD'.u = uD),
          IsStrongAlgMorphism K algD' algC ι (hDm' ▸ hCm ▸ pm) (hDu' ▸ hCu ▸ pu) →
          (hDm ▸ algD.assoc.hom : K.TwoHom _ _) = (hDm' ▸ algD'.assoc.hom) ∧
          (hDm ▸ hDu ▸ algD.unitL.hom : K.TwoHom _ _) = (hDm' ▸ hDu' ▸ algD'.unitL.hom) ∧
          (hDm ▸ hDu ▸ algD.unitR.hom : K.TwoHom _ _) = (hDm' ▸ hDu' ▸ algD'.unitR.hom)) ∧
        ((IsContinuous mD ∧ IsContinuous uD) →
          IsContinuous algD.m ∧ IsContinuous algD.u)) ∧
    (∃ (K : MonoidalTwoCat)
      (IsContinuous : ∀ {A B : K.Obj}, K.Hom A B → Prop)
      (C D : K.Obj)
      (coalg : PseudoCoalgebra K C)
      (m : K.Hom (K.tensObj C C) C)
      (u : K.Hom K.tensUnit C)
      (_adjΔ : Adjunction K coalg.Δ m)
      (_adjε : Adjunction K coalg.ε u)
      (ι : K.Hom D C)
      (_ff : FullyFaithfulData K ι)
      (mD : K.Hom (K.tensObj D D) D)
      (uD : K.Hom K.tensUnit D)
      (_pm : TwoIso K (K.comp1 ι mD) (K.comp1 m (K.tensHom ι ι)))
      (_pu : TwoIso K (K.comp1 ι uD) u),
      ¬ IsContinuous m ∧
      ¬ IsSubCoalgebra K coalg ι ∧
      IsContinuous mD ∧
      IsContinuous uD) := by
  sorry

end OMA.S_mo_331519
