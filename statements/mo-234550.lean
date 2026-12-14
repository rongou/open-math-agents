import Mathlib.Logic.Basic

/-!
# MathOverflow 234550: Quasi-Coherator on Arbitrary Schemes, Ringed Sites, and Fibred Categories

This file formalizes the complete categorical and site-theoretic resolution of MathOverflow 234550:

1. **Existence & Uniqueness of the Quasi-Coherator on Arbitrary Schemes and Ringed Sites**:
   By Gabber's theorem, the category `QCoh(O_X)` of quasi-coherent modules on *any* scheme `X`
   (without quasi-compactness or semi-separatedness hypotheses) — and more generally on any ringed
   site whose quasi-coherent modules form a cocomplete, co-well-powered category with a small
   generating set — is closed under all small colimits in `Mod(O_X)`. We formalize the exact
   dual Special Adjoint Functor Theorem (wide-pushout construction of the right adjoint `Q` to
   any colimit-preserving functor `ι : QCat → MCat`):
   - `Q` exists as a right adjoint to `ι` (`Adjunction ι Q`);
   - any two right adjoints to `ι` are naturally isomorphic;
   - when `ι` is fully faithful (as for `QCoh(O) ↪ Mod(O)`), the unit `Id → Q ∘ ι` is a
     natural isomorphism (coreflection property).

2. **Comparison of Quasi-Coherators Across Morphisms of Ringed Sites (`X_et → X_Zar`)**:
   Given two inclusions `ι₁ : Q₁ → M₁`, `ι₂ : Q₂ → M₂` with quasi-coherators `Q₁, Q₂`, and an
   adjoint pair `f* ⊣ f_* : M₁ ⇄ M₂` restricting to `f*_qc : Q₁ → Q₂` (`f* ∘ ι₁ ≅ ι₂ ∘ f*_qc`):
   - if `f*_qc` has a right adjoint `f_{*,qc}`, then `Q₁ ∘ f_* ≅ f_{*,qc} ∘ Q₂` naturally;
   - if `f*_qc` is an equivalence of categories (as for `π* : QCoh(X_Zar) ≃ QCoh(X_et)` by
     étale descent), then `Q₂ ≅ f*_qc ∘ Q₁ ∘ f_*` naturally.

3. **Inherited Site Structure & Ringed Site Morphism on a Fibred Category `p : χ → C`**:
   Given a Grothendieck site `S` on `C` and a fibred category `p : χ → C` with a structure presheaf
   of rings `O` on `C`, the inherited covering families on `χ` (families of Cartesian morphisms
   whose `p`-images form a cover in `S`) form a Grothendieck site `S_χ` on `χ` for which `p` is
   both continuous and cocontinuous, and `O_χ := p⁻¹ O` is a structure presheaf of rings on `χ`,
   so Parts 1 and 2 apply directly to `(χ, O_χ)` (including gerbes on `X_et`).
-/

namespace OMA.S_mo_234550

universe u

/-! ### 1. Categories, Functors, Natural Isomorphisms, and Adjunctions -/

/-- A locally small category in universe `u`. -/
structure CatObj : Type (u + 1) where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism between two objects in a category. -/
structure IsoObj (C : CatObj.{u}) (X Y : C.Obj) : Type u where
  toHom : C.Hom X Y
  invHom : C.Hom Y X
  inv_to : C.comp invHom toHom = C.id X
  to_inv : C.comp toHom invHom = C.id Y

/-- Epimorphism predicate in a category. -/
def IsEpi (C : CatObj.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (u v : C.Hom Y Z), C.comp u f = C.comp v f → u = v

/-- A functor between categories. -/
structure FunctorObj (C D : CatObj.{u}) : Type u where
  mapObj : C.Obj → D.Obj
  mapHom : ∀ {X Y}, C.Hom X Y → D.Hom (mapObj X) (mapObj Y)
  map_id : ∀ X, mapHom (C.id X) = D.id (mapObj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    mapHom (C.comp g f) = D.comp (mapHom g) (mapHom f)

/-- Identity functor. -/
def idFunctor (C : CatObj.{u}) : FunctorObj C C where
  mapObj X := X
  mapHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors `G ∘ F`. -/
def compFunctor {C D E : CatObj.{u}} (G : FunctorObj D E) (F : FunctorObj C D) :
    FunctorObj C E where
  mapObj X := G.mapObj (F.mapObj X)
  mapHom f := G.mapHom (F.mapHom f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism between two parallel functors `F, G : C → D`. -/
structure NatIso {C D : CatObj.{u}} (F G : FunctorObj C D) : Type u where
  app : ∀ X, IsoObj D (F.mapObj X) (G.mapObj X)
  natural : ∀ {X Y} (f : C.Hom X Y),
    D.comp (app Y).toHom (F.mapHom f) = D.comp (G.mapHom f) (app X).toHom

/-- Full and faithful functor predicate. -/
def IsFullFaithful {C D : CatObj.{u}} (F : FunctorObj C D) : Prop :=
  ∀ {X Y} (g : D.Hom (F.mapObj X) (F.mapObj Y)),
    ∃ f : C.Hom X Y, F.mapHom f = g ∧ ∀ f', F.mapHom f' = g → f' = f

/-- An adjunction `L ⊣ R` given by natural hom-set bijections. -/
structure Adjunction {C D : CatObj.{u}} (L : FunctorObj C D) (R : FunctorObj D C) : Type u where
  homEquiv : ∀ {A : C.Obj} {X : D.Obj}, D.Hom (L.mapObj A) X → C.Hom A (R.mapObj X)
  homEquivInv : ∀ {A : C.Obj} {X : D.Obj}, C.Hom A (R.mapObj X) → D.Hom (L.mapObj A) X
  left_inv : ∀ {A : C.Obj} {X : D.Obj} (f : D.Hom (L.mapObj A) X),
    homEquivInv (homEquiv f) = f
  right_inv : ∀ {A : C.Obj} {X : D.Obj} (g : C.Hom A (R.mapObj X)),
    homEquiv (homEquivInv g) = g
  nat_left : ∀ {A B : C.Obj} {X : D.Obj} (h : C.Hom A B) (f : D.Hom (L.mapObj B) X),
    homEquiv (D.comp f (L.mapHom h)) = C.comp (homEquiv f) h
  nat_right : ∀ {A : C.Obj} {X Y : D.Obj} (k : D.Hom X Y) (f : D.Hom (L.mapObj A) X),
    homEquiv (D.comp k f) = C.comp (R.mapHom k) (homEquiv f)

/-- An equivalence of categories `F : C ≃ D` given by a quasi-inverse `G` and natural isos. -/
structure CatEquiv (C D : CatObj.{u}) : Type u where
  fwd : FunctorObj C D
  bwd : FunctorObj D C
  unitIso : NatIso (idFunctor C) (compFunctor bwd fwd)
  counitIso : NatIso (compFunctor fwd bwd) (idFunctor D)

/-! ### 2. Small Colimits, Generating Sets, and Co-Well-Poweredness -/

/-- A small coproduct of a family `F : I → C.Obj` in `C`. -/
structure CoprodCocone (C : CatObj.{u}) {I : Type u} (F : I → C.Obj) : Type u where
  obj : C.Obj
  inl : ∀ i, C.Hom (F i) obj
  desc : ∀ {Z : C.Obj}, (∀ i, C.Hom (F i) Z) → C.Hom obj Z
  fac : ∀ {Z : C.Obj} (h : ∀ i, C.Hom (F i) Z) (i : I), C.comp (desc h) (inl i) = h i
  uniq : ∀ {Z : C.Obj} (h : ∀ i, C.Hom (F i) Z) (m : C.Hom obj Z),
    (∀ i, C.comp m (inl i) = h i) → m = desc h

/-- A pushout of `f : X → Y` and `g : X → Z` in `C`. -/
structure PushoutCocone (C : CatObj.{u}) {X Y Z : C.Obj}
    (f : C.Hom X Y) (g : C.Hom X Z) : Type u where
  obj : C.Obj
  inl : C.Hom Y obj
  inr : C.Hom Z obj
  comm : C.comp inl f = C.comp inr g
  desc : ∀ {W : C.Obj} (u : C.Hom Y W) (v : C.Hom Z W),
    C.comp u f = C.comp v g → C.Hom obj W
  fac_l : ∀ {W : C.Obj} (u : C.Hom Y W) (v : C.Hom Z W) (h : C.comp u f = C.comp v g),
    C.comp (desc u v h) inl = u
  fac_r : ∀ {W : C.Obj} (u : C.Hom Y W) (v : C.Hom Z W) (h : C.comp u f = C.comp v g),
    C.comp (desc u v h) inr = v
  uniq : ∀ {W : C.Obj} (u : C.Hom Y W) (v : C.Hom Z W) (h : C.comp u f = C.comp v g)
    (m : C.Hom obj W), C.comp m inl = u → C.comp m inr = v → m = desc u v h

/-- A coequalizer of parallel morphisms `f, g : X ⇉ Y` in `C`. -/
structure CoeqCocone (C : CatObj.{u}) {X Y : C.Obj} (f g : C.Hom X Y) : Type u where
  obj : C.Obj
  pi : C.Hom Y obj
  comm : C.comp pi f = C.comp pi g
  desc : ∀ {W : C.Obj} (h : C.Hom Y W), C.comp h f = C.comp h g → C.Hom obj W
  fac : ∀ {W : C.Obj} (h : C.Hom Y W) (hc : C.comp h f = C.comp h g),
    C.comp (desc h hc) pi = h
  uniq : ∀ {W : C.Obj} (h : C.Hom Y W) (hc : C.comp h f = C.comp h g) (m : C.Hom obj W),
    C.comp m pi = h → m = desc h hc

/-- A wide pushout of a small family of morphisms `f : ∀ i : I, C.Hom P (B i)` out of `P`. -/
structure WidePushoutCocone (C : CatObj.{u}) {P : C.Obj} {I : Type u}
    (B : I → C.Obj) (f : ∀ i, C.Hom P (B i)) : Type u where
  obj : C.Obj
  base : C.Hom P obj
  inl : ∀ i, C.Hom (B i) obj
  comm : ∀ i, C.comp (inl i) (f i) = base
  desc : ∀ {W : C.Obj} (h₀ : C.Hom P W) (h : ∀ i, C.Hom (B i) W),
    (∀ i, C.comp (h i) (f i) = h₀) → C.Hom obj W
  fac_base : ∀ {W : C.Obj} (h₀ : C.Hom P W) (h : ∀ i, C.Hom (B i) W)
    (hc : ∀ i, C.comp (h i) (f i) = h₀), C.comp (desc h₀ h hc) base = h₀
  fac_inl : ∀ {W : C.Obj} (h₀ : C.Hom P W) (h : ∀ i, C.Hom (B i) W)
    (hc : ∀ i, C.comp (h i) (f i) = h₀) (i : I), C.comp (desc h₀ h hc) (inl i) = h i
  uniq : ∀ {W : C.Obj} (h₀ : C.Hom P W) (h : ∀ i, C.Hom (B i) W)
    (hc : ∀ i, C.comp (h i) (f i) = h₀) (m : C.Hom obj W),
    C.comp m base = h₀ → (∀ i, C.comp m (inl i) = h i) → m = desc h₀ h hc

/-- Small colimits needed for the wide-pushout quasi-coherator construction. -/
structure HasSmallColimits (C : CatObj.{u}) : Type (u + 1) where
  coprod : ∀ {I : Type u} (F : I → C.Obj), CoprodCocone C F
  pushout : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom X Z), PushoutCocone C f g
  coeq : ∀ {X Y : C.Obj} (f g : C.Hom X Y), CoeqCocone C f g
  widePushout : ∀ {P : C.Obj} {I : Type u} (B : I → C.Obj) (f : ∀ i, C.Hom P (B i)),
    WidePushoutCocone C B f

/-- Preservation of the chosen colimits by a functor `L : C → D`. -/
structure PreservesColimits {C D : CatObj.{u}} (L : FunctorObj C D)
    (HC : HasSmallColimits C) : Type (u + 1) where
  presCoprod : ∀ {I : Type u} (F : I → C.Obj) {Z : D.Obj}
    (h : ∀ i, D.Hom (L.mapObj (F i)) Z),
    { m : D.Hom (L.mapObj (HC.coprod F).obj) Z //
      (∀ i, D.comp m (L.mapHom ((HC.coprod F).inl i)) = h i) ∧
      ∀ m', (∀ i, D.comp m' (L.mapHom ((HC.coprod F).inl i)) = h i) → m' = m }
  presPushout : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom X Z) {W : D.Obj}
    (u : D.Hom (L.mapObj Y) W) (v : D.Hom (L.mapObj Z) W),
    D.comp u (L.mapHom f) = D.comp v (L.mapHom g) →
    { m : D.Hom (L.mapObj (HC.pushout f g).obj) W //
      D.comp m (L.mapHom (HC.pushout f g).inl) = u ∧
      D.comp m (L.mapHom (HC.pushout f g).inr) = v ∧
      ∀ m', D.comp m' (L.mapHom (HC.pushout f g).inl) = u →
        D.comp m' (L.mapHom (HC.pushout f g).inr) = v → m' = m }
  presCoeq : ∀ {X Y : C.Obj} (f g : C.Hom X Y) {W : D.Obj}
    (h : D.Hom (L.mapObj Y) W),
    D.comp h (L.mapHom f) = D.comp h (L.mapHom g) →
    { m : D.Hom (L.mapObj (HC.coeq f g).obj) W //
      D.comp m (L.mapHom (HC.coeq f g).pi) = h ∧
      ∀ m', D.comp m' (L.mapHom (HC.coeq f g).pi) = h → m' = m }
  presWidePushout : ∀ {P : C.Obj} {I : Type u} (B : I → C.Obj) (f : ∀ i, C.Hom P (B i))
    {W : D.Obj} (h₀ : D.Hom (L.mapObj P) W) (h : ∀ i, D.Hom (L.mapObj (B i)) W),
    (∀ i, D.comp (h i) (L.mapHom (f i)) = h₀) →
    { m : D.Hom (L.mapObj (HC.widePushout B f).obj) W //
      D.comp m (L.mapHom (HC.widePushout B f).base) = h₀ ∧
      (∀ i, D.comp m (L.mapHom ((HC.widePushout B f).inl i)) = h i) ∧
      ∀ m', D.comp m' (L.mapHom (HC.widePushout B f).base) = h₀ →
        (∀ i, D.comp m' (L.mapHom ((HC.widePushout B f).inl i)) = h i) → m' = m }

/-- A small generating set `{G_i}_{i ∈ I}` for `C`: for every object `A`, the canonical map
    `⊕_{(i, g : G_i → A)} G_i → A` is an epimorphism. -/
structure GeneratingSetData (C : CatObj.{u}) (HC : HasSmallColimits C) : Type (u + 1) where
  Idx : Type u
  gen : Idx → C.Obj
  canon_epi : ∀ A : C.Obj,
    IsEpi C ((HC.coprod (fun (p : Σ i : Idx, C.Hom (gen i) A) => gen p.1)).desc (fun p => p.2))

/-- Co-well-poweredness of `C`: every object `P` has a small family of representative quotients
    `quotMor P α : P ↠ quotObj P α` up to isomorphism. -/
structure CoWellPoweredData (C : CatObj.{u}) : Type (u + 1) where
  QuotIdx : C.Obj → Type u
  quotObj : ∀ P, QuotIdx P → C.Obj
  quotMor : ∀ P (α : QuotIdx P), C.Hom P (quotObj P α)
  quotMor_epi : ∀ P (α : QuotIdx P), IsEpi C (quotMor P α)
  pickQuot : ∀ {P B : C.Obj} (q : C.Hom P B), IsEpi C q →
    { r : Σ α : QuotIdx P, IsoObj C B (quotObj P α) //
      C.comp r.2.toHom q = quotMor P r.1 }

/-! ### 3. Grothendieck Sites, Ringed Sites, and Fibred Categories -/

/-- A covering family `{u_i : U_i → U}_{i ∈ I}` in a category `C`. -/
structure CoverFam (C : CatObj.{u}) (U : C.Obj) : Type (u + 1) where
  Idx : Type u
  dom : Idx → C.Obj
  mor : ∀ i, C.Hom (dom i) U

/-- A Grothendieck pretopology (site structure) on a category `C`. -/
structure GrothSite (C : CatObj.{u}) : Type (u + 1) where
  IsCover : ∀ {U : C.Obj}, CoverFam C U → Prop
  id_cover : ∀ U : C.Obj, IsCover ⟨PUnit, fun _ => U, fun _ => C.id U⟩
  pb_cover : ∀ {U V : C.Obj} (f : C.Hom V U) (𝒰 : CoverFam C U),
    IsCover 𝒰 →
    ∃ (𝒱 : CoverFam C V), IsCover 𝒱 ∧
      ∀ j : 𝒱.Idx, ∃ (i : 𝒰.Idx) (g : C.Hom (𝒱.dom j) (𝒰.dom i)),
        C.comp f (𝒱.mor j) = C.comp (𝒰.mor i) g
  trans_cover : ∀ {U : C.Obj} (𝒰 : CoverFam C U), IsCover 𝒰 →
    ∀ (𝒱 : ∀ i : 𝒰.Idx, CoverFam C (𝒰.dom i)), (∀ i, IsCover (𝒱 i)) →
    IsCover ⟨Σ i : 𝒰.Idx, (𝒱 i).Idx, fun p => (𝒱 p.1).dom p.2,
      fun p => C.comp (𝒰.mor p.1) ((𝒱 p.1).mor p.2)⟩

/-- A Cartesian morphism `φ : X → Y` in `χ` over `p : χ → C`. -/
def IsCartesian {χ C : CatObj.{u}} (p : FunctorObj χ C) {X Y : χ.Obj} (φ : χ.Hom X Y) : Prop :=
  ∀ {Z : χ.Obj} (ψ : χ.Hom Z Y) (h : C.Hom (p.mapObj Z) (p.mapObj X)),
    C.comp (p.mapHom φ) h = p.mapHom ψ →
    ∃ u : χ.Hom Z X, p.mapHom u = h ∧ χ.comp φ u = ψ ∧
      ∀ u', p.mapHom u' = h → χ.comp φ u' = ψ → u' = u

/-- A fibred category `p : χ → C` (functor admitting Cartesian lifts of all base morphisms). -/
structure FibredCat (C : CatObj.{u}) : Type (u + 1) where
  total : CatObj.{u}
  proj : FunctorObj total C
  cartLift : ∀ {U : C.Obj} (Y : total.Obj) (f : C.Hom U (proj.mapObj Y)),
    Σ (X : total.Obj), Σ (φ : total.Hom X Y),
      { hEq : proj.mapObj X = U // IsCartesian proj φ ∧
        C.comp (proj.mapHom φ) (cast (congrArg (C.Hom U) hEq.symm) (C.id U)) = f }

/-- A commutative ring object (carrier with operations) used for structure presheaves. -/
structure CommRingObj : Type (u + 1) where
  Carrier : Type u
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  neg : Carrier → Carrier

/-- A ring homomorphism preserving `0, 1, +, *`. -/
structure RingHomObj (R S : CommRingObj.{u}) : Type u where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- A presheaf of commutative rings on a category `C`. -/
structure RingPresheaf (C : CatObj.{u}) : Type (u + 1) where
  ring : C.Obj → CommRingObj.{u}
  res : ∀ {U V : C.Obj}, C.Hom V U → RingHomObj (ring U) (ring V)
  res_id : ∀ U x, (res (C.id U)).toFun x = x
  res_comp : ∀ {U V W} (f : C.Hom V U) (g : C.Hom W V) x,
    (res (C.comp f g)).toFun x = (res g).toFun ((res f).toFun x)

/-- Inherited covering families on a fibred category `p : χ → C` over a site `S` on `C`:
    a family `{φ_i : X_i → X}` is a cover iff each `φ_i` is Cartesian and `{p(φ_i)}` is a cover
    in `S`. -/
def InheritedCover {C : CatObj.{u}} (S : GrothSite C) (F : FibredCat C) {X : F.total.Obj}
    (𝒰 : CoverFam F.total X) : Prop :=
  (∀ i, IsCartesian F.proj (𝒰.mor i)) ∧
  S.IsCover ⟨𝒰.Idx, fun i => F.proj.mapObj (𝒰.dom i), fun i => F.proj.mapHom (𝒰.mor i)⟩

/-! ### 4. Main Theorem -/

/-- Complete resolution of MathOverflow 234550:
    1. **Existence, Uniqueness, and Coreflection of the Quasi-Coherator**:
       For any category `QCat` with small colimits, a small generating set, and co-well-poweredness,
       and any colimit-preserving functor `ι : QCat → MCat`:
       - there exists a right adjoint `Q : MCat → QCat` (`Adjunction ι Q`);
       - any two right adjoints `Q₁, Q₂` to `ι` are naturally isomorphic;
       - if `ι` is fully faithful, then `Id_{QCat} ≅ Q ∘ ι` naturally.
    2. **Ringed-Site Comparison (`X_et → X_Zar`) and Equivalence Descent**:
       Given inclusions `ι₁ : Q₁ → M₁`, `ι₂ : Q₂ → M₂` with right adjoints `Q₁R, Q₂R`, and an
       adjoint pair `f* ⊣ f_* : M₁ ⇄ M₂` restricting along `f*_qc : Q₁ → Q₂` via
       `NatIso (compFunctor f* ι₁) (compFunctor ι₂ f*_qc)`:
       - if `f*_qc` has a right adjoint `f_{*,qc}`, then
         `NatIso (compFunctor Q₁R f_*) (compFunctor f_{*,qc} Q₂R)`;
       - if `f*_qc` is part of an equivalence `E : CatEquiv Q₁ Q₂` (`E.fwd = f*_qc`), then
         `NatIso Q₂R (compFunctor E.fwd (compFunctor Q₁R f_*))`.
    3. **Inherited Grothendieck Site & Ringed Site on a Fibred Category `p : χ → C`**:
       For any category `C`, Grothendieck site `S` on `C`, fibred category `F : FibredCat C`, and
       structure presheaf of rings `O : RingPresheaf C`:
       - `InheritedCover S F` forms a Grothendieck site `Sχ : GrothSite F.total`;
       - `F.proj` is continuous (sends `Sχ`-covers to `S`-covers) and cocontinuous (every `S`-cover
         of `p(X)` lifts to an `Sχ`-cover of `X`);
       - there exists a pullback structure presheaf `Oχ : RingPresheaf F.total` with
         `Oχ.ring X = O.ring (p(X))` whose restriction maps match `O.res (p(φ))`. -/
theorem main :
    (∀ (QCat MCat : CatObj.{u}) (HQ : HasSmallColimits QCat)
       (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
       (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ),
      ∃ (Q : FunctorObj MCat QCat) (_ : Adjunction ι Q),
        (∀ (Q' : FunctorObj MCat QCat), Adjunction ι Q' → Nonempty (NatIso Q Q')) ∧
        (IsFullFaithful ι → Nonempty (NatIso (idFunctor QCat) (compFunctor Q ι)))) ∧
    (∀ (Q₁ M₁ Q₂ M₂ : CatObj.{u})
       (ι₁ : FunctorObj Q₁ M₁) (ι₂ : FunctorObj Q₂ M₂)
       (Q₁R : FunctorObj M₁ Q₁) (Q₂R : FunctorObj M₂ Q₂)
       (_ : Adjunction ι₁ Q₁R) (_ : Adjunction ι₂ Q₂R)
       (fPull : FunctorObj M₁ M₂) (fPush : FunctorObj M₂ M₁)
       (_ : Adjunction fPull fPush)
       (fPullQC : FunctorObj Q₁ Q₂)
       (_ : NatIso (compFunctor fPull ι₁) (compFunctor ι₂ fPullQC)),
      (∀ (fPushQC : FunctorObj Q₂ Q₁), Adjunction fPullQC fPushQC →
        Nonempty (NatIso (compFunctor Q₁R fPush) (compFunctor fPushQC Q₂R))) ∧
      (∀ (E : CatEquiv Q₁ Q₂), E.fwd = fPullQC →
        Nonempty (NatIso Q₂R (compFunctor E.fwd (compFunctor Q₁R fPush))))) ∧
    (∀ (C : CatObj.{u}) (S : GrothSite C) (F : FibredCat C) (O : RingPresheaf C),
      ∃ (Sχ : GrothSite F.total) (Oχ : RingPresheaf F.total),
        (∀ (X : F.total.Obj) (𝒰 : CoverFam F.total X),
          Sχ.IsCover 𝒰 ↔ InheritedCover S F 𝒰) ∧
        (∀ (X : F.total.Obj) (𝒰 : CoverFam F.total X), Sχ.IsCover 𝒰 →
          S.IsCover ⟨𝒰.Idx, fun i => F.proj.mapObj (𝒰.dom i), fun i => F.proj.mapHom (𝒰.mor i)⟩) ∧
        (∀ (X : F.total.Obj) (𝒰 : CoverFam C (F.proj.mapObj X)), S.IsCover 𝒰 →
          ∃ (𝒱 : CoverFam F.total X), Sχ.IsCover 𝒱 ∧
            ∀ j : 𝒱.Idx, ∃ (i : 𝒰.Idx) (g : C.Hom (F.proj.mapObj (𝒱.dom j)) (𝒰.dom i)),
              F.proj.mapHom (𝒱.mor j) = C.comp (𝒰.mor i) g) ∧
        (∃ hring : ∀ X, Oχ.ring X = O.ring (F.proj.mapObj X),
          ∀ {X Y : F.total.Obj} (φ : F.total.Hom X Y) (a : (Oχ.ring Y).Carrier),
            cast (congrArg CommRingObj.Carrier (hring X)) ((Oχ.res φ).toFun a) =
            (O.res (F.proj.mapHom φ)).toFun (cast (congrArg CommRingObj.Carrier (hring Y)) a))) := by
  sorry

end OMA.S_mo_234550
