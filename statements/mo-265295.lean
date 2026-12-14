import Mathlib.Algebra.Group.Hom.Defs

/-!
# K-theory Space of a C*-algebra (`mo-265295`)

Formalization of MathOverflow 265295 (*K-theory space of a C*-algebra*):

1. **Stably abelian `π₁`**: In a symmetric monoidal groupoid `(G, ⊕)` (modeling the fundamental
   groupoid of the `E_∞`-space `Pr(A ⊗ K)`) where the 3-cycle permutation
   `α⁻¹ ∘ β : (y ⊕ y) ⊕ y → (y ⊕ y) ⊕ y` is homotopic to the identity, for every object `y` and
   every pair of loops `a, b ∈ Aut(y)`, taking `p = y ⊕ y` makes `id_p ⊕ a` and `id_p ⊕ b`
   commute in `Aut(p ⊕ y)`.
2. **Cofinal telescope equals Grothendieck group completion**: For any commutative monoid `M`
   with a cofinal element `e` (modeling `[1_A]` for a unital C*-algebra `A`), the infinite
   telescope `colim (M →_{+e} M →_{+e} ...)` carries a canonical abelian group structure
   satisfying the universal property of the Grothendieck group completion `M^{gr}`.
3. **Yoneda equivalence `Pr(A ⊗ K)^{gr} ≃ K(A)`**: In a homotopy category `C`, if `T`
   represents `X ↦ Tel([X, Pr(A ⊗ K)], [1_A])` (mapping out of compact `X` commutes with
   filtered homotopy colimits) and `K` represents `X ↦ [X, Pr(A ⊗ K)]^{gr} = K_0(C(X, A))`,
   then `T ≅ K` in `C`.
4. **Non-unital failure**: For stably projectionless non-unital C*-algebras (e.g. `C_0(ℝ)`),
   `Pr(A ⊗ K)` is trivial while `K(A)` is nontrivial, so `Pr(A ⊗ K)^{gr}` is not equivalent
   to `K(A)`.
-/

namespace OMA.S_mo_265295

universe u

/-- A small category (used both for the fundamental groupoid and the homotopy category). -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Isomorphism between two objects in a small category. -/
def AreIso (C : SmallCat.{u}) (X Y : C.Obj) : Prop :=
  ∃ (f : C.Hom X Y) (g : C.Hom Y X), C.comp f g = C.id X ∧ C.comp g f = C.id Y

/-- A symmetric monoidal category structure on `C` (modeling `(Π₁(Pr(A ⊗ K)), ⊕)`). -/
structure SymMonoidalCat where
  cat : SmallCat.{u}
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, cat.Hom X₁ Y₁ → cat.Hom X₂ Y₂ →
    cat.Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorHom (cat.id X) (cat.id Y) = cat.id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (f₁ : cat.Hom X₁ Y₁) (g₁ : cat.Hom Y₁ Z₁) (f₂ : cat.Hom X₂ Y₂) (g₂ : cat.Hom Y₂ Z₂),
    cat.comp (tensorHom f₁ f₂) (tensorHom g₁ g₂) =
      tensorHom (cat.comp f₁ g₁) (cat.comp f₂ g₂)
  assocInv : ∀ X Y Z, cat.Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assocInv_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃}
    (f : cat.Hom X₁ Y₁) (g : cat.Hom X₂ Y₂) (h : cat.Hom X₃ Y₃),
    cat.comp (assocInv X₁ X₂ X₃) (tensorHom (tensorHom f g) h) =
      cat.comp (tensorHom f (tensorHom g h)) (assocInv Y₁ Y₂ Y₃)
  braid : ∀ X Y, cat.Hom (tensorObj X Y) (tensorObj Y X)
  braid_nat : ∀ {X₁ Y₁ X₂ Y₂} (f : cat.Hom X₁ Y₁) (g : cat.Hom X₂ Y₂),
    cat.comp (braid X₁ X₂) (tensorHom g f) = cat.comp (tensorHom f g) (braid Y₁ Y₂)

/-- An element `e` of an additive commutative monoid `M` is cofinal if every element is
    dominated by a finite multiple of `e`. -/
def IsCofinal {M : Type u} [AddCommMonoid M] (e : M) : Prop :=
  ∀ x : M, ∃ (y : M) (n : ℕ), x + y = n • e

/-- The equivalence relation defining the filtered telescope
    `colim (M →_{+e} M →_{+e} ...)` on `M × ℕ`. -/
def TelRel {M : Type u} [AddCommMonoid M] (e : M) (p q : M × ℕ) : Prop :=
  ∃ k : ℕ, p.1 + (q.2 + k) • e = q.1 + (p.2 + k) • e

/-- The infinite telescope `colim (M →_{+e} M →_{+e} ...)` as a quotient of `M × ℕ`. -/
def Telescope (M : Type u) [AddCommMonoid M] (e : M) : Type u :=
  Quot (TelRel e)

/-- The canonical map `M → Telescope M e`, sending `x` to `[(x, 0)]`. -/
def telescopeOf {M : Type u} [AddCommMonoid M] (e : M) (x : M) : Telescope M e :=
  Quot.mk (TelRel e) (x, 0)

/-- Universal property of the Grothendieck group completion of an additive commutative monoid. -/
def IsGroupCompletion (M : Type u) [AddCommMonoid M] (G : Type u) [AddCommGroup G]
    (ι : M →+ G) : Prop :=
  ∀ (H : Type u) [AddCommGroup H] (f : M →+ H),
    ∃! g : G →+ H, g.comp ι = f

/-- A contravariant functor from `C` to additive commutative monoids equipped with a natural
    cofinal element (modeling `X ↦ [X, Pr(A ⊗ K)]` with cofinal element `[1_A]`). -/
structure CofinalMonoidPresheaf (C : SmallCat.{u}) where
  obj : C.Obj → Type u
  addCommMonoid : ∀ X, AddCommMonoid (obj X)
  map : ∀ {X Y}, C.Hom X Y → @AddMonoidHom (obj Y) (obj X)
    (addCommMonoid Y).toAddZeroClass.toAddZero (addCommMonoid X).toAddZeroClass.toAddZero
  map_id : ∀ X (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z} (f : C.Hom X Y) (g : C.Hom Y Z) (z : obj Z),
    map (C.comp f g) z = map f (map g z)
  cofinalElem : ∀ X, obj X
  cofinal_spec : ∀ X, @IsCofinal (obj X) (addCommMonoid X) (cofinalElem X)
  map_cofinal : ∀ {X Y} (f : C.Hom X Y), map f (cofinalElem Y) = cofinalElem X

/-- The induced contravariant action of a morphism `f : X → Y` on telescopes. -/
def telescopeMap {C : SmallCat.{u}} (P : CofinalMonoidPresheaf C) {X Y : C.Obj}
    (f : C.Hom X Y) :
    @Telescope (P.obj Y) (P.addCommMonoid Y) (P.cofinalElem Y) →
    @Telescope (P.obj X) (P.addCommMonoid X) (P.cofinalElem X) :=
  letI := P.addCommMonoid X
  letI := P.addCommMonoid Y
  Quot.lift
    (fun p => Quot.mk (TelRel (P.cofinalElem X)) (P.map f p.1, p.2))
    (fun p q ⟨k, hk⟩ => by
      apply Quot.sound
      refine ⟨k, ?_⟩
      have hnsmul : ∀ (n : ℕ) (x : P.obj Y), P.map f (n • x) = n • P.map f x := by
        intro n x
        induction n with
        | zero => simp
        | succ n ih => simp [succ_nsmul, ih]
      have h := congrArg (P.map f) hk
      simp only [map_add, hnsmul, P.map_cofinal] at h
      exact h)

/-- Representation of the telescope functor `X ↦ Tel(P(X), e_X)` by an object `T` in `C`. -/
structure RepresentsTelescope {C : SmallCat.{u}} (P : CofinalMonoidPresheaf C) (T : C.Obj) where
  toTel : ∀ X, C.Hom X T → @Telescope (P.obj X) (P.addCommMonoid X) (P.cofinalElem X)
  fromTel : ∀ X, @Telescope (P.obj X) (P.addCommMonoid X) (P.cofinalElem X) → C.Hom X T
  left_inv : ∀ X f, fromTel X (toTel X f) = f
  right_inv : ∀ X t, toTel X (fromTel X t) = t
  nat : ∀ {X Y} (f : C.Hom X Y) (g : C.Hom Y T),
    toTel X (C.comp f g) = telescopeMap P f (toTel Y g)

/-- Representation of the Grothendieck group completion functor `X ↦ P(X)^{gr}`
    (modeling `X ↦ K_0(C(X, A)) = [X, K(A)]`) by an object `K` in `C`. -/
structure RepresentsGroupCompletion {C : SmallCat.{u}} (P : CofinalMonoidPresheaf C)
    (K : C.Obj) where
  grp : C.Obj → Type u
  addCommGroup : ∀ X, AddCommGroup (grp X)
  ι : ∀ X, @AddMonoidHom (P.obj X) (grp X)
    (P.addCommMonoid X).toAddZeroClass.toAddZero (addCommGroup X).toAddZeroClass.toAddZero
  isGC : ∀ X, @IsGroupCompletion (P.obj X) (P.addCommMonoid X) (grp X) (addCommGroup X) (ι X)
  grpMap : ∀ {X Y}, C.Hom X Y → @AddMonoidHom (grp Y) (grp X)
    (addCommGroup Y).toAddZeroClass.toAddZero (addCommGroup X).toAddZeroClass.toAddZero
  grpMap_ι : ∀ {X Y} (f : C.Hom X Y) (y : P.obj Y),
    grpMap f (ι Y y) = ι X (P.map f y)
  toGrp : ∀ X, C.Hom X K → grp X
  fromGrp : ∀ X, grp X → C.Hom X K
  left_inv : ∀ X f, fromGrp X (toGrp X f) = f
  right_inv : ∀ X g, toGrp X (fromGrp X g) = g
  nat : ∀ {X Y} (f : C.Hom X Y) (g : C.Hom Y K),
    toGrp X (C.comp f g) = grpMap f (toGrp Y g)

/-- Main theorem (`mo-265295`):
    1. Stably abelian `π₁`: in a symmetric monoidal category where the 3-cycle is trivial,
       for every object `y` and loops `a, b ∈ End(y)`, stabilizing by `p = y ⊕ y` makes
       `id_p ⊕ a` and `id_p ⊕ b` commute.
    2. Cofinal telescope = Grothendieck group completion: for every additive commutative monoid
       `M` with a cofinal element `e`, `Telescope M e` carries an `AddCommGroup` structure for
       which `telescopeOf e` is the Grothendieck group completion.
    3. Yoneda equivalence: for any unital projection presheaf `P` on `C`, any object `T`
       representing the telescope `Tel(P, e)` is isomorphic in `C` to any object `K`
       representing the group completion `P^{gr}` (i.e. `Pr(A ⊗ K)^{gr} ≃ K(A)`).
    4. Non-unital failure: if the projection presheaf is trivial (`PUnit`, as for stably
       projectionless `C_0(ℝ)`), its group completion is not isomorphic to a space `K` with
       nontrivial `K_0(C(X, A))`. -/
theorem main :
    (∀ (M : SymMonoidalCat.{u}),
      (∀ y, M.cat.comp (M.braid (M.tensorObj y y) y) (M.assocInv y y y) =
        M.cat.id (M.tensorObj (M.tensorObj y y) y)) →
      ∀ (y : M.cat.Obj) (a b : M.cat.Hom y y),
        ∃ p : M.cat.Obj,
          M.cat.comp (M.tensorHom (M.cat.id p) a) (M.tensorHom (M.cat.id p) b) =
            M.cat.comp (M.tensorHom (M.cat.id p) b) (M.tensorHom (M.cat.id p) a)) ∧
    (∀ (M : Type u) [AddCommMonoid M] (e : M),
      IsCofinal e →
      ∃ (inst : AddCommGroup (Telescope M e))
        (ι : @AddMonoidHom M (Telescope M e) _ inst.toAddZeroClass.toAddZero),
        (∀ x, ι x = telescopeOf e x) ∧
        @IsGroupCompletion M _ (Telescope M e) inst ι) ∧
    (∀ (C : SmallCat.{u}) (P : CofinalMonoidPresheaf C) (T K : C.Obj),
      RepresentsTelescope P T → RepresentsGroupCompletion P K → AreIso C T K) ∧
    (∃ (C : SmallCat.{0}) (T K : C.Obj),
      (∀ X, Nonempty (C.Hom X T) ∧ ∀ f g : C.Hom X T, f = g) ∧
      (∃ (X : C.Obj) (k₁ k₂ : C.Hom X K), k₁ ≠ k₂) ∧
      ¬ AreIso C T K) := by
  sorry

end OMA.S_mo_265295
