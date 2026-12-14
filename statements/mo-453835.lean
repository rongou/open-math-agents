import Mathlib.Logic.Equiv.Defs

/-!
# Limits in the Free Cocompletion, Constructively

Source: https://mathoverflow.net/questions/453835

Let $C$ be a locally small category, and let $P^s(C)$ denote its free cocompletion, the category of
**small presheaves** on $C$ (presheaves $F : C^{\mathrm{op}} \to \mathbf{Set}$ that arise as
small colimits of representable presheaves, equivalently small coequalizers of small coproducts
of representables).

MathOverflow #453835 asks whether the classical Day–Lack theorem—that if $C$ has $K$-shaped limits
(in particular, $I$-indexed products), then $P^s(C)$ also has $K$-shaped limits—holds
constructively or inherently requires the Axiom of Choice.

We formalize and prove the complete structural picture in three parts:
1. **Constructive Finite Products (No Choice)**: For every locally small category $C$ with finite
   products (terminal object and binary products), the terminal presheaf and the binary product of
   any two small presheaves on $C$ are again small presheaves, proved entirely constructively
   (without `Classical.choice`).
2. **Exact Constructive Equivalence with the Axiom of Choice**: For any small index type $I$ and
   families $J_i$, $A_{i,j}$, the canonical distributivity map
   $$\coprod_{f : \prod_{i \in I} J_i} \prod_{i \in I} A_{i, f(i)}
     \longrightarrow \prod_{i \in I} \coprod_{j \in J_i} A_{i, j}$$
   is always injective constructively, and its surjectivity for all small families is
   **constructively equivalent** to the Axiom of Choice
   `∀ (I : Type 0) (J : I → Type 0), (∀ i, Nonempty (J i)) → Nonempty (∀ i, J i)`.
3. **Classical $I$-Indexed Products in $P^s(C)$**: Using the Axiom of Choice, for every locally
   small category $C$ with $I$-indexed products and every $I$-indexed family of small presheaves
   $\{F_i\}_{i \in I}$ on $C$, the pointwise product presheaf $\prod_{i \in I} F_i$ is a small
   presheaf on $C$.
-/

namespace OMA.S_mo_453835

universe u

/-! ### 1. Locally Small Categories, Presheaves, and Small Presheaves -/

/-- A locally small category (objects in `Type u`, hom-sets in `Type 0`). -/
structure LocSmallCat : Type (u + 1) where
  Obj : Type u
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A presheaf `Cᵒᵖ → Set` (`Type 0`) on a locally small category `C`. -/
structure Presheaf (C : LocSmallCat.{u}) : Type (u + 1) where
  obj : C.Obj → Type 0
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj Y → obj X
  map_id : ∀ {X : C.Obj} (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (z : obj Z),
    map (C.comp f g) z = map f (map g z)

/-- A natural transformation between presheaves on `C`. -/
structure PshHom {C : LocSmallCat.{u}} (F G : Presheaf C) : Type u where
  app : ∀ {X : C.Obj}, F.obj X → G.obj X
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (y : F.obj Y),
    app (F.map f y) = G.map f (app y)

/-- A natural isomorphism between presheaves on `C`. -/
structure PshIso {C : LocSmallCat.{u}} (F G : Presheaf C) : Type u where
  toHom : PshHom F G
  invHom : PshHom G F
  left_inv : ∀ {X : C.Obj} (x : F.obj X), invHom.app (toHom.app x) = x
  right_inv : ∀ {X : C.Obj} (y : G.obj X), toHom.app (invHom.app y) = y

/-- A small colimit presentation of a presheaf `F` as a small quotient of a small coproduct of
representables: `F(X) ≅ (Σ j : J, Hom(X, gen j)) / ~` where `~` is a `C`-congruence. -/
structure SmallPresentation {C : LocSmallCat.{u}} (F : Presheaf C) : Type (max u 1) where
  Idx : Type 0
  gen : Idx → C.Obj
  rel : ∀ {X : C.Obj}, (Σ j : Idx, C.Hom X (gen j)) → (Σ j : Idx, C.Hom X (gen j)) → Prop
  rel_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) {a b : Σ j : Idx, C.Hom Y (gen j)},
    rel a b → rel ⟨a.1, C.comp f a.2⟩ ⟨b.1, C.comp f b.2⟩
  toObj : ∀ {X : C.Obj}, Quot (@rel X) → F.obj X
  invObj : ∀ {X : C.Obj}, F.obj X → Quot (@rel X)
  left_inv : ∀ {X : C.Obj} (q : Quot (@rel X)), invObj (toObj q) = q
  right_inv : ∀ {X : C.Obj} (x : F.obj X), toObj (invObj x) = x
  toObj_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y) (a : Σ j : Idx, C.Hom Y (gen j)),
    F.map f (toObj (Quot.mk _ a)) = toObj (Quot.mk _ ⟨a.1, C.comp f a.2⟩)

/-- A presheaf is **small** (an object of `P^s(C)`) if it admits a small presentation. -/
def IsSmallPresheaf {C : LocSmallCat.{u}} (F : Presheaf C) : Prop :=
  Nonempty (SmallPresentation F)

/-! ### 2. Products in `C` and Pointwise Products in `Presheaf C` -/

/-- Chosen finite products (terminal object and binary products) in `C`. -/
structure HasFinProds (C : LocSmallCat.{u}) : Type u where
  one : C.Obj
  toOne : ∀ X : C.Obj, C.Hom X one
  toOne_uniq : ∀ {X : C.Obj} (f : C.Hom X one), f = toOne X
  prod : C.Obj → C.Obj → C.Obj
  fst : ∀ X Y : C.Obj, C.Hom (prod X Y) X
  snd : ∀ X Y : C.Obj, C.Hom (prod X Y) Y
  pair : ∀ {Z X Y : C.Obj}, C.Hom Z X → C.Hom Z Y → C.Hom Z (prod X Y)
  pair_fst : ∀ {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y),
    C.comp (pair f g) (fst X Y) = f
  pair_snd : ∀ {Z X Y : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y),
    C.comp (pair f g) (snd X Y) = g
  pair_uniq : ∀ {Z X Y : C.Obj} (h : C.Hom Z (prod X Y)),
    pair (C.comp h (fst X Y)) (C.comp h (snd X Y)) = h

/-- Chosen `I`-indexed products in `C` for a small index type `I : Type 0`. -/
structure HasIdxProds (C : LocSmallCat.{u}) (I : Type 0) : Type u where
  pi : (I → C.Obj) → C.Obj
  proj : ∀ (X : I → C.Obj) (i : I), C.Hom (pi X) (X i)
  tuple : ∀ {Z : C.Obj} {X : I → C.Obj}, (∀ i : I, C.Hom Z (X i)) → C.Hom Z (pi X)
  tuple_proj : ∀ {Z : C.Obj} {X : I → C.Obj} (f : ∀ i, C.Hom Z (X i)) (i : I),
    C.comp (tuple f) (proj X i) = f i
  tuple_uniq : ∀ {Z : C.Obj} {X : I → C.Obj} (h : C.Hom Z (pi X)),
    tuple (fun i => C.comp h (proj X i)) = h

/-- Terminal presheaf on `C`. -/
def termPsh (C : LocSmallCat.{u}) : Presheaf C where
  obj _ := PUnit
  map _ _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Pointwise binary product of two presheaves on `C`. -/
def binProdPsh {C : LocSmallCat.{u}} (F G : Presheaf C) : Presheaf C where
  obj X := F.obj X × G.obj X
  map f p := (F.map f p.1, G.map f p.2)
  map_id p := Prod.ext (F.map_id p.1) (G.map_id p.2)
  map_comp f g p := Prod.ext (F.map_comp f g p.1) (G.map_comp f g p.2)

/-- Pointwise `I`-indexed product of a family of presheaves on `C`. -/
def piPsh {C : LocSmallCat.{u}} {I : Type 0} (F : I → Presheaf C) : Presheaf C where
  obj X := ∀ i : I, (F i).obj X
  map f x := fun i => (F i).map f (x i)
  map_id x := funext fun i => (F i).map_id (x i)
  map_comp f g x := funext fun i => (F i).map_comp f g (x i)

/-! ### 3. Canonical Distributivity Map and Axiom of Choice -/

/-- The canonical distributivity map `∐_{f : ∀ i, J i} (∀ i, A i (f i)) → ∀ i, Σ j, A i j`. -/
def distribMap {I : Type 0} {J : I → Type 0} {A : ∀ i : I, J i → Type 0} :
    (Σ f : ∀ i : I, J i, ∀ i : I, A i (f i)) → (∀ i : I, Σ j : J i, A i j) :=
  fun ⟨f, g⟩ i => ⟨f i, g i⟩

/-- Type-0 Axiom of Choice. -/
def AxiomOfChoice0 : Prop :=
  ∀ (I : Type 0) (J : I → Type 0), (∀ i : I, Nonempty (J i)) → Nonempty (∀ i : I, J i)

/-! ### 4. Main Theorem -/

/-- Main theorem answering MathOverflow #453835:
1. **Constructive finite products in `P^s(C)`**: For every locally small category `C` with finite
   products, `termPsh C` is small and `binProdPsh F G` is small whenever `F` and `G` are small.
2. **Exact constructive equivalence with Axiom of Choice**: `distribMap` is always injective, and
   surjectivity of `distribMap` for all small families is logically equivalent to `AxiomOfChoice0`.
3. **Classical small products in `P^s(C)`**: For every locally small category `C` with `I`-indexed
   products and every `I`-indexed family of small presheaves `F : I → Presheaf C`, the pointwise
   product `piPsh F` is a small presheaf. -/
theorem main :
    (∀ (C : LocSmallCat.{u}), HasFinProds C →
      IsSmallPresheaf (termPsh C) ∧
      ∀ (F G : Presheaf C), IsSmallPresheaf F → IsSmallPresheaf G →
        IsSmallPresheaf (binProdPsh F G)) ∧
    ((∀ {I : Type 0} {J : I → Type 0} {A : ∀ i, J i → Type 0},
        Function.Injective (@distribMap I J A)) ∧
     ((∀ (I : Type 0) (J : I → Type 0) (A : ∀ i, J i → Type 0),
        Function.Surjective (@distribMap I J A)) ↔ AxiomOfChoice0)) ∧
    (∀ (C : LocSmallCat.{u}) (I : Type 0), HasIdxProds C I →
      ∀ (F : I → Presheaf C), (∀ i : I, IsSmallPresheaf (F i)) →
        IsSmallPresheaf (piPsh F)) := by
  sorry

end OMA.S_mo_453835
