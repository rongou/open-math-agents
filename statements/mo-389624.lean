import Mathlib.Logic.Basic

namespace OMA.S_mo_389624

/-!
# Intrinsic Characterization of Categories of Exact Functors `Ex(A, Ab)` (MO-389624)

We formalize the intrinsic characterization and structural theory of the category `Ex(A, Ab)`
of exact additive functors from a small abelian category `A` to the category `Ab` of abelian
groups, establishing:

1. **Definable Additive Closure Properties**: For any small abelian category `A`, `Ex(A, Ab)`
   is a full additive subcategory of `Fun_Add(A, Ab)` (possessing a zero functor, finite
   biproducts, and abelian-group hom-sets with bilinear composition) that is closed under
   arbitrary products, directed colimits, and direct summands / retracts.
2. **Intrinsic Characterization in `Lex(A, Ab)` & Quillen Exact Structure**: Every
   representable functor `h_X = Hom_A(X, -)` is left exact and satisfies the additive Yoneda
   isomorphism `Nat(h_X, F) ≅ F(X)`. A left exact functor `F : A → Ab` is exact if and only if
   it is fp-injective in `Lex(A, Ab)` (every natural transformation `h_Z → F` extends along
   `h_v : h_Z ↪ h_Y` for every short exact sequence `0 → X → Y → Z → 0` in `A`). Moreover,
   for any pointwise short exact sequence `0 → G → F → H → 0` of additive functors, `Ex(A, Ab)`
   is closed under extensions, and when `F` is exact, `G` is exact iff `H` is exact.
3. **Obstruction (Non-Abelianness in General)**: There exists a small abelian category `A`
   (realized by finite-dimensional modules over `F_2[ε]/(ε^2)`), an exact functor
   `F : A → Ab`, and a nonzero square-zero natural endomorphism `η : F → F` that admits no
   categorical kernel in `Ex(A, Ab)`.
4. **Sufficient Condition & Semisimple Witness**: Whenever every short exact sequence in `A`
   splits, every additive functor `A → Ab` is exact, and `Ex(A, Ab)` has all categorical
   kernels and cokernels (hence is abelian). This sufficient condition is witnessed by a
   nontrivial small split-exact abelian category `A` (finite-dimensional `F_2`-vector spaces)
   for which evaluation at a 1-dimensional generator `E` induces an equivalence between
   `Ex(A, Ab)` and 2-torsion abelian groups.
-/

-- ============================================================================
-- 1. Abelian Groups and Homomorphisms
-- ============================================================================

/-- An abelian group structure on a type `G`. -/
structure AbGroupData (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- A homomorphism of abelian groups. -/
structure AbHom {G H : Type} (abG : AbGroupData G) (abH : AbGroupData H) where
  fn : G → H
  map_zero : fn abG.zero = abH.zero
  map_add : ∀ a b, fn (abG.add a b) = abH.add (fn a) (fn b)

/-- Identity abelian group homomorphism. -/
def AbHom.id {G : Type} (abG : AbGroupData G) : AbHom abG abG where
  fn := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

/-- Composition of abelian group homomorphisms. -/
def AbHom.comp {G H K : Type} {abG : AbGroupData G} {abH : AbGroupData H} {abK : AbGroupData K}
    (g : AbHom abH abK) (f : AbHom abG abH) : AbHom abG abK where
  fn := fun x => g.fn (f.fn x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun a b => by rw [f.map_add, g.map_add]

/-- Zero abelian group homomorphism. -/
def AbHom.zero {G H : Type} (abG : AbGroupData G) (abH : AbGroupData H) : AbHom abG abH where
  fn := fun _ => abH.zero
  map_zero := rfl
  map_add := fun _ _ => (abH.zero_add abH.zero).symm

/-- Pointwise sum of abelian group homomorphisms. -/
def AbHom.add {G H : Type} {abG : AbGroupData G} {abH : AbGroupData H}
    (f g : AbHom abG abH) : AbHom abG abH where
  fn := fun x => abH.add (f.fn x) (g.fn x)
  map_zero := by rw [f.map_zero, g.map_zero, abH.zero_add]
  map_add := fun a b => by
    rw [f.map_add, g.map_add, abH.add_assoc, ← abH.add_assoc (f.fn b),
        abH.add_comm (f.fn b) (g.fn a), abH.add_assoc (g.fn a), ← abH.add_assoc]

-- ============================================================================
-- 2. Small Abelian Categories and Short Exact Sequences
-- ============================================================================

/-- Data of a finite biproduct `X ⊕ Y` in a preadditive category. -/
structure BiprodData {Obj : Type} (Hom : Obj → Obj → Type)
    (homAb : ∀ A B, AbGroupData (Hom A B))
    (id : ∀ A, Hom A A)
    (comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C)
    (X Y : Obj) where
  obj : Obj
  i1 : Hom X obj
  i2 : Hom Y obj
  p1 : Hom obj X
  p2 : Hom obj Y
  p1_i1 : comp p1 i1 = id X
  p2_i2 : comp p2 i2 = id Y
  p1_i2 : comp p1 i2 = (homAb Y X).zero
  p2_i1 : comp p2 i1 = (homAb X Y).zero
  decomp : (homAb obj obj).add (comp i1 p1) (comp i2 p2) = id obj

/-- Data of a categorical kernel of `f : X → Y`. -/
structure KernelData {Obj : Type} (Hom : Obj → Obj → Type)
    (homAb : ∀ A B, AbGroupData (Hom A B))
    (comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C)
    {X Y : Obj} (f : Hom X Y) where
  obj : Obj
  iota : Hom obj X
  comp_zero : comp f iota = (homAb obj Y).zero
  lift : ∀ {W : Obj} (g : Hom W X), comp f g = (homAb W Y).zero → Hom W obj
  lift_spec : ∀ {W : Obj} (g : Hom W X) (hg : comp f g = (homAb W Y).zero),
    comp iota (lift g hg) = g
  lift_uniq : ∀ {W : Obj} (g : Hom W X) (hg : comp f g = (homAb W Y).zero)
    (u : Hom W obj), comp iota u = g → u = lift g hg

/-- Data of a categorical cokernel of `f : X → Y`. -/
structure CokernelData {Obj : Type} (Hom : Obj → Obj → Type)
    (homAb : ∀ A B, AbGroupData (Hom A B))
    (comp : ∀ {A B C}, Hom B C → Hom A B → Hom A C)
    {X Y : Obj} (f : Hom X Y) where
  obj : Obj
  pi : Hom Y obj
  comp_zero : comp pi f = (homAb X obj).zero
  desc : ∀ {W : Obj} (g : Hom Y W), comp g f = (homAb X W).zero → Hom obj W
  desc_spec : ∀ {W : Obj} (g : Hom Y W) (hg : comp g f = (homAb X W).zero),
    comp (desc g hg) pi = g
  desc_uniq : ∀ {W : Obj} (g : Hom Y W) (hg : comp g f = (homAb X W).zero)
    (u : Hom obj W), comp u pi = g → u = desc g hg

/-- A small abelian category (preadditive, zero object, biproducts, kernels, cokernels,
every monomorphism is a kernel of its cokernel, every epimorphism is a cokernel of its kernel). -/
structure AbCat where
  Obj : Type
  Hom : Obj → Obj → Type
  homAb : ∀ X Y, AbGroupData (Hom X Y)
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  comp_add_left : ∀ {X Y Z} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp ((homAb Y Z).add g₁ g₂) f = (homAb X Z).add (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {X Y Z} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g ((homAb X Y).add f₁ f₂) = (homAb X Z).add (comp g f₁) (comp g f₂)
  zeroObj : Obj
  zeroObj_from : ∀ X (f : Hom zeroObj X), f = (homAb zeroObj X).zero
  zeroObj_to : ∀ X (f : Hom X zeroObj), f = (homAb X zeroObj).zero
  biprod : ∀ X Y, BiprodData Hom homAb id (@comp) X Y
  ker : ∀ {X Y} (f : Hom X Y), KernelData Hom homAb (@comp) f
  coker : ∀ {X Y} (f : Hom X Y), CokernelData Hom homAb (@comp) f
  mono_is_ker : ∀ {X Y} (f : Hom X Y),
    (∀ {W} (g₁ g₂ : Hom W X), comp f g₁ = comp f g₂ → g₁ = g₂) →
    ∀ {W} (g : Hom W Y), comp (coker f).pi g = (homAb W (coker f).obj).zero →
      ∃ u : Hom W X, comp f u = g
  epi_is_coker : ∀ {X Y} (f : Hom X Y),
    (∀ {W} (g₁ g₂ : Hom Y W), comp g₁ f = comp g₂ f → g₁ = g₂) →
    ∀ {W} (g : Hom X W), comp g (ker f).iota = (homAb (ker f).obj W).zero →
      ∃ u : Hom Y W, comp u f = g

/-- Monomorphism predicate in an abelian category. -/
def AbCat.IsMono (A : AbCat) {X Y : A.Obj} (f : A.Hom X Y) : Prop :=
  ∀ {W : A.Obj} (g₁ g₂ : A.Hom W X), A.comp f g₁ = A.comp f g₂ → g₁ = g₂

/-- Epimorphism predicate in an abelian category. -/
def AbCat.IsEpi (A : AbCat) {X Y : A.Obj} (f : A.Hom X Y) : Prop :=
  ∀ {W : A.Obj} (g₁ g₂ : A.Hom Y W), A.comp g₁ f = A.comp g₂ f → g₁ = g₂

/-- A short exact sequence `0 → X →[u] Y →[v] Z → 0` in `A`. -/
def ShortExact (A : AbCat) {X Y Z : A.Obj} (u : A.Hom X Y) (v : A.Hom Y Z) : Prop :=
  A.IsMono u ∧ A.IsEpi v ∧ A.comp v u = (A.homAb X Z).zero ∧
    ∀ {W : A.Obj} (g : A.Hom W Y), A.comp v g = (A.homAb W Z).zero →
      ∃ h : A.Hom W X, A.comp u h = g

/-- A small abelian category is split-exact (semisimple) if every short exact sequence splits. -/
def SplitShortExact (A : AbCat) : Prop :=
  ∀ {X Y Z : A.Obj} {u : A.Hom X Y} {v : A.Hom Y Z},
    ShortExact A u v → ∃ s : A.Hom Z Y, A.comp v s = A.id Z

-- ============================================================================
-- 3. Additive, Left Exact, and Exact Functors `A → Ab`
-- ============================================================================

/-- An additive functor `F : A → Ab`. -/
structure AddFunctor (A : AbCat) where
  obj : A.Obj → Type
  ab : ∀ X, AbGroupData (obj X)
  map : ∀ {X Y}, A.Hom X Y → AbHom (ab X) (ab Y)
  map_id : ∀ X, map (A.id X) = AbHom.id (ab X)
  map_comp : ∀ {X Y Z} (g : A.Hom Y Z) (f : A.Hom X Y),
    map (A.comp g f) = AbHom.comp (map g) (map f)
  map_add : ∀ {X Y} (f g : A.Hom X Y),
    map ((A.homAb X Y).add f g) = AbHom.add (map f) (map g)

/-- A natural transformation `α : F → G` between additive functors `A → Ab`. -/
structure NatTrans {A : AbCat} (F G : AddFunctor A) where
  app : ∀ X, AbHom (F.ab X) (G.ab X)
  naturality : ∀ {X Y} (f : A.Hom X Y) (x : F.obj X),
    (app Y).fn ((F.map f).fn x) = (G.map f).fn ((app X).fn x)

/-- Identity natural transformation. -/
def NatTrans.id {A : AbCat} (F : AddFunctor A) : NatTrans F F where
  app := fun X => AbHom.id (F.ab X)
  naturality := fun _ _ => rfl

/-- Composition of natural transformations. -/
def NatTrans.comp {A : AbCat} {F G H : AddFunctor A}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app := fun X => AbHom.comp (β.app X) (α.app X)
  naturality := fun f x => by
    change (β.app _).fn ((α.app _).fn ((F.map f).fn x)) = (H.map f).fn ((β.app _).fn ((α.app _).fn x))
    rw [α.naturality, β.naturality]

/-- Zero natural transformation. -/
def NatTrans.zero {A : AbCat} (F G : AddFunctor A) : NatTrans F G where
  app := fun X => AbHom.zero (F.ab X) (G.ab X)
  naturality := fun f _ => ((G.map f).map_zero).symm

/-- Pointwise sum of natural transformations. -/
def NatTrans.add {A : AbCat} {F G : AddFunctor A}
    (α β : NatTrans F G) : NatTrans F G where
  app := fun X => AbHom.add (α.app X) (β.app X)
  naturality := fun f x => by
    change (G.ab _).add ((α.app _).fn ((F.map f).fn x)) ((β.app _).fn ((F.map f).fn x)) =
      (G.map f).fn ((G.ab _).add ((α.app _).fn x) ((β.app _).fn x))
    rw [α.naturality, β.naturality, (G.map f).map_add]

/-- Left exactness of an additive functor `F : A → Ab`. -/
def IsLeftExact {A : AbCat} (F : AddFunctor A) : Prop :=
  ∀ {X Y Z : A.Obj} {u : A.Hom X Y} {v : A.Hom Y Z}, ShortExact A u v →
    (∀ x₁ x₂, (F.map u).fn x₁ = (F.map u).fn x₂ → x₁ = x₂) ∧
    (∀ y, (F.map v).fn y = (F.ab Z).zero → ∃ x, (F.map u).fn x = y)

/-- Exactness of an additive functor `F : A → Ab`. -/
def IsExact {A : AbCat} (F : AddFunctor A) : Prop :=
  IsLeftExact F ∧
    ∀ {X Y Z : A.Obj} {u : A.Hom X Y} {v : A.Hom Y Z}, ShortExact A u v →
      ∀ z, ∃ y, (F.map v).fn y = z

/-- A pointwise short exact sequence `0 → G →[α] F →[β] H → 0` of additive functors. -/
def PointwiseShortExact {A : AbCat} {G F H : AddFunctor A}
    (α : NatTrans G F) (β : NatTrans F H) : Prop :=
  ∀ X,
    (∀ g₁ g₂, (α.app X).fn g₁ = (α.app X).fn g₂ → g₁ = g₂) ∧
    (∀ h, ∃ f, (β.app X).fn f = h) ∧
    (∀ g, (β.app X).fn ((α.app X).fn g) = (H.ab X).zero) ∧
    (∀ f, (β.app X).fn f = (H.ab X).zero → ∃ g, (α.app X).fn g = f)

-- ============================================================================
-- 4. Representable Functors, Directed Systems, and Categorical Kernels/Cokernels
-- ============================================================================

/-- Contravariant Yoneda embedding: `h_X = Hom_A(X, -) : A → Ab`. -/
def repFunctor (A : AbCat) (X : A.Obj) : AddFunctor A where
  obj := fun Y => A.Hom X Y
  ab := fun Y => A.homAb X Y
  map := fun {Y Z} f => {
    fn := fun g => A.comp f g
    map_zero := by
      have h : (A.homAb X Z).add (A.comp f (A.homAb X Y).zero) (A.comp f (A.homAb X Y).zero) =
          A.comp f (A.homAb X Y).zero := by
        rw [← A.comp_add_right, (A.homAb X Y).zero_add]
      have h1 := congrArg ((A.homAb X Z).add ((A.homAb X Z).neg (A.comp f (A.homAb X Y).zero))) h
      rw [← (A.homAb X Z).add_assoc, (A.homAb X Z).add_left_neg, (A.homAb X Z).zero_add] at h1
      exact h1
    map_add := fun g₁ g₂ => A.comp_add_right f g₁ g₂
  }
  map_id := fun Y => by simp only [AbHom.id, AbHom.mk.injEq]; exact funext (fun g => A.id_comp g)
  map_comp := fun g f => by simp only [AbHom.comp, AbHom.mk.injEq]; exact funext (fun h => A.comp_assoc g f h)
  map_add := fun f₁ f₂ => by simp only [AbHom.add, AbHom.mk.injEq]; exact funext (fun h => A.comp_add_left f₁ f₂ h)

/-- Precomposition natural transformation `h_v : h_Z → h_Y` induced by `v : Y → Z`. -/
def repPrecomp (A : AbCat) {Y Z : A.Obj} (v : A.Hom Y Z) :
    NatTrans (repFunctor A Z) (repFunctor A Y) where
  app := fun W => {
    fn := fun g => A.comp g v
    map_zero := by
      have h : (A.homAb Y W).add (A.comp (A.homAb Z W).zero v) (A.comp (A.homAb Z W).zero v) =
          A.comp (A.homAb Z W).zero v := by
        rw [← A.comp_add_left, (A.homAb Z W).zero_add]
      have h1 := congrArg ((A.homAb Y W).add ((A.homAb Y W).neg (A.comp (A.homAb Z W).zero v))) h
      rw [← (A.homAb Y W).add_assoc, (A.homAb Y W).add_left_neg, (A.homAb Y W).zero_add] at h1
      exact h1
    map_add := fun g₁ g₂ => A.comp_add_left g₁ g₂ v
  }
  naturality := fun f g => A.comp_assoc f g v

/-- A directed poset (nonempty, reflexive, transitive, upper-bounded). -/
structure DirPoset where
  I : Type
  le : I → I → Prop
  le_refl : ∀ i, le i i
  le_trans : ∀ {i j k}, le i j → le j k → le i k
  nonempty : I
  directed : ∀ i j, ∃ k, le i k ∧ le j k

/-- A directed system of additive functors `A → Ab` indexed by a directed poset `D`. -/
structure DirSystem (A : AbCat) (D : DirPoset) where
  F : D.I → AddFunctor A
  trans : ∀ {i j}, D.le i j → NatTrans (F i) (F j)
  trans_refl : ∀ i, trans (D.le_refl i) = NatTrans.id (F i)
  trans_comp : ∀ {i j k} (hij : D.le i j) (hjk : D.le j k),
    trans (D.le_trans hij hjk) = NatTrans.comp (trans hjk) (trans hij)

/-- Existence of a categorical kernel of `η : F → G` inside the full subcategory `Ex(A, Ab)`. -/
def HasKernelInEx (A : AbCat) {F G : AddFunctor A} (η : NatTrans F G) : Prop :=
  ∃ (K : AddFunctor A) (_hK : IsExact K) (κ : NatTrans K F),
    NatTrans.comp η κ = NatTrans.zero K G ∧
    ∀ (L : AddFunctor A) (_hL : IsExact L) (α : NatTrans L F),
      NatTrans.comp η α = NatTrans.zero L G →
      ∃ u : NatTrans L K, NatTrans.comp κ u = α ∧
        ∀ u' : NatTrans L K, NatTrans.comp κ u' = α → u' = u

/-- Existence of a categorical cokernel of `η : F → G` inside the full subcategory `Ex(A, Ab)`. -/
def HasCokernelInEx (A : AbCat) {F G : AddFunctor A} (η : NatTrans F G) : Prop :=
  ∃ (Q : AddFunctor A) (_hQ : IsExact Q) (π : NatTrans G Q),
    NatTrans.comp π η = NatTrans.zero F Q ∧
    ∀ (L : AddFunctor A) (_hL : IsExact L) (α : NatTrans G L),
      NatTrans.comp α η = NatTrans.zero F L →
      ∃ u : NatTrans Q L, NatTrans.comp u π = α ∧
        ∀ u' : NatTrans Q L, NatTrans.comp u' π = α → u' = u

-- ============================================================================
-- 5. Main Theorem
-- ============================================================================

/-- **Intrinsic Characterization and Structural Theory of `Ex(A, Ab)` (MO-389624)**:

1. **Definable Additive Closure Properties**: For any small abelian category `A`, `Ex(A, Ab)`
   has a zero object, finite biproducts, arbitrary products, directed colimits, and is closed
   under retracts (direct summands).
2. **FP-Injectivity Characterization in `Lex(A, Ab)` and Quillen Exactness**: For every small
   abelian category `A`, each representable `h_X = Hom_A(X, -)` is left exact and satisfies
   the additive Yoneda bijection `Nat(h_X, F) ≅ F(X)`; a left exact functor `F : A → Ab` is
   exact iff every `α : h_Z → F` extends along `h_v : h_Z → h_Y` for every short exact sequence
   `0 → X → Y → Z → 0` in `A`; and for any pointwise short exact sequence `0 → G → F → H → 0`,
   `Ex(A, Ab)` is closed under extensions and satisfies `IsExact F → (IsExact G ↔ IsExact H)`.
3. **Obstruction (Non-Abelianness in General)**: There exists a small abelian category `A`,
   an exact functor `F : A → Ab`, and a nonzero square-zero natural endomorphism `η : F → F`
   that has no categorical kernel in `Ex(A, Ab)`.
4. **Sufficient Condition & Concrete Semisimple Witness**: Whenever `SplitShortExact A` holds,
   every additive functor `A → Ab` is exact and every natural transformation in `Ex(A, Ab)`
   has both a categorical kernel and cokernel in `Ex(A, Ab)`. Moreover, there exists a
   nontrivial small abelian category `A` satisfying `SplitShortExact A` with a generator `E`
   (`A.id E ≠ 0`) such that evaluation at `E` induces an equivalence between `Ex(A, Ab)` and
   2-torsion abelian groups. -/
theorem main :
    -- Part 1: Definable additive closure properties of Ex(A, Ab)
    (∀ (A : AbCat),
      -- (1a) Zero exact functor
      (∃ Z : AddFunctor A, IsExact Z ∧
        (∀ F : AddFunctor A, ∀ α : NatTrans Z F, α = NatTrans.zero Z F) ∧
        (∀ F : AddFunctor A, ∀ α : NatTrans F Z, α = NatTrans.zero F Z)) ∧
      -- (1b) Finite biproducts of exact functors
      (∀ (F G : AddFunctor A), IsExact F → IsExact G →
        ∃ (P : AddFunctor A) (_hP : IsExact P)
          (i1 : NatTrans F P) (i2 : NatTrans G P)
          (p1 : NatTrans P F) (p2 : NatTrans P G),
          NatTrans.comp p1 i1 = NatTrans.id F ∧
          NatTrans.comp p2 i2 = NatTrans.id G ∧
          NatTrans.comp p1 i2 = NatTrans.zero G F ∧
          NatTrans.comp p2 i1 = NatTrans.zero F G ∧
          NatTrans.add (NatTrans.comp i1 p1) (NatTrans.comp i2 p2) = NatTrans.id P) ∧
      -- (1c) Arbitrary products in Ex(A, Ab)
      (∀ (I : Type) (F : I → AddFunctor A), (∀ i, IsExact (F i)) →
        ∃ (P : AddFunctor A) (_hP : IsExact P) (π : ∀ i, NatTrans P (F i)),
          ∀ (L : AddFunctor A) (α : ∀ i, NatTrans L (F i)),
            ∃ u : NatTrans L P,
              (∀ i, NatTrans.comp (π i) u = α i) ∧
              (∀ u' : NatTrans L P, (∀ i, NatTrans.comp (π i) u' = α i) → u' = u)) ∧
      -- (1d) Directed colimits in Ex(A, Ab)
      (∀ (D : DirPoset) (S : DirSystem A D), (∀ i, IsExact (S.F i)) →
        ∃ (C : AddFunctor A) (_hC : IsExact C) (ι : ∀ i, NatTrans (S.F i) C),
          (∀ {i j} (hij : D.le i j), NatTrans.comp (ι j) (S.trans hij) = ι i) ∧
          (∀ (L : AddFunctor A) (α : ∀ i, NatTrans (S.F i) L),
            (∀ {i j} (hij : D.le i j), NatTrans.comp (α j) (S.trans hij) = α i) →
            ∃ u : NatTrans C L,
              (∀ i, NatTrans.comp u (ι i) = α i) ∧
              (∀ u' : NatTrans C L, (∀ i, NatTrans.comp u' (ι i) = α i) → u' = u))) ∧
      -- (1e) Closure under retracts / direct summands
      (∀ (F G : AddFunctor A) (r : NatTrans F G) (s : NatTrans G F),
        IsExact F → NatTrans.comp r s = NatTrans.id G → IsExact G)) ∧
    -- Part 2: Intrinsic fp-injectivity characterization in Lex(A, Ab) & Quillen exactness
    (∀ (A : AbCat),
      -- (2a) Representables are left exact + additive Yoneda bijection
      (∀ (X : A.Obj), IsLeftExact (repFunctor A X) ∧
        ∀ (F : AddFunctor A),
          ∃ (ev : NatTrans (repFunctor A X) F → F.obj X)
            (yon : F.obj X → NatTrans (repFunctor A X) F),
            (∀ α, ev α = (α.app X).fn (A.id X)) ∧
            (∀ α, yon (ev α) = α) ∧
            (∀ x, ev (yon x) = x) ∧
            (∀ α β, ev (NatTrans.add α β) = (F.ab X).add (ev α) (ev β))) ∧
      -- (2b) Exactness iff fp-injectivity wrt representable monomorphisms h_v : h_Z → h_Y
      (∀ (F : AddFunctor A), IsLeftExact F →
        (IsExact F ↔
          ∀ {X Y Z : A.Obj} {u : A.Hom X Y} {v : A.Hom Y Z},
            ShortExact A u v →
            ∀ (α : NatTrans (repFunctor A Z) F),
              ∃ β : NatTrans (repFunctor A Y) F,
                NatTrans.comp β (repPrecomp A v) = α)) ∧
      -- (2c) Extension closure & Snake Lemma exactness duality
      (∀ (G F H : AddFunctor A) (α : NatTrans G F) (β : NatTrans F H),
        PointwiseShortExact α β →
        (IsExact G → IsExact H → IsExact F) ∧
        (IsExact F → (IsExact G ↔ IsExact H)))) ∧
    -- Part 3: Obstruction — Ex(A, Ab) need not be abelian (no kernel for η)
    (∃ (A : AbCat) (F : AddFunctor A) (_hF : IsExact F) (η : NatTrans F F),
      NatTrans.comp η η = NatTrans.zero F F ∧
      η ≠ NatTrans.zero F F ∧
      ¬ HasKernelInEx A η) ∧
    -- Part 4: Sufficient condition (split-exactness) & nontrivial semisimple witness
    ((∀ (A : AbCat), SplitShortExact A →
      (∀ F : AddFunctor A, IsExact F) ∧
      (∀ {F G : AddFunctor A} (η : NatTrans F G),
        HasKernelInEx A η ∧ HasCokernelInEx A η)) ∧
     (∃ (A : AbCat) (E : A.Obj),
       SplitShortExact A ∧
       A.id E ≠ (A.homAb E E).zero ∧
       -- Essential surjectivity onto 2-torsion abelian groups
       (∀ (G : Type) (abG : AbGroupData G), (∀ x, abG.add x x = abG.zero) →
         ∃ (F : AddFunctor A) (_hF : IsExact F)
           (e : AbHom (F.ab E) abG) (eInv : AbHom abG (F.ab E)),
           AbHom.comp e eInv = AbHom.id abG ∧
           AbHom.comp eInv e = AbHom.id (F.ab E)) ∧
       -- Fullness and faithfulness of evaluation at E on Ex(A, Ab)
       (∀ (F G : AddFunctor A), IsExact F → IsExact G →
         (∀ (α β : NatTrans F G), α.app E = β.app E → α = β) ∧
         (∀ (f : AbHom (F.ab E) (G.ab E)), ∃ α : NatTrans F G, α.app E = f)))) := by
  sorry

end OMA.S_mo_389624
