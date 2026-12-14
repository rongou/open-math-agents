import Mathlib.Logic.Basic

/-!
# Braided Monoidal Categories as Generalized Braided Schemes (`mo-453368`)

In algebraic geometry, the Gabriel–Rosenberg viewpoint identifies a scheme with
its symmetric monoidal category of quasicoherent sheaves, where commutative
algebras correspond to affine schemes. Relaxing symmetry to a braiding yields
**braided monoidal categories** (Joyal–Street) and **braided-commutative algebras**
(Majid's braided geometry), naturally connected to the braid group `B₃` and TQFT.

This statement formalizes from first principles (using only the minimal leaf
`Mathlib.Logic.Basic`):
1. Strict monoidal categories (`StrictMonCat`), braided monoidal categories
   (`BraidedMonCat`, with Joyal–Street naturality and both Hexagon axioms),
   and the symmetry condition (`IsSymmetric`).
2. Algebra objects (`AlgObj`), algebra homomorphisms (`AlgHom`), braided
   commutativity (`IsBraidedComm`), and the braided tensor product multiplication
   `braidedTensorMul` and unit `braidedTensorEta`.
3. **Joyal–Street Unit-Braiding Coherence** (derived from Hexagon + invertibility):
   `braid X 1 = id X` and `braid 1 X = id X`.
4. **Yang–Baxter / Braid Relation `B₃`**: in every braided monoidal category,
   `(β_{Y,Z} ⊗ id_X) ∘ (id_Y ⊗ β_{X,Z}) ∘ (β_{X,Y} ⊗ id_Z) =
    (id_Z ⊗ β_{X,Y}) ∘ (β_{X,Z} ⊗ id_Y) ∘ (id_X ⊗ β_{Y,Z})`.
5. **Braided Tensor Product of Algebras & Symmetric Closure**: for any two
   algebras `A₁, A₂` in a braided monoidal category, `A₁ ⊗_β A₂` is an associative
   unital algebra receiving canonical algebra homomorphisms `ι₁, ι₂` satisfying
   the braided commutation law `μ ∘ (ι₂ ⊗ ι₁) = μ ∘ (ι₁ ⊗ ι₂) ∘ β_{A₂,A₁}`;
   moreover, when `B` is symmetric and `A₁, A₂` are braided-commutative,
   `A₁ ⊗_β A₂` is again braided-commutative.
6. **Concrete Non-Symmetric vs Symmetric Separation**:
   - A concrete non-symmetric braided monoidal category (`ℤ`-graded `ℤ[i]`-modules
     with `i^(mn)` braiding) whose double braiding is non-trivial while its 4th power
     is the identity;
   - A concrete non-trivially braided symmetric monoidal category (`ℤ`-graded
     `ℤ`-modules with Koszul sign `(-1)^(mn)` braiding).
-/

namespace OMA.S_mo_453368

universe u

/-- Transport a family indexed by two endpoints along equalities of both endpoints. -/
def castEq {α : Type u} {P : α → α → Type u} {x x' y y' : α}
    (hx : x = x') (hy : y = y') (val : P x y) : P x' y' :=
  hx ▸ hy ▸ val

/-- A strict monoidal category in universe `u`. -/
structure StrictMonCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensor_unit_left : ∀ a : Obj, tensorObj unit a = a
  tensor_unit_right : ∀ a : Obj, tensorObj a unit = a
  tensor_assoc : ∀ a b c : Obj, tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c)
  tensorHom : {a b c d : Obj} → Hom a b → Hom c d → Hom (tensorObj a c) (tensorObj b d)
  tensorHom_id : ∀ a b : Obj, tensorHom (id a) (id b) = id (tensorObj a b)
  tensorHom_comp : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : Obj}
    (f₂ : Hom a₂ a₃) (f₁ : Hom a₁ a₂) (g₂ : Hom b₂ b₃) (g₁ : Hom b₁ b₂),
    tensorHom (comp f₂ f₁) (comp g₂ g₁) = comp (tensorHom f₂ g₂) (tensorHom f₁ g₁)
  tensorHom_unit_left : ∀ {a b : Obj} (f : Hom a b),
    castEq (tensor_unit_left a) (tensor_unit_left b) (tensorHom (id unit) f) = f
  tensorHom_unit_right : ∀ {a b : Obj} (f : Hom a b),
    castEq (tensor_unit_right a) (tensor_unit_right b) (tensorHom f (id unit)) = f
  tensorHom_assoc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Obj}
    (f : Hom a₁ a₂) (g : Hom b₁ b₂) (h : Hom c₁ c₂),
    castEq (tensor_assoc a₁ b₁ c₁) (tensor_assoc a₂ b₂ c₂)
      (tensorHom (tensorHom f g) h) = tensorHom f (tensorHom g h)

/-- A braided strict monoidal category (Joyal–Street): a strict monoidal category
    equipped with a natural isomorphism `braid X Y : X ⊗ Y → Y ⊗ X` satisfying both
    Hexagon axioms. -/
structure BraidedMonCat where
  toMon : StrictMonCat.{u}
  braid : (X Y : toMon.Obj) → toMon.Hom (toMon.tensorObj X Y) (toMon.tensorObj Y X)
  braidInv : (X Y : toMon.Obj) → toMon.Hom (toMon.tensorObj Y X) (toMon.tensorObj X Y)
  braid_inv_left : ∀ X Y : toMon.Obj,
    toMon.comp (braidInv X Y) (braid X Y) = toMon.id (toMon.tensorObj X Y)
  braid_inv_right : ∀ X Y : toMon.Obj,
    toMon.comp (braid X Y) (braidInv X Y) = toMon.id (toMon.tensorObj Y X)
  braid_nat : ∀ {X X' Y Y' : toMon.Obj}
    (f : toMon.Hom X X') (g : toMon.Hom Y Y'),
    toMon.comp (braid X' Y') (toMon.tensorHom f g) =
      toMon.comp (toMon.tensorHom g f) (braid X Y)
  hexagon1 : ∀ X Y Z : toMon.Obj,
    braid X (toMon.tensorObj Y Z) =
      castEq rfl (toMon.tensor_assoc Y Z X).symm
        (toMon.comp
          (toMon.tensorHom (toMon.id Y) (braid X Z))
          (castEq (toMon.tensor_assoc X Y Z) (toMon.tensor_assoc Y X Z)
            (toMon.tensorHom (braid X Y) (toMon.id Z))))
  hexagon2 : ∀ X Y Z : toMon.Obj,
    braid (toMon.tensorObj X Y) Z =
      castEq rfl (toMon.tensor_assoc Z X Y)
        (toMon.comp
          (toMon.tensorHom (braid X Z) (toMon.id Y))
          (castEq (toMon.tensor_assoc X Y Z).symm (toMon.tensor_assoc X Z Y).symm
            (toMon.tensorHom (toMon.id X) (braid Y Z))))

/-- A braided monoidal category is symmetric if the double braiding is the identity. -/
def IsSymmetric (B : BraidedMonCat.{u}) : Prop :=
  ∀ X Y : B.toMon.Obj,
    B.toMon.comp (B.braid Y X) (B.braid X Y) = B.toMon.id (B.toMon.tensorObj X Y)

/-- An associative unital algebra (monoid) object in a strict monoidal category `M`. -/
structure AlgObj (M : StrictMonCat.{u}) where
  car : M.Obj
  mul : M.Hom (M.tensorObj car car) car
  eta : M.Hom M.unit car
  mul_assoc : M.comp mul (M.tensorHom mul (M.id car)) =
    M.comp mul (castEq (M.tensor_assoc car car car).symm rfl (M.tensorHom (M.id car) mul))
  mul_unit_left : M.comp mul (M.tensorHom eta (M.id car)) =
    castEq (M.tensor_unit_left car).symm rfl (M.id car)
  mul_unit_right : M.comp mul (M.tensorHom (M.id car) eta) =
    castEq (M.tensor_unit_right car).symm rfl (M.id car)

/-- A homomorphism of algebra objects in `M`. -/
structure AlgHom {M : StrictMonCat.{u}} (A B : AlgObj M) where
  hom : M.Hom A.car B.car
  map_mul : M.comp hom A.mul = M.comp B.mul (M.tensorHom hom hom)
  map_eta : M.comp hom A.eta = B.eta

/-- An algebra object `A` in a braided monoidal category `B` is braided-commutative
    if `μ ∘ β_{A,A} = μ`. -/
def IsBraidedComm {B : BraidedMonCat.{u}} (A : AlgObj B.toMon) : Prop :=
  B.toMon.comp A.mul (B.braid A.car A.car) = A.mul

/-- The middle-four interchange isomorphism
    `(A₁ ⊗ A₂) ⊗ (A₁ ⊗ A₂) → (A₁ ⊗ A₁) ⊗ (A₂ ⊗ A₂)` induced by `braid A₂ A₁`. -/
def middleSwap (B : BraidedMonCat.{u}) (X₁ X₂ Y₁ Y₂ : B.toMon.Obj) :
    B.toMon.Hom
      (B.toMon.tensorObj (B.toMon.tensorObj X₁ X₂) (B.toMon.tensorObj Y₁ Y₂))
      (B.toMon.tensorObj (B.toMon.tensorObj X₁ Y₁) (B.toMon.tensorObj X₂ Y₂)) :=
  castEq
    (B.toMon.tensor_assoc X₁ X₂ (B.toMon.tensorObj Y₁ Y₂)).symm
    (B.toMon.tensor_assoc X₁ Y₁ (B.toMon.tensorObj X₂ Y₂)).symm
    (B.toMon.tensorHom (B.toMon.id X₁)
      (castEq
        (B.toMon.tensor_assoc X₂ Y₁ Y₂)
        (B.toMon.tensor_assoc Y₁ X₂ Y₂)
        (B.toMon.tensorHom (B.braid X₂ Y₁) (B.toMon.id Y₂))))

/-- Multiplication on the braided tensor product `A₁ ⊗_β A₂` of two algebras. -/
def braidedTensorMul (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    B.toMon.Hom
      (B.toMon.tensorObj (B.toMon.tensorObj A₁.car A₂.car) (B.toMon.tensorObj A₁.car A₂.car))
      (B.toMon.tensorObj A₁.car A₂.car) :=
  B.toMon.comp (B.toMon.tensorHom A₁.mul A₂.mul) (middleSwap B A₁.car A₂.car A₁.car A₂.car)

/-- Unit on the braided tensor product `A₁ ⊗_β A₂` of two algebras. -/
def braidedTensorEta (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    B.toMon.Hom B.toMon.unit (B.toMon.tensorObj A₁.car A₂.car) :=
  castEq (B.toMon.tensor_unit_left B.toMon.unit) rfl (B.toMon.tensorHom A₁.eta A₂.eta)

/-- Canonical left inclusion `ι₁ : A₁ → A₁ ⊗_β A₂` given by `id_{A₁} ⊗ η₂`. -/
def braidedInl (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    B.toMon.Hom A₁.car (B.toMon.tensorObj A₁.car A₂.car) :=
  castEq (B.toMon.tensor_unit_right A₁.car) rfl (B.toMon.tensorHom (B.toMon.id A₁.car) A₂.eta)

/-- Canonical right inclusion `ι₂ : A₂ → A₁ ⊗_β A₂` given by `η₁ ⊗ id_{A₂}`. -/
def braidedInr (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon) :
    B.toMon.Hom A₂.car (B.toMon.tensorObj A₁.car A₂.car) :=
  castEq (B.toMon.tensor_unit_left A₂.car) rfl (B.toMon.tensorHom A₁.eta (B.toMon.id A₂.car))

/-- Main theorem on braided monoidal categories as generalized braided schemes (`mo-453368`):
1. **Joyal–Street unit-braiding coherence**: for every `B : BraidedMonCat.{u}` and `X : B.toMon.Obj`,
   `braid X 1 = id X` and `braid 1 X = id X` (up to the strict unit equalities).
2. **Yang–Baxter / braid group `B₃` relation**: for every `B` and `X, Y, Z : B.toMon.Obj`,
   `(β_{Y,Z} ⊗ id_X) ∘ (id_Y ⊗ β_{X,Z}) ∘ (β_{X,Y} ⊗ id_Z) =
    (id_Z ⊗ β_{X,Y}) ∘ (β_{X,Z} ⊗ id_Y) ∘ (id_X ⊗ β_{Y,Z})`.
3. **Braided tensor product of algebras & symmetric closure**: for every `B` and `A₁, A₂ : AlgObj B.toMon`,
   `(A₁.car ⊗ A₂.car, braidedTensorMul B A₁ A₂, braidedTensorEta B A₁ A₂)` forms an
   algebra object `A₁₂ : AlgObj B.toMon`, `braidedInl` and `braidedInr` are algebra
   homomorphisms satisfying the braided commutation law
   `μ_{12} ∘ (ι₂ ⊗ ι₁) = μ_{12} ∘ (ι₁ ⊗ ι₂) ∘ β_{A₂,A₁}`, and if `IsSymmetric B`,
   `IsBraidedComm A₁`, and `IsBraidedComm A₂`, then `IsBraidedComm A₁₂`.
4. **Non-symmetric braided witness**: there exists a concrete `B : BraidedMonCat.{0}`
   such that `¬ IsSymmetric B`, witnessed by an object `X` whose double braiding
   `β_{X,X} ∘ β_{X,X} ≠ id_{X ⊗ X}` while its 4th power equals `id_{X ⊗ X}`.
5. **Non-trivial symmetric witness**: there exists a concrete `B : BraidedMonCat.{0}`
   such that `IsSymmetric B` holds, yet there is an object `X` with `β_{X,X} ≠ id_{X ⊗ X}`. -/
theorem main :
    (∀ (B : BraidedMonCat.{u}) (X : B.toMon.Obj),
      castEq (B.toMon.tensor_unit_right X) (B.toMon.tensor_unit_left X) (B.braid X B.toMon.unit) =
        B.toMon.id X ∧
      castEq (B.toMon.tensor_unit_left X) (B.toMon.tensor_unit_right X) (B.braid B.toMon.unit X) =
        B.toMon.id X) ∧
    (∀ (B : BraidedMonCat.{u}) (X Y Z : B.toMon.Obj),
      B.toMon.comp
        (B.toMon.tensorHom (B.braid Y Z) (B.toMon.id X))
        (castEq (B.toMon.tensor_assoc X Y Z).symm (B.toMon.tensor_assoc Y Z X).symm
          (B.toMon.comp
            (B.toMon.tensorHom (B.toMon.id Y) (B.braid X Z))
            (castEq (B.toMon.tensor_assoc X Y Z) (B.toMon.tensor_assoc Y X Z)
              (B.toMon.tensorHom (B.braid X Y) (B.toMon.id Z))))) =
      B.toMon.comp
        (castEq (B.toMon.tensor_assoc Z X Y).symm (B.toMon.tensor_assoc Z Y X).symm
          (B.toMon.tensorHom (B.toMon.id Z) (B.braid X Y)))
        (B.toMon.comp
          (B.toMon.tensorHom (B.braid X Z) (B.toMon.id Y))
          (castEq (B.toMon.tensor_assoc X Y Z).symm (B.toMon.tensor_assoc X Z Y).symm
            (B.toMon.tensorHom (B.toMon.id X) (B.braid Y Z))))) ∧
    (∀ (B : BraidedMonCat.{u}) (A₁ A₂ : AlgObj B.toMon),
      ∃ A₁₂ : AlgObj B.toMon,
        A₁₂.car = B.toMon.tensorObj A₁.car A₂.car ∧
        (∃ (h₁ : AlgHom A₁ A₁₂) (h₂ : AlgHom A₂ A₁₂),
          HEq h₁.hom (braidedInl B A₁ A₂) ∧
          HEq h₂.hom (braidedInr B A₁ A₂) ∧
          B.toMon.comp A₁₂.mul (B.toMon.tensorHom h₂.hom h₁.hom) =
            B.toMon.comp (B.toMon.comp A₁₂.mul (B.toMon.tensorHom h₁.hom h₂.hom))
              (B.braid A₂.car A₁.car)) ∧
        HEq A₁₂.mul (braidedTensorMul B A₁ A₂) ∧
        HEq A₁₂.eta (braidedTensorEta B A₁ A₂) ∧
        (IsSymmetric B → IsBraidedComm A₁ → IsBraidedComm A₂ → IsBraidedComm A₁₂)) ∧
    (∃ (B : BraidedMonCat.{0}) (X : B.toMon.Obj),
      ¬ IsSymmetric B ∧
      let d := B.toMon.comp (B.braid X X) (B.braid X X)
      d ≠ B.toMon.id (B.toMon.tensorObj X X) ∧
      B.toMon.comp d d = B.toMon.id (B.toMon.tensorObj X X)) ∧
    (∃ (B : BraidedMonCat.{0}) (X : B.toMon.Obj),
      IsSymmetric B ∧
      B.braid X X ≠ B.toMon.id (B.toMon.tensorObj X X)) := by
  sorry

end OMA.S_mo_453368
