import Mathlib.Logic.Basic

/-!
# Frobenius Monoids in Causal Theories (mo-281926)

We formalize the algebraic and categorical consequences of adjoining a monoid
structure that interacts with the copying-and-deleting comonoid structure of a
causal theory as a commutative Frobenius monoid, within a symmetric monoidal
category:

1. `SymmMonCat`: symmetric monoidal categories with explicit associator, unitors,
   and braiding, together with `CommFrobeniusMonoid` (combining a commutative
   monoid `(μ, η)` and a commutative comonoid `(Δ, ε)` via the Frobenius law).
2. **Self-duality (cup/cap and snake identities)**: every commutative Frobenius
   monoid `X` induces `cup = η ≫ Δ : I ⟶ X ⊗ X` and `cap = μ ≫ ε : X ⊗ X ⟶ I`
   satisfying both left and right zig-zag (snake) identities.
3. **Contravariant involutive transposition (Bayesian / dagger transpose)**:
   every morphism `f : X ⟶ Y` between Frobenius objects admits a transpose
   `f† : Y ⟶ X` satisfying `id† = id`, `(f ≫ g)† = g† ≫ f†`, and `(f†)† = f`.
4. **No-Go collapse under causality (discard preservation)**: if a Frobenius
   monoid `X` has a causal multiplication (`μ ≫ ε = (ε ⊗ ε) ≫ λ_I`), then
   `id_X = ε ≫ η`, so `X` collapses to the trivial monoidal unit `I` (`X ≅ I`).
   Thus adding a Frobenius monoid to a nontrivial causal theory necessarily
   introduces non-causal (post-selection / comparison) effects.
5. **Canonical nontrivial model (`Rel`)**: in the symmetric monoidal category of
   sets and relations, every type `X` carries a special commutative Frobenius
   monoid structure (`Δ ≫ μ = id_X`) whose Frobenius transpose coincides with
   relational converse `R† y x ↔ R x y`.
-/

namespace OMA.S_mo_281926

universe u

/-- A symmetric monoidal category with explicit structural isomorphisms. -/
structure SymmMonCat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    comp (tensorHom f₁ f₂) (tensorHom g₁ g₂) = tensorHom (comp f₁ g₁) (comp f₂ g₂)
  assoc : ∀ X Y Z, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z, Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv : ∀ X Y Z, comp (assoc X Y Z) (assocInv X Y Z) = id _
  inv_assoc : ∀ X Y Z, comp (assocInv X Y Z) (assoc X Y Z) = id _
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (tensorHom (tensorHom f g) h) (assoc Y₁ Y₂ Y₃) =
      comp (assoc X₁ X₂ X₃) (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X, Hom (tensorObj unit X) X
  leftUnitorInv : ∀ X, Hom X (tensorObj unit X)
  leftUnitor_inv : ∀ X, comp (leftUnitor X) (leftUnitorInv X) = id _
  inv_leftUnitor : ∀ X, comp (leftUnitorInv X) (leftUnitor X) = id _
  leftUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (tensorHom (id unit) f) (leftUnitor Y) = comp (leftUnitor X) f
  rightUnitor : ∀ X, Hom (tensorObj X unit) X
  rightUnitorInv : ∀ X, Hom X (tensorObj X unit)
  rightUnitor_inv : ∀ X, comp (rightUnitor X) (rightUnitorInv X) = id _
  inv_rightUnitor : ∀ X, comp (rightUnitorInv X) (rightUnitor X) = id _
  rightUnitor_nat : ∀ {X Y} (f : Hom X Y),
    comp (tensorHom f (id unit)) (rightUnitor Y) = comp (rightUnitor X) f
  triangle : ∀ X Y,
    comp (assoc X unit Y) (tensorHom (id X) (leftUnitor Y)) =
      tensorHom (rightUnitor X) (id Y)
  pentagon : ∀ W X Y Z,
    comp (tensorHom (assoc W X Y) (id Z))
      (comp (assoc W (tensorObj X Y) Z) (tensorHom (id W) (assoc X Y Z))) =
    comp (assoc (tensorObj W X) Y Z) (assoc W X (tensorObj Y Z))
  swap : ∀ X Y, Hom (tensorObj X Y) (tensorObj Y X)
  swap_swap : ∀ X Y, comp (swap X Y) (swap Y X) = id (tensorObj X Y)
  swap_nat : ∀ {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    comp (tensorHom f g) (swap Y₁ Y₂) = comp (swap X₁ X₂) (tensorHom g f)
  swap_leftUnitor : ∀ X, comp (swap X unit) (leftUnitor X) = rightUnitor X

/-- A commutative Frobenius monoid on an object `X` in a symmetric monoidal category `C`:
a commutative monoid `(μ, η)` and a commutative comonoid `(Δ, ε)` linked by the
Frobenius law. -/
structure CommFrobeniusMonoid (C : SymmMonCat.{u}) (X : C.Obj) where
  mul : C.Hom (C.tensorObj X X) X
  eta : C.Hom C.unit X
  comul : C.Hom X (C.tensorObj X X)
  eps : C.Hom X C.unit
  mul_comm : C.comp (C.swap X X) mul = mul
  mul_left_unit : C.comp (C.leftUnitorInv X) (C.comp (C.tensorHom eta (C.id X)) mul) = C.id X
  mul_right_unit : C.comp (C.rightUnitorInv X) (C.comp (C.tensorHom (C.id X) eta) mul) = C.id X
  comul_comm : C.comp comul (C.swap X X) = comul
  comul_left_counit : C.comp comul (C.comp (C.tensorHom eps (C.id X)) (C.leftUnitor X)) = C.id X
  comul_right_counit : C.comp comul (C.comp (C.tensorHom (C.id X) eps) (C.rightUnitor X)) = C.id X
  frobenius_left :
    C.comp (C.tensorHom (C.id X) comul) (C.comp (C.assocInv X X X) (C.tensorHom mul (C.id X))) =
      C.comp mul comul
  frobenius_right :
    C.comp (C.tensorHom comul (C.id X)) (C.comp (C.assoc X X X) (C.tensorHom (C.id X) mul)) =
      C.comp mul comul

/-- The cup morphism `I ⟶ X ⊗ X` of a Frobenius monoid. -/
def frobCup {C : SymmMonCat.{u}} {X : C.Obj} (F : CommFrobeniusMonoid C X) :
    C.Hom C.unit (C.tensorObj X X) :=
  C.comp F.eta F.comul

/-- The cap morphism `X ⊗ X ⟶ I` of a Frobenius monoid. -/
def frobCap {C : SymmMonCat.{u}} {X : C.Obj} (F : CommFrobeniusMonoid C X) :
    C.Hom (C.tensorObj X X) C.unit :=
  C.comp F.mul F.eps

/-- The Frobenius transpose (dagger / Bayesian transpose) `f† : Y ⟶ X` of `f : X ⟶ Y`. -/
def frobTranspose {C : SymmMonCat.{u}} {X Y : C.Obj}
    (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y)
    (f : C.Hom X Y) : C.Hom Y X :=
  C.comp (C.rightUnitorInv Y)
    (C.comp (C.tensorHom (C.id Y) (C.comp (frobCup FX) (C.tensorHom f (C.id X))))
      (C.comp (C.assocInv Y Y X)
        (C.comp (C.tensorHom (frobCap FY) (C.id X)) (C.leftUnitor X))))

/-- Causality (discard preservation) of the multiplication `μ` of a Frobenius monoid. -/
def IsCausalMul {C : SymmMonCat.{u}} {X : C.Obj} (F : CommFrobeniusMonoid C X) : Prop :=
  C.comp F.mul F.eps = C.comp (C.tensorHom F.eps F.eps) (C.leftUnitor C.unit)

/-- Causality (normalization) of the unit `η` of a Frobenius monoid. -/
def IsCausalUnit {C : SymmMonCat.{u}} {X : C.Obj} (F : CommFrobeniusMonoid C X) : Prop :=
  C.comp F.eta F.eps = C.id C.unit

/-- The symmetric monoidal category `Rel` of types and binary relations. -/
def relCat : SymmMonCat.{u} where
  Obj := Type u
  Hom X Y := X → Y → Prop
  id _ x y := x = y
  comp R S x z := ∃ y, R x y ∧ S y z
  id_comp R := by funext x z; apply propext; simp
  comp_id R := by funext x z; apply propext; simp
  comp_assoc R S T := by
    funext w z; apply propext
    exact ⟨fun ⟨y, ⟨x, h1, h2⟩, h3⟩ => ⟨x, h1, y, h2, h3⟩,
      fun ⟨x, h1, y, h2, h3⟩ => ⟨y, ⟨x, h1, h2⟩, h3⟩⟩
  unit := PUnit
  tensorObj X Y := X × Y
  tensorHom R S p q := R p.1 q.1 ∧ S p.2 q.2
  tensor_id _ _ := by funext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩; apply propext; simp
  tensor_comp R₁ S₁ R₂ S₂ := by
    funext ⟨x₁, x₂⟩ ⟨z₁, z₂⟩; apply propext
    exact ⟨fun ⟨⟨y₁, y₂⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨⟨y₁, h1, h3⟩, ⟨y₂, h2, h4⟩⟩,
      fun ⟨⟨y₁, h1, h3⟩, ⟨y₂, h2, h4⟩⟩ => ⟨⟨y₁, y₂⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩
  assoc _ _ _ p q := p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2
  assocInv _ _ _ p q := p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2
  assoc_inv _ _ _ := by funext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩; apply propext; simp [and_assoc]
  inv_assoc _ _ _ := by funext ⟨a, b, c⟩ ⟨a', b', c'⟩; apply propext; simp [and_assoc]
  assoc_nat f g h := by
    funext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩; apply propext
    constructor
    · rintro ⟨⟨⟨x, y⟩, z⟩, ⟨⟨hf, hg⟩, hh⟩, rfl, rfl, rfl⟩
      exact ⟨(a, b, c), ⟨rfl, rfl, rfl⟩, hf, hg, hh⟩
    · rintro ⟨⟨x, y, z⟩, ⟨rfl, rfl, rfl⟩, hf, hg, hh⟩
      exact ⟨((a', b'), c'), ⟨⟨hf, hg⟩, hh⟩, rfl, rfl, rfl⟩
  leftUnitor _ p x := p.2 = x
  leftUnitorInv _ x p := x = p.2
  leftUnitor_inv _ := by funext ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩; apply propext; simp
  inv_leftUnitor _ := by funext x y; apply propext; simp
  leftUnitor_nat f := by funext ⟨⟨⟩, x⟩ y; apply propext; simp
  rightUnitor _ p x := p.1 = x
  rightUnitorInv _ x p := x = p.1
  rightUnitor_inv _ := by funext ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩; apply propext; simp
  inv_rightUnitor _ := by funext x y; apply propext; simp
  rightUnitor_nat f := by funext ⟨x, ⟨⟩⟩ y; apply propext; simp
  triangle _ _ := by funext ⟨⟨x, ⟨⟩⟩, y⟩ ⟨x', y'⟩; apply propext; simp
  pentagon _ _ _ _ := by
    funext ⟨⟨⟨w, x⟩, y⟩, z⟩ ⟨w', x', y', z'⟩; apply propext
    simp [and_assoc]
  swap _ _ p q := p.1 = q.2 ∧ p.2 = q.1
  swap_swap _ _ := by funext ⟨x, y⟩ ⟨x', y'⟩; apply propext; simp
  swap_nat f g := by
    funext ⟨x₁, x₂⟩ ⟨y₂, y₁⟩; apply propext
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hf, hg⟩, rfl, rfl⟩; exact ⟨(x₂, x₁), ⟨rfl, rfl⟩, hg, hf⟩
    · rintro ⟨⟨a, b⟩, ⟨rfl, rfl⟩, hg, hf⟩; exact ⟨(y₁, y₂), ⟨hf, hg⟩, rfl, rfl⟩
  swap_leftUnitor _ := by funext ⟨x, ⟨⟩⟩ y; apply propext; simp

theorem main :
    (∀ (C : SymmMonCat.{u}) (X : C.Obj) (F : CommFrobeniusMonoid C X),
      C.comp (C.rightUnitorInv X)
        (C.comp (C.tensorHom (C.id X) (frobCup F))
          (C.comp (C.assocInv X X X)
            (C.comp (C.tensorHom (frobCap F) (C.id X)) (C.leftUnitor X)))) = C.id X ∧
      C.comp (C.leftUnitorInv X)
        (C.comp (C.tensorHom (frobCup F) (C.id X))
          (C.comp (C.assoc X X X)
            (C.comp (C.tensorHom (C.id X) (frobCap F)) (C.rightUnitor X)))) = C.id X) ∧
    (∀ (C : SymmMonCat.{u}) (X Y Z : C.Obj)
      (FX : CommFrobeniusMonoid C X) (FY : CommFrobeniusMonoid C Y)
      (FZ : CommFrobeniusMonoid C Z)
      (f : C.Hom X Y) (g : C.Hom Y Z),
      frobTranspose FX FX (C.id X) = C.id X ∧
      frobTranspose FX FZ (C.comp f g) =
        C.comp (frobTranspose FY FZ g) (frobTranspose FX FY f) ∧
      frobTranspose FY FX (frobTranspose FX FY f) = f) ∧
    (∀ (C : SymmMonCat.{u}) (X : C.Obj) (F : CommFrobeniusMonoid C X),
      IsCausalMul F →
      C.comp F.eps F.eta = C.id X ∧
      (IsCausalUnit F →
        C.comp F.eps F.eta = C.id X ∧ C.comp F.eta F.eps = C.id C.unit)) ∧
    (∃ F : ∀ X : Type u, CommFrobeniusMonoid relCat.{u} X,
      (∀ X : Type u, relCat.comp (F X).comul (F X).mul = relCat.id X) ∧
      (∀ (X Y : Type u) (R : X → Y → Prop) (y : Y) (x : X),
        frobTranspose (F X) (F Y) R y x ↔ R x y)) := by
  sorry

end OMA.S_mo_281926
