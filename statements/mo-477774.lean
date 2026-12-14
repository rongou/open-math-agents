import Mathlib.CategoryTheory.Category.Basic

/-! # Category of sets and partial bijections with inverse-category dagger structure
Source: https://mathoverflow.net/questions/477774 (question body, third paragraph)

The question proposes modeling `𝔽_1`-representations of a quiver `Q` as diagrams
in the category of sets and partial bijections, where a morphism from `X` to `Y`
is a bijection between a subset of `X` and a subset of `Y`.

We represent a partial bijection from `X` to `Y` as a functional and injective
binary relation `R : X → Y → Prop` (`ParBij X Y`), define identity, relational
composition, and relational converse `dagger`, and prove:
1. `ParBij` satisfies the category axioms (`id_comp`, `comp_id`, `assoc`).
2. `dagger` is an involutive contravariant dagger structure:
   `(R†)† = R`, `id† = id`, and `(R ≫ S)† = S† ≫ R†`.
3. `ParBij` satisfies the inverse-category (von Neumann regular) identity
   `R ≫ R† ≫ R = R` and idempotents `R ≫ R†` and `S ≫ S†` commute.

Credit: @yhay81

Not stated: quiver representations over `𝔽_1`, Hall algebras, Kostant partition
functions, or the type `A` vs type `D_4` comparison.
-/
namespace OMA.S_mo_477774

structure ParBij (X Y : Type) where
  rel : X → Y → Prop
  functional : ∀ x y₁ y₂, rel x y₁ → rel x y₂ → y₁ = y₂
  injective : ∀ x₁ x₂ y, rel x₁ y → rel x₂ y → x₁ = x₂

def pbId (X : Type) : ParBij X X where
  rel := (· = ·)
  functional := fun _ _ _ h1 h2 => h1.symm.trans h2
  injective := fun _ _ _ h1 h2 => h1.trans h2.symm

def pbComp {X Y Z : Type} (R : ParBij X Y) (S : ParBij Y Z) : ParBij X Z where
  rel x z := ∃ y, R.rel x y ∧ S.rel y z
  functional := fun x z₁ z₂ ⟨y₁, h1, h1'⟩ ⟨y₂, h2, h2'⟩ => by
    have hy : y₁ = y₂ := R.functional x y₁ y₂ h1 h2
    subst hy
    exact S.functional y₁ z₁ z₂ h1' h2'
  injective := fun x₁ x₂ z ⟨y₁, h1, h1'⟩ ⟨y₂, h2, h2'⟩ => by
    have hy : y₁ = y₂ := S.injective y₁ y₂ z h1' h2'
    subst hy
    exact R.injective x₁ x₂ y₁ h1 h2

def pbDagger {X Y : Type} (R : ParBij X Y) : ParBij Y X where
  rel y x := R.rel x y
  functional := fun y x₁ x₂ h1 h2 => R.injective x₁ x₂ y h1 h2
  injective := fun y₁ y₂ x h1 h2 => R.functional x y₁ y₂ h1 h2

theorem main :
    (∀ (X Y : Type) (R : ParBij X Y), pbComp (pbId X) R = R) ∧
    (∀ (X Y : Type) (R : ParBij X Y), pbComp R (pbId Y) = R) ∧
    (∀ (W X Y Z : Type) (R : ParBij W X) (S : ParBij X Y) (T : ParBij Y Z),
      pbComp (pbComp R S) T = pbComp R (pbComp S T)) ∧
    (∀ (X Y : Type) (R : ParBij X Y), pbDagger (pbDagger R) = R) ∧
    (∀ (X : Type), pbDagger (pbId X) = pbId X) ∧
    (∀ (X Y Z : Type) (R : ParBij X Y) (S : ParBij Y Z),
      pbDagger (pbComp R S) = pbComp (pbDagger S) (pbDagger R)) ∧
    (∀ (X Y : Type) (R : ParBij X Y),
      pbComp (pbComp R (pbDagger R)) R = R) ∧
    (∀ (X Y Z : Type) (R : ParBij X Y) (S : ParBij X Z),
      pbComp (pbComp R (pbDagger R)) (pbComp S (pbDagger S)) =
        pbComp (pbComp S (pbDagger S)) (pbComp R (pbDagger R))) := by
  sorry

end OMA.S_mo_477774
