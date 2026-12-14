import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card

/-!
# Quadratic refinements of symmetric bicharacters on finite abelian groups

Source: https://mathoverflow.net/questions/403119 (question body: "a quadratic
refinement q : A → U(1) of ⟨,⟩, i.e. a quadratic function such that
q(a₁ a₂) / (q(a₁) q(a₂)) = ⟨a₁, a₂⟩ ... When A has odd order, there is a
unique quadratic refinement ... In general, the quadratic refinements form a
torsor for hom(A, ℤ/2)").

For a finite additive abelian group `A` and a symmetric bicharacter
`b : A → A → Circle`, a quadratic refinement is a map `q : A → Circle` with
`q 0 = 1`, `∀ a, q (-a) = q a`, and
`∀ a₁ a₂, q (a₁ + a₂) * (q a₁)⁻¹ * (q a₂)⁻¹ = b a₁ a₂`. We prove:
1. the ratio of any two quadratic refinements of `b` is a homomorphism
   `A → Circle` of order dividing `2`;
2. multiplying a quadratic refinement by any homomorphism `χ : A → Circle` of
   order dividing `2` yields another quadratic refinement;
3. when `Odd (Fintype.card A)`, there is a unique quadratic refinement of `b`.

Credit: @yhay81

Not stated: stable `ℤ/2`-cohomology classes of the orthogonal groups
`O(A, ⟨,⟩)` and `O(A, q)`.
-/

namespace OMA.S_mo_403119

/-- A symmetric bicharacter `b : A × A → Circle` on an additive abelian group `A`. -/
def IsSymmBicharacter {A : Type} [AddCommGroup A] (b : A → A → Circle) : Prop :=
  (∀ x y z : A, b (x + y) z = b x z * b y z) ∧
  (∀ x y : A, b x y = b y x)

/-- A quadratic refinement `q : A → Circle` of a bicharacter `b`. -/
def IsQuadRefinement {A : Type} [AddCommGroup A] (b : A → A → Circle) (q : A → Circle) : Prop :=
  q 0 = 1 ∧ (∀ a : A, q (-a) = q a) ∧
  (∀ a₁ a₂ : A, q (a₁ + a₂) * (q a₁)⁻¹ * (q a₂)⁻¹ = b a₁ a₂)

/-- Torsor action of `Hom(A, ℤ/2)` on quadratic refinements, and uniqueness and
existence of a quadratic refinement when `|A|` is odd. -/
theorem main :
    ∀ (A : Type) [AddCommGroup A] [Fintype A] (b : A → A → Circle),
      IsSymmBicharacter b →
      (∀ q₁ q₂ : A → Circle, IsQuadRefinement b q₁ → IsQuadRefinement b q₂ →
        (∀ a₁ a₂ : A, (q₁ (a₁ + a₂) * (q₂ (a₁ + a₂))⁻¹) =
          (q₁ a₁ * (q₂ a₁)⁻¹) * (q₁ a₂ * (q₂ a₂)⁻¹)) ∧
        (∀ a : A, (q₁ a * (q₂ a)⁻¹) ^ 2 = 1)) ∧
      (∀ (q χ : A → Circle), IsQuadRefinement b q →
        (∀ a₁ a₂ : A, χ (a₁ + a₂) = χ a₁ * χ a₂) →
        (∀ a : A, χ a ^ 2 = 1) →
        IsQuadRefinement b (fun a => q a * χ a)) ∧
      (Odd (Fintype.card A) → ∃! q : A → Circle, IsQuadRefinement b q) := by
  sorry

end OMA.S_mo_403119
