import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# A generalization of the notion of induced representation

Source: https://mathoverflow.net/questions/258659 (question body: the induced representation
cocycle `σ(t) * a * σ(t * φ(a))⁻¹ ∈ ker φ` for a group homomorphism `φ : G →* F` with section
`σ : F → G`, and the dual-number multiplication `(A₀, A₁) * (B₀, B₁) = (A₀ B₀, A₀ B₁ + A₁ B₀)`
on `B × B`).
Credit: @yhay81

We state two foundational algebraic properties from the construction:
1. For any ring `B`, the dual-number multiplication `dualMul (x y : B × B) := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)`
   is associative, has two-sided identity `(1, 0)`, distributes over componentwise addition on both
   sides, and satisfies `dualMul (0, 1) (0, 1) = (0, 0)`.
2. For any groups `G`, `F`, homomorphism `φ : G →* F`, and section `σ : F → G` with
   `∀ t, φ (σ t) = t`, the element `cocycle φ σ t a := σ t * a * (σ (t * φ a))⁻¹` lies in `φ.ker`
   and satisfies the cocycle identity
   `cocycle φ σ t (a * b) = cocycle φ σ t a * cocycle φ σ (t * φ a) b`.

Not stated here: generalizing induced representations to Hilbert space representations valued in
the dual-number algebra `B(X)^2`.
-/

namespace OMA.S_mo_258659

/-- Dual-number (square-zero extension) multiplication on `B × B`. -/
def dualMul {B : Type} [Ring B] (x y : B × B) : B × B :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1)

/-- The induced-representation cocycle associated to `φ : G →* F` and a section `σ : F → G`. -/
def cocycle {G F : Type} [Group G] [Group F] (φ : G →* F) (σ : F → G) (t : F) (a : G) : G :=
  σ t * a * (σ (t * φ a))⁻¹

theorem main :
    (∀ (B : Type) [Ring B],
      (∀ x y z : B × B, dualMul (dualMul x y) z = dualMul x (dualMul y z)) ∧
      (∀ x : B × B, dualMul (1, 0) x = x ∧ dualMul x (1, 0) = x) ∧
      (∀ x y z : B × B,
        dualMul x (y.1 + z.1, y.2 + z.2) =
          ((dualMul x y).1 + (dualMul x z).1, (dualMul x y).2 + (dualMul x z).2)) ∧
      (∀ x y z : B × B,
        dualMul (x.1 + y.1, x.2 + y.2) z =
          ((dualMul x z).1 + (dualMul y z).1, (dualMul x z).2 + (dualMul y z).2)) ∧
      dualMul (0, (1 : B)) (0, 1) = (0, 0)) ∧
    (∀ (G F : Type) [Group G] [Group F] (φ : G →* F) (σ : F → G),
      (∀ t : F, φ (σ t) = t) →
      (∀ (t : F) (a : G), cocycle φ σ t a ∈ φ.ker) ∧
      (∀ (t : F) (a b : G),
        cocycle φ σ t (a * b) = cocycle φ σ t a * cocycle φ σ (t * φ a) b)) := by
  sorry

end OMA.S_mo_258659
