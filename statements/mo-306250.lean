import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Gelfand's criterion for commutativity of `K`-bi-invariant convolution

Source: https://mathoverflow.net/questions/306250 (comment 1 on the question).
Credit: @yhay81

A comment on the question notes that for a symmetric pair `(G, K)`, the convolution
algebra of `K`-bi-invariant functions on `G` is commutative. Here we formalize the
finite-group version of Gelfand's criterion: for any finite group `G`, subgroup `K ≤ G`,
and commutative ring `R`, define `IsBiInvariant K f` by
`∀ k₁ k₂ : K, ∀ g : G, f (k₁.val * g * k₂.val) = f g`, and convolution by
`conv f h x = ∑ y : G, f y * h (y⁻¹ * x)`. Then:
1. `K`-bi-invariant functions are closed under pointwise addition, `R`-scalar
   multiplication, and convolution.
2. If every double coset is self-inverse (`∀ g : G, ∃ k₁ k₂ : K, g⁻¹ = k₁.val * g * k₂.val`),
   then convolution of `K`-bi-invariant functions is commutative (`conv f h = conv h f`).

Not stated here: the main question's inquiry relating Lie group characters to zonal
spherical functions on compact Riemannian symmetric spaces.
-/

namespace OMA.S_mo_306250

/-- A function `f : G → R` is `K`-bi-invariant if `f (k₁ * g * k₂) = f g` for all `k₁, k₂ ∈ K`. -/
def IsBiInvariant {G : Type} [Group G] {R : Type} (K : Subgroup G) (f : G → R) : Prop :=
  ∀ (k₁ k₂ : K) (g : G), f (k₁.val * g * k₂.val) = f g

/-- Convolution `(f ⋆ h)(x) = ∑ y : G, f y * h (y⁻¹ * x)` on a finite group `G`. -/
def conv {G : Type} [Group G] [Fintype G] {R : Type} [CommRing R] (f h : G → R) (x : G) : R :=
  ∑ y : G, f y * h (y⁻¹ * x)

theorem main : ∀ (G : Type) [Group G] [Fintype G] (K : Subgroup G) (R : Type) [CommRing R],
    (∀ f h : G → R, IsBiInvariant K f → IsBiInvariant K h →
      IsBiInvariant K (fun x => f x + h x) ∧
      (∀ r : R, IsBiInvariant K (fun x => r * f x)) ∧
      IsBiInvariant K (conv f h)) ∧
    ((∀ g : G, ∃ k₁ k₂ : K, g⁻¹ = k₁.val * g * k₂.val) →
      ∀ f h : G → R, IsBiInvariant K f → IsBiInvariant K h → conv f h = conv h f) := by
  sorry

end OMA.S_mo_306250
