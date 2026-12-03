import Mathlib

/-!
# Commutativity of convolution over a finite group
MathOverflow question 125470 notes that L¹(G) is commutative exactly when G
is abelian. For a finite discrete group, finitely supported complex functions
are all functions, so we prove this equivalence for their convolution algebra
MonoidAlgebra ℂ G. This does not treat general locally compact groups or the
reduced group C*-algebra.

Source: https://mathoverflow.net/questions/125470
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_125470

theorem main : ∀ (G : Type) [Group G] [Fintype G],
    (∀ a b : MonoidAlgebra ℂ G, a*b=b*a) ↔ (∀ x y : G, x*y=y*x) := by sorry

end OMA.S_mo_125470