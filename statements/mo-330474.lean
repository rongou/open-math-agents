import Mathlib

/-!
# Self-similarity of the square lattice
The question states that ℤ² is self-similar. For every nonzero lattice
vector (a,b), the integer matrix [[a,-b],[b,a]] sends (1,0) to (a,b),
scales all squared lengths by a²+b², is injective, and has no shorter
nonzero image. This gives the asserted rotated, dilated sublattice.
Source: https://mathoverflow.net/questions/330474
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_330474

theorem main : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
    (∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2)) ∧
    (∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
      a^2+b^2 ≤ (a*m-b*n)^2+(b*m+a*n)^2) ∧
    (∀ m n : ℤ, a*m-b*n=0 → b*m+a*n=0 → m=0 ∧ n=0) := by sorry

end OMA.S_mo_330474