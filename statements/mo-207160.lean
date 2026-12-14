import Mathlib

/-!
# Automorphisms of Grothendieck rings coming from fusion categories

Source: https://mathoverflow.net/questions/207160
Credit: @pankajarm

What is stated: the pointed case that the asker raises in the question, namely the claim
that a pointed fusion category (Grothendieck ring the based ring Z[G] of a finite group G)
having a non-self-dual simple object never has trivial based-ring automorphism group.
The based ring Z[G] has basis G, structure constants N x y z = 1 if x * y = z and 0
otherwise, and the dual of the basis element g is g⁻¹. A based-ring automorphism is a
permutation phi of the basis fixing the unit with N x y z = N (phi x) (phi y) (phi z) for all
x, y, z. The theorem: for every finite group G with an element g such that g⁻¹ ≠ g, there is
a based-ring automorphism of Z[G] different from the identity.
Reading choices: the based ring of a pointed fusion category is identified with Z[G] for the
group G of isomorphism classes of simple objects, as the asker does; automorphisms are taken
exactly as defined in the question (unit-fixing basis permutations preserving all N).
Asks left out: the general (non-pointed) question of when the automorphism group can be
trivial is not covered; only the pointed case the asker discusses.
How it is settled: proved; if G is abelian, inversion is a nontrivial automorphism, otherwise
conjugation by an element not in the center is.
-/

namespace OMA.S_mo_207160

open Classical in
/-- Structure constants of the based ring Z[G]. -/
noncomputable def N {G : Type} [Group G] (x y z : G) : ℕ := if x * y = z then 1 else 0

/-- Based-ring automorphisms of Z[G]: unit-fixing basis permutations preserving all N. -/
def IsBasedAut {G : Type} [Group G] (φ : Equiv.Perm G) : Prop :=
  φ 1 = 1 ∧ ∀ x y z : G, N x y z = N (φ x) (φ y) (φ z)

theorem main : ∀ (G : Type) [Group G] [Fintype G], (∃ g : G, g⁻¹ ≠ g) →
    ∃ φ : Equiv.Perm G, IsBasedAut φ ∧ φ ≠ 1 := by sorry

end OMA.S_mo_207160
