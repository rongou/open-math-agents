import Mathlib

/-!
# Are there infinite versions of sporadic groups?

Source: https://mathoverflow.net/questions/263889
Credit: @Eloitor

The author asks for some sporadic group to be the only finite member of
an infinite family of groups, explicitly allowing nonsimple infinite members.
We give an affirmative answer via the suggested Mathieu / Steiner system
construction. Take the full automorphism groups of all nontrivial
flag-transitive Steiner systems S(5, 6, X), with no finiteness condition on X.

* Huber, A Census of Highly Symmetric Combinatorial Designs, Main Theorem 1
  (https://arxiv.org/abs/math/0702872). For block size six the only finite
  case is the small Witt design, with group M₁₂.
* Evans, Block transitive Steiner systems with more than one point orbit,
  Corollary 2 and the proof of Theorem 1
  (https://www.ma.imperial.ac.uk/~dmevans/steiner.pdf). With t = 5, k = 6
  and one colour, every block is strong and any bijection between blocks
  extends to an automorphism. This gives flag transitivity.
  To see why infinitely many group types arise, include the acting group
  as a second sort. The design, faithful action and flag transitivity are
  first order, so compactness gives arbitrarily large point sets.
  Point transitivity then gives arbitrarily large full automorphism groups.
-/

namespace OMA.S_mo_263889

open scoped Pointwise

/-- All point permutations preserving the collection of blocks setwise. -/
def aut {X : Type} (B : Set (Set X)) : Subgroup (Equiv.Perm X) :=
  MulAction.stabilizer (Equiv.Perm X) B

/-- Each five points lie in a unique hexad, and all incident point-block
pairs are equivalent under a symmetry of the design. -/
def IsDesign {X : Type} (B : Set (Set X)) : Prop :=
  6 < (Set.univ : Set X).encard ∧
  (∀ b ∈ B, b.encard = 6) ∧
  (∀ s : Set X, s.encard = 5 → ∃! b, b ∈ B ∧ s ⊆ b) ∧
  ∀ b ∈ B, ∀ x ∈ b, ∀ c ∈ B, ∀ y ∈ c,
    ∃ σ ∈ aut B, σ x = y ∧ σ '' b = c

/-- ATLAS generators in the degree 12a permutation representation, relabelled
from 1,…,12 to 0,…,11. See https://brauer.maths.qmul.ac.uk/Atlas/v3/permrep/M12G1-p12aB0 -/
def mathieu12 : Subgroup (Equiv.Perm (Fin 12)) :=
  let τ : Fin 12 → Fin 12 → Equiv.Perm (Fin 12) := Equiv.swap
  let a := τ 0 3 * τ 2 9 * τ 4 10 * τ 5 11
  let b := (τ 0 7 * τ 7 8) * (τ 1 2 * τ 2 3) *
    (τ 4 11 * τ 11 10) * (τ 5 9 * τ 9 6)
  Subgroup.closure {a, b}

/-- M₁₂ occurs, every finite group in the family is isomorphic to it,
and infinitely many pairwise nonisomorphic infinite groups occur. -/
theorem main :
    (∃ B : Set (Set (Fin 12)), IsDesign B ∧ Nonempty (↥(aut B) ≃* ↥mathieu12)) ∧
    (∀ (X : Type) (B : Set (Set X)), IsDesign B → Finite ↥(aut B) →
      Nonempty (↥(aut B) ≃* ↥mathieu12)) ∧
    (∃ (X : ℕ → Type) (B : ∀ i, Set (Set (X i))),
      (∀ i, IsDesign (B i) ∧ Infinite ↥(aut (B i))) ∧
      Pairwise (fun i j => ¬ Nonempty (↥(aut (B i)) ≃* ↥(aut (B j))))) := by
  sorry

end OMA.S_mo_263889
