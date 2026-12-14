import Mathlib

/-!
# Cohen–Macaulayness of the bounded coset poset in Boolean rank two

Source: https://mathoverflow.net/questions/247486
Asker: Sebastien Palcoux
Credit: @evnsnclr

For every finite group G and subgroup H whose interval [H,G] is Boolean of
rank two, the bounded coset poset of that interval is Cohen–Macaulay.
This is the rank-two assertion in the question's remark, proved in Balodi
and Palcoux, Corollary 4.18 in the final version.
https://arxiv.org/html/1604.06765#S4.Thmlemma18

The opening sentence specifies right cosets Kg, ordered by inclusion, with
the empty set as bottom and G as top. In the subgroup lattice of G the
upper endpoint is the full subgroup. The remark's rank-two condition
means that the interval is order-isomorphic to the subsets of a
two-element set, ordered by inclusion.

The question's Cohen–Macaulay condition uses the convention in Section 2.3
of its cited paper. The poset is bounded with all maximal chains of equal
length, and the order complex of every open interval has zero reduced
homology over ℂ below its dimension. A chain with n vertices has degree
n − 1 in the augmented chain complex. This includes the empty chain in
degree −1. The existence of a chain with n + 1 vertices means degree n − 1
is below the dimension.

For the numerical controls, right cosets were enumerated and augmented
boundary ranks computed over ℚ. These ranks agree over ℂ because the
matrices have integer entries. The tests used the trivial subgroup of C₆,
the order-two subgroup of C₁₂, and the subgroups D₈ and S₃ of GL(3,2).
All maximal chains had four vertices, and all open intervals had vanishing
reduced homology below their dimension. In degree one the reduced Betti
numbers of the proper parts were 2, 2, 8 and 15 respectively. The C₆ result
matches the two circles in Section 4.2, the C₁₂ result matches the result
for its quotient C₆, and the last two match the dual Euler totients in
Section 4.3.
A bounded poset with two disjoint edges in its proper part gave reduced
Betti number 1 in degree zero and failed the vanishing condition.

Not stated here: The general question remains open in the thread. The
group-complemented case, index bound and rank-three examples are separate
observations in the remark. The statement selects its rank-two assertion.
-/

namespace OMA.S_mo_247486

open scoped BigOperators Pointwise

/-- Subsets of G that are the empty set or a right coset of a subgroup above H. -/
abbrev BoundedCosetPoset {G : Type*} [Group G] (H : Subgroup G) :=
  {s : Set G // s = ∅ ∨ ∃ (K : Subgroup G) (_ : H ≤ K) (g : G),
    s = MulOpposite.op g • (K : Set G)}

/-- The chain module in degree n − 1, with chains oriented by the poset order. -/
abbrev OrderChains (P : Type*) [PartialOrder P] (n : ℕ) :=
  (Fin n ↪o P) →₀ ℂ

/-- The augmented simplicial boundary, given by alternating vertex deletions. -/
noncomputable def orderBoundary (P : Type*) [PartialOrder P] (n : ℕ) :
    OrderChains P (n + 1) →ₗ[ℂ] OrderChains P n :=
  Finsupp.linearCombination ℂ fun chain =>
    ∑ i : Fin (n + 1),
      Finsupp.single ((Fin.succAboveOrderEmb i).trans chain) ((-1 : ℂ) ^ i.val)

/-- The outgoing boundary of the empty-chain module is zero. -/
def IsCycle {P : Type*} [PartialOrder P] : (n : ℕ) → OrderChains P n → Prop
  | 0, _ => True
  | n + 1, z => orderBoundary P n z = 0

/-- Boundedness, purity and reduced homology vanishing on open intervals. -/
def IsCohenMacaulay (P : Type*) [PartialOrder P] [Finite P] : Prop :=
  (∃ lo hi : P, ∀ x : P, lo ≤ x ∧ x ≤ hi) ∧
  (∃ k : ℕ, ∀ s : Set P, IsMaxChain (· ≤ ·) s → Nat.card s = k) ∧
  ∀ (x y : P), x < y → ∀ n : ℕ,
    Nonempty (Fin (n + 1) ↪o Set.Ioo x y) →
    ∀ z : OrderChains (Set.Ioo x y) n, IsCycle n z →
      ∃ w : OrderChains (Set.Ioo x y) (n + 1), orderBoundary (Set.Ioo x y) n w = z

theorem main : ∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G),
    Nonempty (Set.Icc H (⊤ : Subgroup G) ≃o Finset (Fin 2)) →
    IsCohenMacaulay (BoundedCosetPoset H) := by
  sorry

end OMA.S_mo_247486

