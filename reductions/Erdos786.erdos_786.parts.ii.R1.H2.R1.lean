import OMAReductions.R_Erdos786_erdos_786_parts_ii_R1
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Reduction of the step `Erdos786.erdos_786.parts.ii.R1.H2`: split at the concrete density k = 1

The step asks, for every `k ≥ 1` and every large `N`, for a set `A ⊆ [1, N + 1]` of density at
least `(k - 1) / k` whose disjoint subsets with equal products have equal cardinalities. The
density requirement `(k - 1) * N ≤ k * A.card` is vacuous exactly at `k = 1`: it reads
`0 ≤ A.card`. So the step splits into:

* `H1` (the concrete case `k = 1`, with the vacuous density bound dropped): for every `N` there
  is `A ⊆ [1, N + 1]` such that disjoint `a, b ⊆ A` with `a.prod id = b.prod id` have equal
  cardinalities. This case is attackable in full: take `A` the powers of two up to `N + 1`. A
  product of a subset of distinct powers of two is `2 ^ (sum of exponents)`, and distinct finite
  sets of distinct powers of two have distinct subset sums (uniqueness of binary representation),
  so equal products force `a = b` and a fortiori `a.card = b.card`.
* `H2` (the open core `k ≥ 2`): the same statement with the genuine density requirement
  `(k - 1) * N ≤ k * A.card`, for every `k ≥ 2`. This is where the problem stays open; the
  powers-of-two witness has only `log₂ N + 1` elements and no known construction beats the
  trivial density for `k ≥ 2`.

`main` assembles the two cases by an honest case analysis on `k` (`k = 1` versus `2 ≤ k`),
discharging the vacuous density bound at `k = 1` and applying the open core at `k ≥ 2`.
-/

namespace OMA.R_Erdos786_erdos_786_parts_ii_R1_H2_R1

/-- The concrete case `k = 1`: for every `N` there is a set `A ⊆ [1, N + 1]` (the density bound
`(1 - 1) * N ≤ 1 * A.card` is vacuous and is dropped) such that disjoint subsets `a, b ⊆ A` with
equal products have equal cardinalities. Witness: the powers of two up to `N + 1`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ A : Finset ℕ,
    (∀ x ∈ A, 1 ≤ x ∧ x ≤ N + 1) ∧
    ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id → a.card = b.card

/-- The open core `k ≥ 2`: for every `k ≥ 2` and every large enough `N` there is a set
`A ⊆ [1, N + 1]` of density at least `(k - 1) / k` such that disjoint subsets `a, b ⊆ A` with
equal products have equal cardinalities. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, 1 ≤ x ∧ x ≤ N + 1) ∧
      (k - 1) * N ≤ k * A.card ∧
      ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id → a.card = b.card

theorem main : H1 → H2 → OMA.R_Erdos786_erdos_786_parts_ii_R1.H2 := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨0, fun N _ => ?_⟩
    obtain ⟨A, hA, hprod⟩ := h1 N
    exact ⟨A, hA, by simp, hprod⟩
  · have hk2 : 2 ≤ k := by omega
    exact h2 k hk2

end OMA.R_Erdos786_erdos_786_parts_ii_R1_H2_R1