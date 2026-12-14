import Mathlib

/-!
# Facets of the chain polytope of a finite poset
Source: https://mathoverflow.net/questions/225732
The chain polytope `C(P)` of a finite poset `P` is the set of `g : P → ℝ` with `g ≥ 0` and
`g(p₁) + ... + g(pₙ) ≤ 1` for every chain `p₁ < ... < pₙ`. The asker wants a clean description of
its face structure. The claim below gives the facet structure in the form of an irredundant
inequality description:
1. `C(P)` is cut out by `g ≥ 0` and the inequalities of the *maximal* chains alone;
2. each facet candidate `{g ∈ C(P) | g p = 0}` and `{g ∈ C(P) | Σ_{p ∈ c} g p = 1}` (`c` a maximal
   chain) has affine dimension `|P| - 1`, i.e. is a genuine facet;
3. none of these inequalities is redundant (for each there is a point satisfying all the others
   and violating it), and the resulting `|P| + #(maximal chains)` facets are pairwise distinct.
-/

namespace OMA.S_mo_225732

/-- The chain polytope of a finite poset. -/
def chainPolytope (P : Type) [PartialOrder P] [Fintype P] : Set (P → ℝ) :=
  {g | (∀ p, 0 ≤ g p) ∧ ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → ∑ p ∈ c, g p ≤ 1}

theorem main : ∀ (P : Type) [PartialOrder P] [Fintype P] [Nonempty P],
    chainPolytope P = {g | (∀ p, 0 ≤ g p) ∧
        ∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ p ∈ c, g p ≤ 1} ∧
    (∀ p : P, Module.finrank ℝ
        (affineSpan ℝ {g | g ∈ chainPolytope P ∧ g p = 0}).direction = Fintype.card P - 1) ∧
    (∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → Module.finrank ℝ
        (affineSpan ℝ {g | g ∈ chainPolytope P ∧ ∑ p ∈ c, g p = 1}).direction
          = Fintype.card P - 1) ∧
    (∀ p : P, ∃ g : P → ℝ, (∀ q, q ≠ p → 0 ≤ g q) ∧
        (∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∑ q ∈ c, g q ≤ 1) ∧ g p < 0) ∧
    (∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → ∃ g : P → ℝ, (∀ q, 0 ≤ g q) ∧
        (∀ c' : Finset P, IsMaxChain (· ≤ ·) (c' : Set P) → c' ≠ c → ∑ q ∈ c', g q ≤ 1) ∧
        1 < ∑ q ∈ c, g q) ∧
    Function.Injective (Sum.elim
        (fun p : P => {g : P → ℝ | g ∈ chainPolytope P ∧ g p = 0})
        (fun c : {c : Finset P // IsMaxChain (· ≤ ·) (c : Set P)} =>
          {g : P → ℝ | g ∈ chainPolytope P ∧ ∑ p ∈ c.1, g p = 1})) := by
  sorry

end OMA.S_mo_225732
