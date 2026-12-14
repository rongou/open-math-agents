import Mathlib

/-!
# A245713: Sorted imperfect powers b^p with b > 0, p > 2, with multiplicity.

Source: https://oeis.org/A245713
Credit: @gabriellignelli

OEIS has offset 1, so the first term is indexed by 1. Its comment says b = 1 contributes
only one term. The rest of the sequence lists one term for each pair (b, p) with b ≥ 2 and
p ≥ 3, sorted by value. A bijection from later indices to these pairs preserves duplicate
values from distinct representations, which gives the stated multiplicity.
-/

namespace OMA.S_oeis_a245713

/-- Positive indices use the OEIS offset 1. -/
abbrev PositiveIndex := {n : ℕ // 1 ≤ n}

/-- Indices after the exceptional initial term 1. -/
abbrev LaterIndex := {n : ℕ // 2 ≤ n}

/-- Nontrivial base-exponent representations of imperfect powers. -/
abbrev PowerPair := {bp : ℕ × ℕ // 2 ≤ bp.1 ∧ 3 ≤ bp.2}

def IsA245713Sequence (a : PositiveIndex → ℕ) : Prop :=
  a ⟨1, by omega⟩ = 1 ∧
    ∃ w : LaterIndex ≃ PowerPair,
      (∀ n : LaterIndex,
        a ⟨n.1, by omega⟩ = (w n).1.1 ^ (w n).1.2) ∧
      (∀ i j : PositiveIndex, i ≤ j → a i ≤ a j)

theorem main : ∃ a : PositiveIndex → ℕ, IsA245713Sequence a := by
  sorry

end OMA.S_oeis_a245713