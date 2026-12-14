import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Source: https://mathoverflow.net/questions/100903 -/

namespace OMA.S_mo_100903

open scoped BigOperators ENNReal

/-- The coordinate of the walk after the first k steps. -/
def position {M : ℕ} {S : Finset (ℤ × ℤ)} (p : Fin M → S)
    (coord : ℤ × ℤ → ℤ) (k : ℕ) : ℤ :=
  ∑ i, if i.val < k then coord (p i).val else 0

/-- With positive integer horizontal increments, the walk crosses M by step M.
The discrete law of the stopped vertical coordinate is a finite sum of path weights. -/
theorem main :
    ∀ (M : ℕ) (S : Finset (ℤ × ℤ)) (μ : PMF S)
      (hpos : ∀ s : S, 0 < s.val.1),
      ∃ (walk : PMF (Fin M → S)) (T : (Fin M → S) → ℕ),
        (∀ p, walk p = ∏ i, μ (p i)) ∧
        (∀ p, T p ≤ M ∧ (M : ℤ) ≤ position p Prod.fst (T p) ∧
          ∀ k < T p, position p Prod.fst k < (M : ℤ)) ∧
        ∀ y : ℤ, (walk.map (fun p => position p Prod.snd (T p))) y =
          ∑ p : Fin M → S, ∑ k ∈ Finset.range (M + 1),
            if (M : ℤ) ≤ position p Prod.fst k ∧
                (∀ j < k, position p Prod.fst j < (M : ℤ)) ∧
                position p Prod.snd k = y
              then ∏ i, μ (p i) else 0 := by sorry

end OMA.S_mo_100903
