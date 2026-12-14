import Mathlib

/-!
# Decomposition of two-sided noncrossing matchings

Source: https://oeis.org/A256330
Reference: https://arxiv.org/abs/1312.4487

Two alternating chords must be drawn on different sides of the line.
Thus the matchings in the sequence are precisely those with bipartite
crossing graph. The component of the crossing graph containing the
first endpoint determines 2k gaps when it has k chords. Each gap
contains an independent matching of the same kind. This gives a
coefficient recurrence using connected matchings.
-/

namespace OMA.S_oeis_a256330

abbrev Ends (n : ℕ) := Fin (2 * n)

def Cross {n : ℕ} (p : Equiv.Perm (Ends n)) (i j : Ends n) : Prop :=
  (i < j ∧ j < p i ∧ p i < p j) ∨ (j < i ∧ i < p j ∧ p j < p i)

def IsMatching {n : ℕ} (p : Equiv.Perm (Ends n)) : Prop :=
  (∀ i, p (p i) = i ∧ p i ≠ i) ∧
  ∃ c : Ends n → Bool, ∀ i j, Cross p i j → c i ≠ c j

def crossingGraph {n : ℕ} (p : Equiv.Perm (Ends n)) : SimpleGraph {i : Ends n // i < p i} where
  Adj i j := Cross p i.val j.val
  symm := by
    refine ⟨?_⟩
    intro i j h
    exact Or.symm h
  loopless := by
    refine ⟨?_⟩
    intro i h
    exact h.elim (fun t => lt_irrefl _ t.1) (fun t => lt_irrefl _ t.1)

noncomputable def count (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Ends n) // IsMatching p}

noncomputable def connectedCount (n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Ends n) // IsMatching p ∧ (crossingGraph p).Connected}

theorem main :
    count 0 = 1 ∧ count 1 = 1 ∧ count 2 = 3 ∧ count 3 = 14 ∧
    ∀ n : ℕ, 0 < n →
      count n = ∑ k : Fin (n + 1),
        (if k.val = 0 then 0 else connectedCount k.val *
          ∑ t : Fin (2 * k.val) → Fin (n + 1),
            (if (∑ i, (t i).val) = n - k.val then ∏ i, count (t i).val else 0)) := by
  sorry

end OMA.S_oeis_a256330
