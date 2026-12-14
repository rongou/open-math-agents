import Mathlib

/-!
# Szemeredi-Trotter bounds when the lines are implicitly described by a point set

Source: https://mathoverflow.net/questions/292406
Credit: @marcusbuffett

For a set of s points in general position, an outside point is on at most
floor(s/2) of the pair lines, because two such lines through that point
cannot use the same endpoint. A point of the defining set lies on s−1
pair lines. Summing gives an incidence bound useful when the query set
is much smaller than the defining set.
-/

open Finset

namespace OMA.S_mo_292406

def collinear (a b x : ℝ × ℝ) : Prop :=
  (b.1 - a.1) * (x.2 - a.2) = (b.2 - a.2) * (x.1 - a.1)

noncomputable def pairsThrough (S : Finset (ℝ × ℝ)) (x : ℝ × ℝ) :
    Finset ((ℝ × ℝ) × (ℝ × ℝ)) := by
  classical
  exact (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2 ∧ collinear p.1 p.2 x

theorem main : ∀ S N : Finset (ℝ × ℝ),
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ¬collinear a b c) →
    (∑ x ∈ N, (pairsThrough S x).card) ≤
      ∑ x ∈ N, if x ∈ S then 2 * (S.card - 1) else S.card := by
  sorry

end OMA.S_mo_292406
