import Mathlib

/-!
# How many points does 'the-most-point-contained-circle' contain at least?

Source: https://mathoverflow.net/questions/195070
Credit: @bufoproover

Let n be a natural number with n ≥ 2, and let S be a set of n distinct points
in the Euclidean plane. For each unordered pair of distinct points p, q in S,
take the closed disk centered at the midpoint of p and q with radius half
their distance. Let N_{pq} count the points of S in that disk, including all
boundary points and in particular p and q. Let N_S(n) be the maximum of these
counts and f(n) the minimum of N_S(n) over all such sets S. The question is to
determine f(n) in terms of n.

The value is ⌈n/3⌉ + 1, written as (n + 2) / 3 + 1 using natural-number
division. The statement separates the two parts: every n-point set has a
diameter disk containing at least this many of its points, and there exists
an n-point set for which every diameter disk contains at most this many.
-/

namespace OMA.S_mo_195070

noncomputable def diameterDiskCount (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) : ℕ := by
  classical
  exact (S.filter (fun x => x ∈ Metric.closedBall (midpoint ℝ p q) (dist p q / 2))).card

def Claim : Prop :=
    ∀ n : ℕ, 2 ≤ n →
      (∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n →
        ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧
          (n + 2) / 3 + 1 ≤ diameterDiskCount S p q) ∧
      (∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧
        ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
          diameterDiskCount S p q ≤ (n + 2) / 3 + 1)


theorem main : Claim := by
  sorry

end OMA.S_mo_195070
