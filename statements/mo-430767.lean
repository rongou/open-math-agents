import Mathlib

/-!
# Given f from the cylinder C to the interval constant on one boundary, is there a r : C -> C constant on a boundary with f o r = f?
Source: https://mathoverflow.net/questions/430767
Credit: @pankajarm
What is stated: The answer to the question is negative: it is not true that for every continuous
surjective map f : S^1 x I -> I which is constant on an open neighborhood of the top boundary
S^1 x {1}, there exists a continuous map r : S^1 x I -> S^1 x I, constant on S^1 x {1}, satisfying
f o r = f.
Reading choices: The circle S^1 is Mathlib's Circle, the unit interval I is unitInterval, and the
cylinder C is Circle x unitInterval. Constant on a neighborhood of S^1 x {1} is formalized as
constant on an open set U containing Set.univ x {1}. As in the question's discussion of continuous
selections and the self-answer, r is required to be continuous.
Asks left out: None; this formalizes the full yes/no question.
How it is settled: Refuted by an explicit counterexample on AddCircle 1 x I transported to
Circle x I. Partition the bottom half of the cylinder into three closed rectangles D_0, D_1, D_2
around S^1, and on D_k define f = p_{u_k} o h_k where h_k vanishes on the boundary of D_k with
maximum 1 and p_u : [0, 1] -> [0, 1] is the piecewise-linear map taking (0, 1/3, 2/3, 1) to
(0, 1/2 + u, 1/2 - u, 1) for three distinct values u_0, u_1, u_2 in (0, 1/2), and f = 0 on the top
half S^1 x [1/2, 1]. Any continuous r with f o r = f maps each open interior V_k into some V_j,
hence induces a continuous g : [0, 1] -> [0, 1] with p_{u_j} o g = p_{u_k}; an intermediate value
argument forces u_j = u_k, so r(D_k) <= D_k for all k. Lifting the homotopy between the constant
loop on S^1 x {1} and the loop on S^1 x {1/4} along the covering map R -> AddCircle 1 yields a
contradiction between winding number 0 and winding number 1.
-/

namespace OMA.S_mo_430767

theorem main :
    ¬ (∀ f : Circle × unitInterval → unitInterval,
        Continuous f →
        Function.Surjective f →
        (∃ U : Set (Circle × unitInterval), IsOpen U ∧
          (Set.univ ×ˢ ({(1 : unitInterval)} : Set unitInterval)) ⊆ U ∧
          ∃ c : unitInterval, ∀ p ∈ U, f p = c) →
        ∃ r : Circle × unitInterval → Circle × unitInterval,
          Continuous r ∧
          (∃ q : Circle × unitInterval, ∀ z : Circle, r (z, 1) = q) ∧
          f ∘ r = f) := by
  sorry

end OMA.S_mo_430767
