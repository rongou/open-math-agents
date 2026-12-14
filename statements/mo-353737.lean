import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Embeddedness and homology of a limit of minimal surfaces (Question 1)

Source: https://mathoverflow.net/questions/353737

Question 1 asks whether, for a sequence of embedded minimal `k`-dimensional submanifolds
with uniformly bounded area and second fundamental form converging smoothly and locally
uniformly to an immersed minimal submanifold, the limit must also be embedded.
We formalize the claim for `k = 1` in `ℝ³` (two-component unit-speed geodesics, i.e.,
straight lines with zero second fundamental form, converging uniformly) and disprove it:
two disjoint skew lines `{(t, 0, 0)}` and `{(0, t, 1/(n+1))}` converge uniformly to two
intersecting lines meeting at the origin.

Credit: @yhay81
-/

namespace OMA.S_mo_353737

/-- Every uniformly convergent sequence of embedded (injective) pairs of unit-speed
Euclidean lines (zero second fundamental form) in `ℝ³` has an injective limit. -/
theorem main :
    ∀ (f : ℕ → (Fin 2 × ℝ) → (Fin 3 → ℝ)) (g : (Fin 2 × ℝ) → (Fin 3 → ℝ)),
      (∀ n, Function.Injective (f n)) →
      (∀ n i, ∃ (p v : Fin 3 → ℝ),
        (∑ k : Fin 3, (v k) ^ 2 = 1) ∧ ∀ t : ℝ, f n (i, t) = fun k => p k + t * v k) →
      TendstoUniformly f g Filter.atTop →
      Function.Injective g := by
  sorry

end OMA.S_mo_353737
