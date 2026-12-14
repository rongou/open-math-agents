import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# The conic x^2 + y^2 + z^2 = 0: no real points, complex points form a projective line

Source: https://mathoverflow.net/questions/56814, comment on the question
(score 2): "consider the conic in projective two-space defined by x^2+y^2+z^2=0. This has no
real points, but its complex points are isomorphic to the projective line".

Stated here, with points of projective space written as nonzero vectors up to nonzero scalars:
1. the only real solution of x^2 + y^2 + z^2 = 0 is (0, 0, 0), so the conic has no real points;
2. the map `phi (s, t) = (s^2 - t^2, i (s^2 + t^2), 2 s t)` sends every nonzero (s, t) ∈ ℂ^2 to a
   nonzero complex solution;
3. every nonzero complex solution is a nonzero scalar multiple of some `phi (s, t)` with
   (s, t) ≠ 0;
4. for nonzero (s, t), (s', t'), the vectors `phi (s', t')` and `phi (s, t)` are proportional
   if and only if (s', t') and (s, t) are proportional.
So `phi` induces a bijection from the complex projective line onto the complex points of the
conic.

Credit: @yhay81

Not stated here: that this bijection is an isomorphism of varieties, and the cohomological
remarks of the comment (H^0 and H^2 one-dimensional) and the question about real cohomology.
-/

namespace OMA.S_mo_56814

/-- The parametrization of the conic by the projective line. -/
noncomputable def phi (s t : ℂ) : Fin 3 → ℂ :=
  ![s ^ 2 - t ^ 2, Complex.I * (s ^ 2 + t ^ 2), 2 * s * t]

theorem main :
    (∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) →
      phi s t ≠ 0 ∧ phi s t 0 ^ 2 + phi s t 1 ^ 2 + phi s t 2 ^ 2 = 0) ∧
    (∀ v : Fin 3 → ℂ, v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 →
      ∃ s t : ℂ, (s ≠ 0 ∨ t ≠ 0) ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • phi s t) ∧
    (∀ s t s' t' : ℂ, (s ≠ 0 ∨ t ≠ 0) → (s' ≠ 0 ∨ t' ≠ 0) →
      ((∃ c : ℂ, c ≠ 0 ∧ phi s' t' = c • phi s t) ↔
        ∃ d : ℂ, d ≠ 0 ∧ s' = d * s ∧ t' = d * t)) := by
  sorry

end OMA.S_mo_56814
