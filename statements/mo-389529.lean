import Mathlib

namespace OMA.S_mo_389529

/-- Question 2 of MO 389529: There exists a 1-parameter family of 2-dimensional associative
unital ℚ-algebra structures (multiplication polynomial in `t`) on `ℚ × ℚ` such that:
1. At `t = 1`, the algebra is connected (only idempotents are `0` and `1`), non-semisimple
   (has a nonzero nilpotent element), and symmetric Frobenius (admits a non-degenerate
   symmetric trace form `φ(xy) = φ(yx)`).
2. For every `t ≠ 1`, the algebra is isomorphic to `ℚ × ℚ` with componentwise multiplication
   (hence semisimple, with global dimension `0`). -/
theorem main :
    ∃ (mul : ℚ → (ℚ × ℚ) → (ℚ × ℚ) → (ℚ × ℚ)) (one : ℚ × ℚ),
      (∀ t u v w, mul t (mul t u v) w = mul t u (mul t v w)) ∧
      (∀ t u, mul t one u = u ∧ mul t u one = u) ∧
      (∀ t u v w, mul t (u + v) w = mul t u w + mul t v w) ∧
      (∀ t u v w, mul t u (v + w) = mul t u v + mul t u w) ∧
      (∀ t (c : ℚ) u v, mul t (c • u) v = c • mul t u v ∧ mul t u (c • v) = c • mul t u v) ∧
      (∃ x : ℚ × ℚ, x ≠ 0 ∧ mul 1 x x = 0) ∧
      (∀ e : ℚ × ℚ, mul 1 e e = e → e = 0 ∨ e = one) ∧
      (∃ φ : (ℚ × ℚ) →ₗ[ℚ] ℚ,
        (∀ u v, φ (mul 1 u v) = φ (mul 1 v u)) ∧
        (∀ u, (∀ v, φ (mul 1 u v) = 0) → u = 0)) ∧
      (∀ t : ℚ, t ≠ 1 →
        ∃ f : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ),
          f one = (1, 1) ∧ ∀ u v, f (mul t u v) = ((f u).1 * (f v).1, (f u).2 * (f v).2)) := by
  sorry

end OMA.S_mo_389529
