import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace inner product on Hermitian N × N matrices and the positive semidefinite cone

Source: https://mathoverflow.net/questions/438707 (question body).

The question considers matrix-valued probability measures taking values in the space of symmetric
or Hermitian `N × N` matrices (and its cone of positive semidefinite matrices) for dynamical
Wasserstein-2 formulations. Here we formalize the foundational Euclidean and convex-cone geometry
of `N × N` complex Hermitian matrices:
1. The real trace form `⟨A, B⟩ = (A * B).trace.re` is symmetric and `ℝ`-bilinear.
2. On Hermitian matrices (`A.IsHermitian`), `⟨A, A⟩ ≥ 0` with equality if and only if `A = 0`.
3. Positive semidefinite Hermitian matrices (`Matrix.PosSemidef`) form a convex cone (closed under
   addition and nonnegative real scalar multiplication).

Credit: @yhay81

Not stated here: matrix-valued Borel measures on a metric space `(X, d)`, the Brenier-Vorotnikov
or Carlen-Maas dynamical Wasserstein-2 formulations, and the open-ended question on discrete
matrix-valued Wasserstein gradient flows.
-/

namespace OMA.S_mo_438707

open scoped ComplexOrder

/-- On `N × N` complex matrices, the real trace form `(A * B).trace.re` is symmetric, `ℝ`-bilinear,
and positive definite on Hermitian matrices; moreover, positive semidefinite matrices form a convex
cone. -/
theorem main :
    ∀ (N : ℕ) (A B C : Matrix (Fin N) (Fin N) ℂ) (c : ℝ),
      (A * B).trace.re = (B * A).trace.re ∧
      ((A + B) * C).trace.re = (A * C).trace.re + (B * C).trace.re ∧
      (((c : ℂ) • A) * B).trace.re = c * (A * B).trace.re ∧
      (A.IsHermitian → 0 ≤ (A * A).trace.re ∧ ((A * A).trace.re = 0 ↔ A = 0)) ∧
      (A.PosSemidef → B.PosSemidef → (A + B).PosSemidef) ∧
      (A.PosSemidef → 0 ≤ c → ((c : ℂ) • A).PosSemidef) := by
  sorry

end OMA.S_mo_438707
