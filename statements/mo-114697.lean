import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Invariance of the stationary-phase quotient density u / √|det H|

Source: https://mathoverflow.net/questions/114697 (comment by the question author).
Credit: @yhay81

In the comments on the question, the author defines the induced $k$-density $(u / H\phi)_p$ on
a critical submanifold $C \subset M$ at a point $p \in C$ by taking tangent vectors
$v_1, \dots, v_k \in T_p C$, choosing complementary vectors $b_1, \dots, b_m \in T_p M$, and
setting
$$(u / H\phi)_p[v_1, \dots, v_k] = \frac{|u_p(v_1, \dots, v_k, b_1, \dots, b_m)|}
  {\sqrt{|\det (H(b_i, b_j))|}},$$
remarking that it is easy to check that this definition is independent of the choice of
complementary vectors $b_1, \dots, b_m$. This statement formalizes that linear-algebraic
invariance: if `u` is an alternating `(k + m)`-form on a real vector space `V`, `H` is a
bilinear form on `V` vanishing whenever either argument is one of `v r`, and `b'` is obtained
from `b` by `b' j = ∑ r, C j r • v r + ∑ s, A j s • b s` with `A.det ≠ 0`, then the quotient
density is unchanged.

Not stated here: the stationary-phase asymptotic expansion $I(\phi, u, t)$ on smooth manifolds
or coordinate-free formulas for the higher-order coefficients $s_j$.
-/

namespace OMA.S_mo_114697

/-- The quotient density `|u (Sum.elim v b)| / √|det (H (b i) (b j))|` is invariant under
replacing `b` by `b' j = ∑ r, C j r • v r + ∑ s, A j s • b s` with `det A ≠ 0`, whenever `H`
vanishes on the `v r`. -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (k m : ℕ)
      (u : AlternatingMap ℝ V ℝ (Fin k ⊕ Fin m))
      (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
      (v : Fin k → V) (b b' : Fin m → V)
      (C : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin m) (Fin m) ℝ),
      (∀ r x, H (v r) x = 0 ∧ H x (v r) = 0) →
      (∀ j, b' j = ∑ r : Fin k, C j r • v r + ∑ s : Fin m, A j s • b s) →
      A.det ≠ 0 →
        |u (Sum.elim v b')| / Real.sqrt |Matrix.det (Matrix.of fun i j => H (b' i) (b' j))| =
          |u (Sum.elim v b)| / Real.sqrt |Matrix.det (Matrix.of fun i j => H (b i) (b j))| := by
  sorry

end OMA.S_mo_114697
