import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic

/-!
# Homotopy groups of the Grassmannians

Source: https://mathoverflow.net/questions/235581 (first comment on the question).

The question asks about the homotopy groups of the oriented Grassmannian $\operatorname{Gr}^+(p, q)$,
and the first comment observes that this is as hard as computing homotopy groups of spheres,
citing the fundamental identification $\operatorname{Gr}^+(2, 2) \cong S^2 \times S^2$.

We formalize this identification via Plücker coordinates in $\Lambda^2 \mathbb{R}^4 \cong \mathbb{R}^6$:
1. Every positively oriented orthonormal pair $u, v \in \mathbb{R}^4$ maps via the exterior product
   $p_{ij} = u_i v_j - u_j v_i$ into the unit Klein quadric
   $\operatorname{Gr}^+(2, 2) = \{p \in \mathbb{R}^6 : p_{12} p_{34} - p_{13} p_{24} + p_{14} p_{23} = 0,\; \sum p_{ij}^2 = 1\}$.
2. The Hodge self-dual / anti-self-dual splitting gives an explicit bijection
   $\operatorname{Gr}^+(2, 2) \simeq S^2 \times S^2$.

Conventions: $\mathbb{R}^4$ is `Fin 4 → ℝ`, $\operatorname{Gr}^+(2, 2)$ is represented by the
unit Klein quadric `GrPlus22` in `Fin 6 → ℝ` with coordinates `(p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄)`,
and `S2` is the unit sphere `{v : ℝ × ℝ × ℝ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1}`.

Credit: @yhay81

Not stated here: the general computation of homotopy groups $\pi_r(\operatorname{Gr}^+(p, q))$
for $r \le p q$ asked in the question body.
-/

namespace OMA.S_mo_235581

def GrPlus22 : Type :=
  {p : Fin 6 → ℝ //
    p 0 * p 5 - p 1 * p 4 + p 2 * p 3 = 0 ∧
    p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + p 4 ^ 2 + p 5 ^ 2 = 1}

def S2 : Type :=
  {v : ℝ × ℝ × ℝ // v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = 1}

def wedge (u v : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![u 0 * v 1 - u 1 * v 0,
    u 0 * v 2 - u 2 * v 0,
    u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1,
    u 1 * v 3 - u 3 * v 1,
    u 2 * v 3 - u 3 * v 2]

theorem main :
    (∀ u v : Fin 4 → ℝ,
      u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1 →
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 →
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 →
      (wedge u v 0 * wedge u v 5 - wedge u v 1 * wedge u v 4 + wedge u v 2 * wedge u v 3 = 0 ∧
       wedge u v 0 ^ 2 + wedge u v 1 ^ 2 + wedge u v 2 ^ 2 +
         wedge u v 3 ^ 2 + wedge u v 4 ^ 2 + wedge u v 5 ^ 2 = 1)) ∧
    Nonempty (GrPlus22 ≃ S2 × S2) := by
  sorry

end OMA.S_mo_235581
