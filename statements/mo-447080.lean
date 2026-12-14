import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.S_mo_447080

/--
Canonical embedding $\Phi : \mathbb{C}^2 \to M_2(\mathbb{C})$ realizing the unit quaternion
group $\mathrm{Sp}(1) = \{q \in \mathbb{H} : |q| = 1\}$ as $\mathrm{SU}(2)$:
$$\Phi(z, w) = \begin{pmatrix} z & -\bar{w} \\ w & \bar{z} \end{pmatrix}.$$
-/
def sp1ToSU2 (z w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, -starRingEnd ℂ w; w, starRingEnd ℂ z]

/--
In MathOverflow question 447080 ("Chern number of positive spinor bundle"), the asker asks:
(1) what the second Chern number $c_2(V_+)$ of the positive spinor bundle is on a closed
oriented spin $4$-manifold $M$ (and in particular on $S^4$), and
(2) why $V_+$ is a quaternionic line bundle.

We formalize both answers:
1. ($\mathrm{Sp}(1) \cong \mathrm{SU}(2)$, explaining why $V_+$ is a quaternionic line bundle):
   The map $\Phi(z, w) = \begin{pmatrix} z & -\bar{w} \\ w & \bar{z} \end{pmatrix}$ is a
   multiplicative bijection from unit quaternions $\{(z, w) \in \mathbb{C}^2 :
   \bar{z} z + \bar{w} w = 1\}$ onto $\mathrm{SU}(2) = \{A \in M_2(\mathbb{C}) :
   A^H A = I_2 \land \det A = 1\}$.
2. (Splitting-principle Chern/Pontryagin/Euler computation for $TM \otimes \mathbb{C} = V_+ \otimes V_-$):
   For rank-$2$ bundles $V_+, V_-$ with $c_1(V_+) = c_1(V_-) = 0$ and Chern roots $(x, -x)$
   and $(y, -y)$ (so $c_2(V_+) = -x^2$, $c_2(V_-) = -y^2$), the total Chern polynomial of
   $V_+ \otimes V_-$ is $1 + 2(c_2(V_+) + c_2(V_-)) t^2 + (c_2(V_-) - c_2(V_+))^2 t^4$,
   yielding $p_1(TM) = -2(c_2(V_+) + c_2(V_-))$ and $e(TM)^2 = (c_2(V_-) - c_2(V_+))^2$.
   Solving $p_1 = -2(c_+ + c_-)$ and $e = c_- - c_+$ over $\mathbb{Q}$ with $p_1 = 3\sigma$
   and $e = \chi$ gives $c_+ = -(3\sigma + 2\chi)/4$ and $c_- = -(3\sigma - 2\chi)/4$; in
   particular, for $S^4$ ($\sigma = 0$, $\chi = 2$), $c_+ = -1$ and $c_- = 1$.

Credit: @yhay81
-/
theorem main :
    (∀ z₁ w₁ z₂ w₂ : ℂ,
      sp1ToSU2 z₁ w₁ * sp1ToSU2 z₂ w₂ =
        sp1ToSU2 (z₁ * z₂ - starRingEnd ℂ w₁ * w₂) (w₁ * z₂ + starRingEnd ℂ z₁ * w₂)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (A.conjTranspose * A = 1 ∧ Matrix.det A = 1) ↔
      ∃ z w : ℂ, starRingEnd ℂ z * z + starRingEnd ℂ w * w = 1 ∧ A = sp1ToSU2 z w) ∧
    (∀ {R : Type*} [CommRing R] (x y t : R),
      let c_plus : R := -x ^ 2
      let c_minus : R := -y ^ 2
      (1 + (x + y) * t) * (1 + (x - y) * t) * (1 + (-x + y) * t) * (1 + (-x - y) * t) =
        1 + 2 * (c_plus + c_minus) * t ^ 2 + (c_minus - c_plus) ^ 2 * t ^ 4) ∧
    (∀ c_plus c_minus σ χ : ℚ,
      3 * σ = -2 * (c_plus + c_minus) →
      χ = c_minus - c_plus →
      c_plus = -(3 * σ + 2 * χ) / 4 ∧ c_minus = -(3 * σ - 2 * χ) / 4) ∧
    (∀ c_plus c_minus : ℚ,
      0 = -2 * (c_plus + c_minus) →
      2 = c_minus - c_plus →
      c_plus = -1 ∧ c_minus = 1) := by
  sorry

end OMA.S_mo_447080
