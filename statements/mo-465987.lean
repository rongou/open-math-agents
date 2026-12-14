import Mathlib

/-!
# Grassmannian containing tangent variety of a curve
[Source](https://mathoverflow.net/questions/465987)

Algebraic formalization of the Plücker embedding of $G(2,4)$ as the Klein quadric
$Q^4 \subset \mathbb{P}^5$: for any curve $C'$ in $\mathbb{P}^3$ represented over a
commutative $\mathbb{C}$-algebra $A$ equipped with a $\mathbb{C}$-derivation $D$
(such as the function field, local ring, or coordinate ring of an algebraic curve)
by homogeneous coordinates $v : \mathrm{Fin}\,4 \to A$, the tangent-line curve
$C \subset G(2,4) \subset \mathbb{P}^5$ has Plücker coordinates $\gamma = v \wedge Dv$.
Every point $\alpha \gamma + \beta (D\gamma)$ on the projective tangent line to $C$
(hence the entire tangent variety $TC$) is decomposable of the form $v \wedge w$ and
lies on the Plücker quadric $Q^4$.
-/

namespace OMA.S_mo_465987

/-- The 6 Plücker coordinates $(p_{01}, p_{02}, p_{03}, p_{12}, p_{13}, p_{23})$
of the 2-vector $u \wedge w \in \bigwedge^2 A^4$. -/
def plucker {A : Type*} [CommRing A] (u w : Fin 4 → A) : Fin 6 → A
  | 0 => u 0 * w 1 - u 1 * w 0
  | 1 => u 0 * w 2 - u 2 * w 0
  | 2 => u 0 * w 3 - u 3 * w 0
  | 3 => u 1 * w 2 - u 2 * w 1
  | 4 => u 1 * w 3 - u 3 * w 1
  | 5 => u 2 * w 3 - u 3 * w 2

/-- The defining quadratic form of the Klein/Plücker quadric $Q^4 \subset \mathbb{P}^5$:
$p_{01} p_{23} - p_{02} p_{13} + p_{03} p_{12}$. -/
def pluckerQuadric {A : Type*} [CommRing A] (p : Fin 6 → A) : A :=
  p 0 * p 5 - p 1 * p 4 + p 2 * p 3

/-- The Plücker coordinates of the curve $C \subset G(2,4) \subset \mathbb{P}^5$
consisting of the tangent lines to $C'$ (spanned by $v$ and $Dv$). -/
def tangentLineCurve {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (v : Fin 4 → A) : Fin 6 → A :=
  plucker v (fun i => D (v i))

theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
      (v : Fin 4 → A) (α β : A),
      let γ := tangentLineCurve D v
      let p : Fin 6 → A := fun k => α * γ k + β * D (γ k)
      pluckerQuadric p = 0 ∧ ∃ w : Fin 4 → A, p = plucker v w := by
  sorry

end OMA.S_mo_465987
