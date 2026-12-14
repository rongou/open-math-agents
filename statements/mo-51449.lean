import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace OMA.S_mo_51449

/--
In MathOverflow question 51449 ("Homogeneous linear stochastic DE with noncommuting
coefficients"), the asker considers the linear Stratonovich system
$dX = A X\,dt + \sum B_k X \circ dW_k$ with constant non-commuting matrices $A, B_k$,
noting that unlike the commuting case one cannot express the solution as the naive
exponential $Y(t) = \exp(t A + \sum W_k(t) B_k)$ (which instead requires the Magnus
expansion $\exp(\Omega(t))$ with commutator corrections).

We formalize both sides of this dichotomy:
1. (Commuting case): In any complete normed $\mathbb{R}$-algebra $\mathbb{A}$, whenever
   $A B = B A$ and $w : \mathbb{R} \to \mathbb{R}$ is differentiable at $t$, the naive
   exponential $Y(s) = \exp(s A + w(s) B)$ solves the linear ODE
   $Y'(t) = (A + w'(t) B)\,Y(t)$.
2. (Non-commuting failure): For the $2 \times 2$ real matrices
   $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and
   $B = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ (which satisfy $A B \ne B A$) and
   $w(s) = s^2$, the naive exponential $Y(s) = \exp(s A + s^2 B)$ fails the ODE
   $Y'(1) = (A + 2 B)\,Y(1)$ in its $(0, 1)$-entry.

Credit: @yhay81
-/
theorem main :
    (∀ {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
      (A B : 𝔸) (w : ℝ → ℝ) (t w' : ℝ),
      A * B = B * A →
      HasDerivAt w w' t →
      HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A + w s • B))
        ((A + w' • B) * NormedSpace.exp (t • A + w t • B)) t) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
     let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
     A * B ≠ B * A ∧
     deriv (fun s : ℝ => (NormedSpace.exp (s • A + (s ^ 2) • B)) 0 1) 1 ≠
       ((A + (2 : ℝ) • B) * NormedSpace.exp ((1 : ℝ) • A + (1 : ℝ) • B)) 0 1) := by
  sorry

end OMA.S_mo_51449
