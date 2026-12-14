import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.LinearIndependent.Defs

namespace OMA.S_mo_506993

/--
In MathOverflow question 506993 ("(Non)existence of Schrödinger operators with eigenvalues of
infinite multiplicity at the bottom of the essential spectrum"), the asker considers a
Schrödinger quadratic form $Q[\varphi] = \|\nabla \varphi\|_{L^2}^2 - \int \varphi^2 V$
with $V \ge 0$ bounded below by $-C \|\varphi\|_{L^2}^2$, asks about infinite-dimensional
kernels, and notes (in the answer and comments):
1. A lower bound $-C \|\varphi\|_{L^2}^2 \le \|\nabla \varphi\|_{L^2}^2 - \int \varphi^2 V$
   with $V \ge 0$ implies that $B(\varphi, \psi) = \int \varphi \psi V$ is a bounded symmetric
   bilinear form on $H^1_0(\Omega)$ with bound $\max(1, C)\,\|\varphi\|_{H^1}\|\psi\|_{H^1}$.
2. On a product manifold $\Omega_x \times \Omega_y$, a separated Schrödinger operator
   $T = A \otimes I + I \otimes B$ has an infinite-dimensional kernel whenever $A$ has an
   eigenvalue $-\nu$ and $B$ has an infinite-dimensional $\nu$-eigenspace.

We formalize both results cleanly: (1) the $H^1$-bilinear boundedness of any positive
semidefinite symmetric bilinear form $B$ dominated by $G + C L$, and (2) the construction of
an infinite linearly independent family in $\ker T$ from an eigenvector $A u = -\nu u$ and an
infinite linearly independent family of $\nu$-eigenvectors of $B$.

Credit: @yhay81
-/
theorem main :
    (∀ {H : Type*} [AddCommGroup H] [Module ℝ H]
      (G L : H → ℝ) (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (C : ℝ),
      0 ≤ C →
      (∀ φ, 0 ≤ G φ) → (∀ φ, 0 ≤ L φ) →
      (∀ φ ψ, B φ ψ = B ψ φ) →
      (∀ φ, 0 ≤ B φ φ) →
      (∀ φ, -C * L φ ≤ G φ - B φ φ) →
      (∀ φ, B φ φ ≤ max 1 C * (G φ + L φ)) ∧
      (∀ φ ψ, |B φ ψ| ≤ max 1 C * Real.sqrt (G φ + L φ) * Real.sqrt (G ψ + L ψ))) ∧
    (∀ {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
      [AddCommGroup Z] [Module ℝ Z]
      (A : U →ₗ[ℝ] U) (B : W →ₗ[ℝ] W) (T : Z →ₗ[ℝ] Z)
      (P : U →ₗ[ℝ] W →ₗ[ℝ] Z) (ν : ℝ) (u : U) (w : ℕ → W),
      (∀ x y, T (P x y) = P (A x) y + P x (B y)) →
      A u = (-ν) • u →
      (∀ y, P u y = 0 → y = 0) →
      (∀ k : ℕ, B (w k) = ν • w k) →
      LinearIndependent ℝ w →
      (∀ k : ℕ, T (P u (w k)) = 0) ∧ LinearIndependent ℝ (fun k : ℕ => P u (w k))) := by
  sorry

end OMA.S_mo_506993
