import Mathlib

/-!
# Regular surfaces with boundary and C^1 domains

Source: https://mathoverflow.net/questions/278456
Credit: @pankajarm

What is stated: if U is a nonempty bounded open subset of R^n (n = m + 1 at least 2) whose
boundary is C^1 in the sense of Evans (each boundary point x0 has a ball B(x0, r) in which, after
an orthogonal change of coordinates L, U is the region above the graph of a C^1 function
gamma : R^(n-1) to R), then the closure of U is a regular n-surface with boundary of class C^1 in
the sense of Definition 8.2.1 of Vector Analysis Versus Vector Calculus (k = n): it is nonempty and
every point lies in the image of an injective C^1 map phi defined on a subset A of the closed half
space H^n = {t_n at least 0}, with image inside the closure, sending relatively open subsets of A
to relatively open subsets of the closure, and with linearly independent partial derivatives.
Reading choices: R^n is EuclideanSpace R (Fin (m+1)); relabeling and reorienting coordinates is
modelled by an arbitrary linear isometry L (this only weakens the hypothesis); the partial
derivatives of phi on A are taken as fderivWithin on A applied to the standard basis vectors;
C^1 on A is ContDiffOn on A; U is assumed nonempty (Evans domains are nonempty, and otherwise the
closure is empty, which Definition 8.2.1 excludes).
Asks left out: the converse direction of the equivalence (from regular n-surfaces with boundary
back to C^1 domains) is not covered; this file states the direction from Evans C^1 domains to
regular n-surfaces with boundary.
How it is settled: proved in the proof file using the shear charts t maps to L^(-1)(t + gamma(t') e_n)
at boundary points and translations at interior points.
-/

namespace OMA.S_mo_278456

/-- The closed upper half space `H^n = {t | 0 ≤ t_n}` in `ℝ^n`, `n = m + 1`. -/
def halfSpace (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) := {t | 0 ≤ t (Fin.last m)}

/-- Definition 8.2.1 with `k = n = m + 1` and class `C^1`. -/
def IsRegularSurfaceWithBoundaryC1 (m : ℕ) (M : Set (EuclideanSpace ℝ (Fin (m + 1)))) : Prop :=
  M.Nonempty ∧ ∀ x ∈ M, ∃ A ⊆ halfSpace m,
    ∃ φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
      Set.InjOn φ A ∧ ContDiffOn ℝ 1 φ A ∧ x ∈ φ '' A ∧ φ '' A ⊆ M ∧
      (∀ B ⊆ A, (∃ O, IsOpen O ∧ B = O ∩ A) → ∃ O', IsOpen O' ∧ φ '' B = O' ∩ M) ∧
      ∀ t ∈ A, LinearIndependent ℝ (fun i => fderivWithin ℝ φ A t (EuclideanSpace.single i 1))

/-- Evans, Appendix C: the boundary of `U` is `C^1`. -/
def HasC1Boundary (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) : Prop :=
  ∀ x₀ ∈ frontier U, ∃ r > 0, ∃ γ : (Fin m → ℝ) → ℝ, ContDiff ℝ 1 γ ∧
    ∃ L : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)),
      U ∩ Metric.ball x₀ r =
        {x | x ∈ Metric.ball x₀ r ∧ γ (fun i => L x i.castSucc) < L x (Fin.last m)}

theorem main : ∀ m : ℕ, 1 ≤ m → ∀ U : Set (EuclideanSpace ℝ (Fin (m + 1))),
    IsOpen U → Bornology.IsBounded U → U.Nonempty → HasC1Boundary m U →
      IsRegularSurfaceWithBoundaryC1 m (closure U) := by sorry

end OMA.S_mo_278456
