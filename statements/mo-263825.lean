import Mathlib

/-!
# Failure of the large-ball estimate in a Dirichlet degree argument

Math604 asks which step produces the apparent contradiction when the
Leray–Schauder argument for −Δu − λu = |∇u|^p is applied at λ = 0.
The smooth bounded domain (−1,1) already exhibits the failure.

For each p > 1 a finite terminal forcing T has no classical solution.
Nevertheless, for each prescribed positive radius R there is a classical
solution at an intermediate positive forcing with maximum slope R.
The endpoint slope is R and interior slopes approach R, so the gradient
norm in the question is exactly R. Thus no ball of positive radius is
admissible throughout this homotopy. At zero forcing the homogeneous
Dirichlet problem has only the zero solution.

At a strictly positive parameter below the first Dirichlet eigenvalue
π²/4, the example p = λ = 2 has the positive solution (1−x²)/2.

https://mathoverflow.net/questions/263825/degree-theory-argument-in-elliptic-pde-apparent-contradiction
-/
noncomputable section
open Set
namespace OMA.S_mo_263825

theorem main :
    (∀ p : ℝ, 1<p →
      (∃ T : ℝ, 0<T ∧
        (¬∃ u : ℝ → ℝ, ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (deriv u) (-(|deriv u x|^p+T)) x) ∧
        ∀ R : ℝ, 0<R → ∃ (t : ℝ) (u : ℝ → ℝ), 0<t ∧ t<T ∧ u (-1)=0 ∧ u 1=0 ∧
          (∀ x : ℝ, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x) ∧
          (∀ x ∈ Icc (-1:ℝ) 1, -deriv (deriv u) x = |deriv u x|^p+t) ∧
          (∀ x ∈ Icc (-1:ℝ) 1, |deriv u x| ≤ R) ∧ |deriv u 1|=R ∧
          ∀ r<R, ∃ x ∈ Ioo (-1:ℝ) 1, r < |deriv u x|) ∧
      (∀ u : ℝ → ℝ, ContinuousOn u (Icc (-1:ℝ) 1) → u (-1)=0 → u 1=0 →
        (∀ x ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ u x) →
        (∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (deriv u) (-|deriv u x|^p) x) →
        ∀ x ∈ Icc (-1:ℝ) 1, u x=0)) ∧
    (∃ u : ℝ → ℝ, u (-1)=0 ∧ u 1=0 ∧ 0 < (2:ℝ) ∧ 2 < Real.pi^2/4 ∧
      (∀ x ∈ Ioo (-1:ℝ) 1, 0 < u x) ∧
      ∀ x : ℝ, -deriv (deriv u) x - 2*u x = |deriv u x|^(2:ℝ)) := by
  sorry

end OMA.S_mo_263825
