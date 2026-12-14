import Mathlib

namespace OMA.S_mo_251853

open UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

def IsWeightFiveHalves (f : ℍ → ℂ) : Prop :=
  let θ := fun z : ℍ => jacobiTheta (2 * (z : ℂ))
  MDiff f ∧
    (∃ N : ℕ, 0 < N ∧
      ∀ γ ∈ CongruenceSubgroup.Gamma1 (4 * N), ∀ z : ℍ,
        f (γ • z) * θ z = f z * θ (γ • z) * denom γ z ^ 2) ∧
    ∀ γ : SL(2, ℤ), IsBoundedAtImInfty ((fun z : ℍ => f z ^ 2) ∣[(5 : ℤ)] γ)

def IsQuinaryTheta (g : ℍ → ℂ) : Prop :=
  ∃ Q : QuadraticForm ℝ (Fin 5 → ℝ), Q.PosDef ∧
    (∀ x : Fin 5 → ℤ, ∃ n : ℤ, Q (fun i => (x i : ℝ)) = (n : ℝ)) ∧
    ∀ z : ℍ, HasSum (fun x : Fin 5 → ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * (Q (fun i => (x i : ℝ)) : ℂ) * (z : ℂ))) (g z)

/--
Watson Ladd, [Are all weight 5/2 modular forms theta series?](https://mathoverflow.net/questions/251853)

Is every holomorphic modular form of weight 5/2 a finite complex linear combination
of theta series of positive definite integral quadratic forms in five variables?

The title asks about all modular forms, with no level, character or cuspidality
restriction. We use the classical scalar spaces on Γ₁(4N) for arbitrary positive N,
including all even Dirichlet characters. With q = exp(2πiz) and θ(z) = ∑_{n∈ℤ} q^(n²),
the weight 5/2 factor is j(γ,z)⁵, where j(γ,z) = θ(γz)/θ(z). We use the equivalent
form j(γ,z)(cz+d)² and clear θ(z), which never vanishes on ℍ. Holomorphy at every
cusp is expressed by boundedness of the weight 5 translates of f² at infinity.
See [Buzzard, §2](https://wwwf.imperial.ac.uk/~buzzard/maths/research/notes/modular_forms_of_half_integral_weight.pdf).

The opening sentence about a quadratic form in 5 variables points to the
ordinary sum of q^{Q(x)} over ℤ⁵.
We take Q positive definite for convergence and integer valued on ℤ⁵ for
integral q-exponents. Mixed terms are allowed. The weight 3/2 analogy specifies
a linear combination, so we take the complex span as functions on ℍ. The
question imposes no common level on the summands.

Numerical checks through q⁸ compared enumeration on [-4,4]⁵ with multiplication
of the theta series of the separate blocks. For five squares the coefficients
were 1, 10, 40, 80, 90, 112, 240, 320, 200. Adding x₁x₂ gave
1, 12, 48, 86, 96, 168, 288, 240, 264. For θ⁵ at z = i and γ = [[1,0],[4,1]],
the two sides of the transformation law agreed to relative error below 10⁻¹⁴
using the terms with |n| ≤ 150.

For both quadratic forms, enumeration modulo 5 gave equal counts for residues
r and −r of Q for every r. I also compared y^(5/2) times function values at
z = ±1/5 + iy for y = 0.002. Both scaled values of θ⁵ rounded to 0.00316228.
For each t ∈ {1,5}, the scaled values of θ(tz)(E₂(z+1/5) − E₂(z−1/5)) rounded
to 0.303579 at +1/5 and −0.303579 at −1/5, using the normalized Eisenstein
series E₂ through q^5000. These are finite numerical comparisons.
-/
theorem main : ∀ f : ℍ → ℂ, IsWeightFiveHalves f →
    f ∈ Submodule.span ℂ {g : ℍ → ℂ | IsQuinaryTheta g} := by
  sorry

end OMA.S_mo_251853

