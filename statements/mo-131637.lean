import Mathlib

/-!
# Hypersurfaces containing a general chain of lines (degree five in projective 3-space)

Source: https://mathoverflow.net/questions/131637 (Charles Staats, 23 May 2013)
Credit: @sobrien032

Question: "What is the Hilbert function
$$P(k) = \dim I_k$$
of $X$?"
The asker's update singles out the following question: "Is a general chain of 11 lines in
$\mathbb P^3$ contained in any quintic hypersurface?"

Scope: narrower than the question. The theorem gives P(5) for a general chain of every positive length d in complex projective 3-space. It includes the case of 11 lines singled out by the asker. Other ambient dimensions and polynomial degrees are outside its scope.

`main` states that the vector space of containing quintics has dimension
`max(0, 55 - 5d)`. In Lean the expression `56 - (5 * d + 1)` uses natural subtraction
to express this truncation at zero.

We use complex projective space. The ordered endpoints are represented by the unique lifts
(1, x, y, z) in the standard affine chart. The product of these charts is dense and open in the
space of ordered projective endpoints. Here general means that the formula holds wherever a
nonzero polynomial in the endpoint coordinates is nonvanishing in this chart.
A witness with consecutive endpoints distinct makes the nonvanishing locus nonempty
among chain configurations.

Line i joins endpoints i and i+1 for i = 0, ..., d-1. Vanishing is tested on the vector span
of each pair of lifts. The zero vector adds no condition because the degree is positive.
The intersection of the evaluation kernels on the homogeneous degree-five subspace
is the degree-five piece of the homogeneous vanishing ideal of the union. Nonzero
elements define quintic hypersurfaces, including reducible ones.
The full maximal rank question and Hilbert function in other degrees or dimensions
are beyond this case.
-/

namespace OMA.S_mo_131637

/-- Ordered endpoints in the first-coordinate chart of complex projective 3-space. -/
abbrev Endpoints (d : ℕ) := Fin (d + 1) → Fin 3 → ℂ

/-- The homogeneous lift of a point in the chart. -/
def lift {R : Type*} [One R] (p : Fin 3 → R) : Fin 4 → R :=
  Fin.cases 1 p

/-- Vanishing on the line through each pair of consecutive endpoints. -/
def VanishesOnChain {d : ℕ} (p : Endpoints d) (F : MvPolynomial (Fin 4) ℂ) : Prop :=
  ∀ (i : Fin d) (s t : ℂ),
    MvPolynomial.eval (s • lift (p i.castSucc) + t • lift (p i.succ)) F = 0

/-- The ambient vector space of homogeneous quintics. -/
abbrev Quintics := MvPolynomial.homogeneousSubmodule (Fin 4) ℂ 5

/-- The degree-five part of the vanishing ideal of the chain. -/
noncomputable def ContainingQuintics {d : ℕ} (p : Endpoints d) : Submodule ℂ Quintics :=
  ⨅ i : Fin d, ⨅ s : ℂ, ⨅ t : ℂ, LinearMap.ker
    ((MvPolynomial.aeval (s • lift (p i.castSucc) + t • lift (p i.succ))).toLinearMap.comp
      Quintics.subtype)

/-- The degree-five Hilbert function in projective 3-space. -/
theorem main :
    ∀ d : ℕ, 0 < d →
      ∃ Δ : MvPolynomial (Fin (d + 1) × Fin 3) ℂ,
        (∃ p : Endpoints d, (∀ i : Fin d, p i.castSucc ≠ p i.succ) ∧
          MvPolynomial.eval (fun ij => p ij.1 ij.2) Δ ≠ 0) ∧
        ∀ p : Endpoints d, (∀ i : Fin d, p i.castSucc ≠ p i.succ) →
          MvPolynomial.eval (fun ij => p ij.1 ij.2) Δ ≠ 0 →
          Module.finrank ℂ (ContainingQuintics p) = 56 - (5 * d + 1) := by
  sorry

end OMA.S_mo_131637
