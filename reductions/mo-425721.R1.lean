import OMAStatements.S_mo_425721

/-!
Reduction mo-425721.R1 of the gauge-covariant Dirac problem.

The target is an existence statement: for every Clifford system there is an
admissible connection `A` (smooth, integrable, traceless skew-Hermitian, with
nonzero curvature) for which the Dirac operator `D_A` has a complete orthonormal
system of smooth L2 eigenspinors, one of them bounded.

This reduction separates the two independent halves of that claim.

* `H1` is the constructive half: exhibit one connection with all the required
  structural properties. It says nothing about the spectrum, so it is strictly
  weaker than the target.
* `H2` is the analytic half, and is the content of the two questions in the
  source: for EVERY Clifford system and EVERY connection with those structural
  properties, `D_A` has a complete orthonormal system of smooth L2 eigenspinors
  with a bounded member. It asserts no connection exists, so it is a standalone
  spectral theorem rather than the target.

`main` composes them: take the connection from `H1`, feed its properties to
`H2`, and the target's existential is assembled.
-/

namespace OMA.R_mo_425721_R1

open MeasureTheory
open scoped Matrix.Norms.Elementwise
open OMA.S_mo_425721

/-- The constructive half: there is a connection `A` on `R^4` with values in
traceless skew-Hermitian `2 x 2` matrices, smooth, entrywise integrable, and
with nonzero curvature somewhere. Nothing about the spectrum of `D_A` is
required. -/
def H1 : Prop :=
  ∃ A : Fin 4 → Base → GaugeMatrix,
    (∀ i x, (A i x).conjTranspose = -A i x ∧ (A i x).trace = 0) ∧
    (∀ i, ContDiff ℝ ⊤ (A i) ∧ ∀ j k, Integrable (fun x => A i x j k) volume) ∧
    HasCurvature A

/-- The analytic half: for every Clifford system and every connection with the
structural properties above, the gauge-covariant Dirac operator has a complete
orthonormal system of smooth L2 eigenspinors, and one member of it is bounded.
This is exactly the spectral content of the source's two questions, with no
existence claim on the connection. -/
def H2 : Prop :=
  ∀ (γ : Fin 4 → SpinMatrix) (A : Fin 4 → Base → GaugeMatrix),
    (∀ i, (γ i).conjTranspose = -γ i) →
    (∀ i, γ i * γ i = -1) →
    (∀ i j, i ≠ j → γ i * γ j + γ j * γ i = 0) →
    (∀ i x, (A i x).conjTranspose = -A i x ∧ (A i x).trace = 0) →
    (∀ i, ContDiff ℝ ⊤ (A i) ∧ ∀ j k, Integrable (fun x => A i x j k) volume) →
    HasCurvature A →
    ∃ (ψ : ℕ → Base → Spinors) (eigenvalue : ℕ → ℝ)
      (hLp : ∀ n, MemLp (ψ n) 2 volume),
      (∃ (n : ℕ) (C : ℝ), ∀ x, ‖ψ n x‖ ≤ C) ∧
      (∀ n, ContDiff ℝ ⊤ (ψ n) ∧
        ∀ x, dirac γ A (ψ n) x = (eigenvalue n : ℂ) • ψ n x) ∧
      Orthonormal ℂ (fun n => (hLp n).toLp (ψ n)) ∧
      Dense (↑(Submodule.span ℂ (Set.range fun n => (hLp n).toLp (ψ n))) :
        Set (Lp Spinors 2 (volume : Measure Base)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_425721.main := by
  intro h1 h2 γ hγ1 hγ2 hγ3
  obtain ⟨A, hA, hQ, hC⟩ := h1
  exact ⟨A, hA, hQ, hC, h2 γ A hγ1 hγ2 hγ3 hA hQ hC⟩

end OMA.R_mo_425721_R1
