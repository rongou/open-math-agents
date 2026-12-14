import Mathlib

/-!
# Log canonical threshold equals one

Source: https://mathoverflow.net/questions/233216
Is it known that the polynomials with lct=1 form an open subset of the space of all homogeneous polynomials of degree $k$ in $n$ variables?
I use the real critical integrability index in the question, with the usual coefficient topology.
Coordinates identify the domain with real n-space. An equivalent finite-dimensional norm
and a positive Haar normalization give the same local integrability test. At a zero,
a positive inverse power is infinite, so its zero locus in the ball must be null.
Positive admissible exponents suffice to test whether the supremum equals one.
The genericity question and the optional complex interpretation are omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_233216
open MeasureTheory

abbrev Form (n k : ℕ) := {p : MvPolynomial (Fin n) ℝ // p.IsHomogeneous k}

noncomputable def coeffTopology (n k : ℕ) : TopologicalSpace (Form n k) :=
  TopologicalSpace.induced (fun (p : Form n k) (d : Fin n →₀ ℕ) => MvPolynomial.coeff d p.val) inferInstance

def admissible {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∃ r : ℝ, 0 < r ∧ μ (Metric.ball 0 r ∩ f ⁻¹' {0}) = 0 ∧
    IntegrableOn (fun x => |f x| ^ (-s)) (Metric.ball 0 r) μ

theorem main : ¬ ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : E ≃L[ℝ] (Fin n → ℝ))
    (μ : Measure E) [μ.IsAddHaarMeasure],
    @IsOpen (Form n k) (coeffTopology n k) {p : Form n k |
      IsLUB {s | admissible μ (fun x => MvPolynomial.eval (L x) p.val) s} 1} := by
  sorry

end OMA.S_mo_233216
