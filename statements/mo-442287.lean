import Mathlib

namespace OMA.S_mo_442287

open scoped InnerProductSpace

universe u

section Definitions

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The weak operator topology transported to the underlying type of bounded operators. -/
noncomputable abbrev weakOperatorTopology : TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced
    (ContinuousLinearMapWOT.ofCLM : (H →L[ℂ] H) → (H →WOT[ℂ] H))
    inferInstance

/-- Pairs of square-summable vector sequences that represent trace-class functionals. -/
def UltraweakTest :=
  { p : (ℕ → H) × (ℕ → H) //
    Summable (fun n => ‖p.1 n‖ ^ 2) ∧ Summable (fun n => ‖p.2 n‖ ^ 2) }

/-- The ultraweak topology, expressed by the square-summable vector series representation
of the trace-class pairing. -/
noncomputable abbrev ultraweakTopology : TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced
    (fun (T : H →L[ℂ] H) (p : UltraweakTest H) =>
      ∑' n, ⟪p.val.2 n, T (p.val.1 n)⟫_ℂ)
    Pi.topologicalSpace

/-- Locally convex complex vector space topologies refining the WOT with compact unit ball. -/
def IsAdmissible (τ : TopologicalSpace (H →L[ℂ] H)) : Prop :=
  τ ≤ weakOperatorTopology H ∧
    @IsCompact (H →L[ℂ] H) τ (Metric.closedBall 0 1) ∧
    (letI : TopologicalSpace (H →L[ℂ] H) := τ
     IsTopologicalAddGroup (H →L[ℂ] H) ∧
       ContinuousSMul ℂ (H →L[ℂ] H) ∧ LocallyConvexSpace ℝ (H →L[ℂ] H))

end Definitions

/--
Aareyan Manzoor, https://mathoverflow.net/questions/442287

The existence part asks when there is a maximally fine locally convex topology on B(H)
distinct from the ultraweak topology, among the topologies finer than the weak operator
topology for which the unit ball is compact. Such a topology exists exactly when H is
infinite-dimensional.

The opening sentence, *Let H be a Hilbert space*, leaves the dimension unrestricted.
The complex scalar field is the convention used for the trace-class predual of B(H)
in the sentence describing ultraweak as the weak-star topology. The unit ball is the
closed operator-norm unit ball, as in the compactness assertion in the opening paragraph.
The phrase *locally convex topologies on B(H)* uses the complex vector space operations
and ordinary real convexity of neighborhoods. The comparison *finer than the weak operator
topology* allows equality. Lean orders topologies by reverse inclusion of open sets.

The comments identify agreement on bounded balls as the relevant condition. The correction
at https://mathoverflow.net/questions/427447#comment1125102_427450 explains why ultraweak
can be strictly refined in the given class, despite the maximality assertion in the question.

Controls checked with exact rational arithmetic. In dimensions 1 through 3 the basis
coefficients recover the matrix entries, and diagonal projections have the prescribed
weighted seminorm values before and after rescaling to seminorm one. In dimension 0
the only operator is the empty matrix. The bounded-ball comparison was checked
mathematically using compactness and the Hausdorff property of the weak operator topology.

Not stated here: The requests for interesting examples and possible applications are open-ended.
-/
theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (∃ τ : TopologicalSpace (H →L[ℂ] H),
      IsAdmissible H τ ∧ τ ≠ ultraweakTopology H ∧
        ∀ σ : TopologicalSpace (H →L[ℂ] H),
          IsAdmissible H σ → σ ≤ τ → σ = τ) ↔
    ¬ FiniteDimensional ℂ H := by
  sorry

end OMA.S_mo_442287
