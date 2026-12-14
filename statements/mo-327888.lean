import Mathlib

namespace OMA.S_mo_327888

/-- The topology of pointwise convergence on `B(X)` (`B_{pc}(X)`). -/
def pcTopology (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    TopologicalSpace (X →L[ℂ] X) :=
  TopologicalSpace.induced (fun A : X →L[ℂ] X => (A : X → X)) Pi.topologicalSpace

/-- A functional `u : B(X) → ℂ` is nuclear if it admits a representation
`u(A) = ∑' n, lam n * f n (A (x n))` with `∑ ‖lam n‖ < ∞`, `‖x n‖ ≤ 1`, `‖f n‖ ≤ 1`. -/
def IsNuclearFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (u : (X →L[ℂ] X) → ℂ) : Prop :=
  ∃ (lam : ℕ → ℂ) (x : ℕ → X) (f : ℕ → (X →L[ℂ] ℂ)),
    Summable (fun n => ‖lam n‖) ∧
    (∀ n, ‖x n‖ ≤ 1) ∧
    (∀ n, ‖f n‖ ≤ 1) ∧
    ∀ A : X →L[ℂ] X, u A = ∑' n, lam n * f n (A (x n))

/-- Every nuclear functional on `B(X)` (for a Banach space `X`) is continuous on every
totally bounded subset `T ⊆ B_{pc}(X)` with respect to the topology of pointwise convergence. -/
theorem main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (u : (X →L[ℂ] X) → ℂ) (T : Set (X →L[ℂ] X)),
      IsNuclearFunctional u →
      (∀ x : X, TotallyBounded ((fun A : X →L[ℂ] X => A x) '' T)) →
      @ContinuousOn (X →L[ℂ] X) ℂ (pcTopology X) inferInstance u T := by
  sorry

end OMA.S_mo_327888
