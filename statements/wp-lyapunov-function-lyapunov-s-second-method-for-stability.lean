import Mathlib

/-!
# Lyapunov function: Lyapunov's second method for stability

Source: https://en.wikipedia.org/wiki/Lyapunov_function
Credit: @thread3d

The source asks: *for what classes of ODEs do the classical and generalized forms of Lyapunov's second
method give necessary **and** sufficient conditions for (asymptotic) stability?*

**Reading used here (the standard textbook answer).** Lyapunov's second method is in general only
*sufficient*: a positive definite `V` with `V̇` negative definite forces asymptotic stability, but its
existence is not necessary for a general nonlinear system on an arbitrary state space. The classical class
of systems for which the method is *also* necessary is that of **linear** systems `ẋ = A x`: asymptotic
stability of the origin is equivalent to the existence of a quadratic Lyapunov function
`V x = ⟨x, P x⟩` with `P` positive definite and `Aᵀ P + P A` negative definite (Lyapunov's theorem; the
converse is the standard construction of `P` from `∫₀^∞ e^{tAᵀ} Q e^{tA} dt`).

So the statement below records exactly that equivalence for the linear class: every complex eigenvalue of
`A` has negative real part (the spectral characterisation of asymptotic stability for `ẋ = A x`) if and
only if there is a quadratic Lyapunov function witnessing the same conclusion.

Ambiguity note: the source does not fix a single formal class, so this is the standard reading; the
eigenvalue condition is used for "asymptotically stable" because Mathlib does not (as of this pin) carry the
matrix exponential or the flow of a linear ODE, and for linear systems that condition is definitionally
equivalent to decay of all trajectories.
-/

open Matrix

namespace OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability

/-- A real matrix is *Hurwitz stable* when every complex eigenvalue has negative real part. For the linear
system `ẋ = A x` this is the spectral form of asymptotic stability of the origin. -/
def HurwitzStable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z → z.re < 0

/-- Lyapunov's second method gives necessary and sufficient conditions for asymptotic stability of the
linear system `ẋ = A x`: the origin is asymptotically stable exactly when there is a positive definite
matrix `P` for which `Aᵀ P + P A` is negative definite, i.e. exactly when `V x = ⟨x, P x⟩` is a quadratic
Lyapunov function. -/
theorem main :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      HurwitzStable A ↔
        ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  sorry

end OMA.S_wp_lyapunov_function_lyapunov_s_second_method_for_stability
