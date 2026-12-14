import Mathlib.Algebra.Star.Pi
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.Instances.Complex

/-!
# Separable commutative algebras C(X, ℂ) are residually finite dimensional (RFD)

Source: https://mathoverflow.net/questions/515423 (question body).

The question recalls that a C*-algebra is residually finite dimensional (RFD) if it admits an
injective `*-homomorphism` into a countable product `∏ n : ℕ, M_{k(n)}(ℂ)` of finite-dimensional
matrix algebras, and states that commutative algebras are RFD. Here we formalize this claim for
the commutative `ℂ`-`*-algebra` `C(X, ℂ)` of continuous complex-valued functions on any nonempty
separable topological space `X`: there exists an injective `*-algebra` homomorphism
`Φ : C(X, ℂ) →⋆ₐ[ℂ] (ℕ → ℂ)` (the countable product of `1 × 1` matrix algebras `ℂ`).

Credit: @yhay81

Not stated here: the Gelfand-Naimark identification of arbitrary commutative C*-algebras with
`C₀(X)`, sub-homogeneous C*-algebras, KK-theory, and the open question on factoring RFD embeddings
through separable nuclear UCT C*-algebras.
-/

namespace OMA.S_mo_515423

/-- For any nonempty separable topological space `X`, the commutative `*-algebra` `C(X, ℂ)` admits
an injective `*-algebra` homomorphism into `ℕ → ℂ` (a countable product of `1 × 1` matrix
algebras). -/
theorem main :
    ∀ {X : Type*} [TopologicalSpace X] [Nonempty X] [TopologicalSpace.SeparableSpace X],
      ∃ Φ : C(X, ℂ) →⋆ₐ[ℂ] (ℕ → ℂ), Function.Injective Φ := by
  sorry

end OMA.S_mo_515423
