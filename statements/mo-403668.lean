import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The `d = 1` case of the higher-dimensional Berry-Robbins problem

Source: https://mathoverflow.net/questions/403668, question body
("Problem: for which pairs of integers `(n, d)`, with `n ≥ 2` and `d ≥ 1`, does there exist a
smooth map `f_{n,d} : C_n(ℝ^d) → GL(n, ℂ) / U(1)^n` which is `Σ_n`-equivariant?").

We solve the `d = 1` case for every `n ≥ 2` (in fact even lifted to `GL(n, ℂ)` before
quotienting by `U(1)^n`, and locally constant, hence smooth): on the configuration space
`Config n := {x : Fin n → ℝ // Function.Injective x}` with the subspace topology, there exists
a locally constant map `A : Config n → Matrix (Fin n) (Fin n) ℂ` such that:
1. For every `x : Config n`, `IsUnit (A x).det` (so `A x ∈ GL(n, ℂ)`).
2. `A` is `Σ_n`-equivariant under the question's actions: for all `σ : Equiv.Perm (Fin n)` and
   `x : Config n`, `A ⟨fun i => x.1 (σ⁻¹ i), x.2.comp σ⁻¹.injective⟩ = fun i j => A x i (σ⁻¹ j)`.
3. `A` is locally constant: every `x : Config n` has an open neighborhood `U` on which `A` is
   constant (hence `A` is continuous and smooth).

Credit: @yhay81

Not stated here: the `d ≥ 2` cases of the higher-dimensional Berry-Robbins problem.
-/

namespace OMA.S_mo_403668

/-- The configuration space `C_n(ℝ)` of `n` distinct points in `ℝ`. -/
abbrev Config (n : ℕ) : Type := {x : Fin n → ℝ // Function.Injective x}

/-- Solution to the `d = 1` Berry-Robbins problem for all `n ≥ 2`: there exists a locally
constant `Σ_n`-equivariant map `C_n(ℝ) → GL(n, ℂ)`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ A : Config n → Matrix (Fin n) (Fin n) ℂ,
        (∀ x : Config n, IsUnit (A x).det) ∧
        (∀ (σ : Equiv.Perm (Fin n)) (x : Config n),
          A ⟨fun i => x.1 (σ⁻¹ i), x.2.comp σ⁻¹.injective⟩ =
            fun i j => A x i (σ⁻¹ j)) ∧
        (∀ x : Config n, ∃ U : Set (Config n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, A y = A x) := by
  sorry

end OMA.S_mo_403668
