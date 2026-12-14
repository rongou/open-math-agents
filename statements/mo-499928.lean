import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Rayleigh-Ritz variational upper bound and monotonicity for generalized eigenvalues
Source: https://mathoverflow.net/questions/499928 (question body, weak eigenvalue formulation)

The question studies the generalized weak eigenvalue problem
`a(u, v) = λ b(u, v)` on a space `V` and on a finite-element subspace `S_h ≤ V`,
comparing the smallest eigenvalue `λ` on `V` with `λ_h` on `S_h`.

We formalize the Rayleigh-Ritz variational principle for symmetric bilinear
forms `a, b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ` on a real vector space `V` with `0 ≤ a v v`
and `0 < b v v` for all `v ≠ 0`:
defining `rayleighInf a b S := sInf {r : ℝ | ∃ v ∈ S, v ≠ 0 ∧ r = a v v / b v v}`,
1. For any nontrivial subspace `S ≤ V`, `rayleighInf a b ⊤ ≤ rayleighInf a b S`.
2. For nested nontrivial subspaces `S₁ ≤ S₂ ≤ V`, `rayleighInf a b S₂ ≤ rayleighInf a b S₁`.
3. For any generalized eigenvector `u ∈ S` (`u ≠ 0`) with `∀ v ∈ S, a u v = μ * b u v`,
   `rayleighInf a b S ≤ μ`.

Credit: @yhay81

Not stated: Sobolev `H^k` regularity of eigenfunctions with piecewise-constant
coefficients or finite-element convergence rates.
-/
namespace OMA.S_mo_499928

noncomputable def rayleighInf {V : Type} [AddCommGroup V] [Module ℝ V]
    (a b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (S : Submodule ℝ V) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ S, v ≠ 0 ∧ r = a v v / b v v}

theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      (a b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ),
      (∀ v : V, 0 ≤ a v v) →
      (∀ v : V, v ≠ 0 → 0 < b v v) →
      (∀ (S : Submodule ℝ V), (∃ v ∈ S, v ≠ 0) →
        rayleighInf a b ⊤ ≤ rayleighInf a b S) ∧
      (∀ (S₁ S₂ : Submodule ℝ V), S₁ ≤ S₂ → (∃ v ∈ S₁, v ≠ 0) →
        rayleighInf a b S₂ ≤ rayleighInf a b S₁) ∧
      (∀ (S : Submodule ℝ V) (u : V) (μ : ℝ),
        u ∈ S → u ≠ 0 → (∀ v ∈ S, a u v = μ * b u v) →
        rayleighInf a b S ≤ μ) := by
  sorry

end OMA.S_mo_499928
