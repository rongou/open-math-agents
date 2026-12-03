import Mathlib

/-!
# Is my matrix perturbation analysis legitimate?

Source: https://mathoverflow.net/questions/248871
Credit: @zaileron
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @zaileron.

The post has a matrix `A(x)` depending smoothly on a real variable `x`, an eigenvalue `λ` of
`A(x₀)` with eigenvector `v`, and the derivative `K` of that eigenvalue. It proposes to find the
first-order change `v'` of the eigenvector by expanding
`(A + ε A') (v + ε v') = (λ + K ε) (v + ε v')` and keeping the terms of order `ε`, which gives
the linear system `(A(x₀) - λ I) v' = (K I - A') v`. It asks under what conditions this
expand-and-truncate method is legitimate, and lists as one of the facts about its matrix that the
eigenvalue of interest is simple.

`main` states that simplicity of the eigenvalue (algebraic multiplicity one, written as root
multiplicity one in the characteristic polynomial) is enough, in the following precise sense.
Hypotheses: `A` maps the reals to complex `n × n` matrices and each entry is `C^k` on the open
interval `(a, b)` containing `x₀`, for some `k ≥ 1` in `ℕ∞` (so `k = ⊤` is the smooth case);
`l₀` is a simple eigenvalue of `A x₀` with right eigenvector `v ≠ 0` and left eigenvector
`w ≠ 0` (`w ᵥ* A x₀ = l₀ • w`). `A'` is the matrix of entrywise derivatives at `x₀`,
`K₀ = (w ⬝ᵥ A' v) / (w ⬝ᵥ v)`, and `Sys K v'` is the truncated system above.
A branch is a function `vt` that is a nonzero eigenvector of `A x` for every `x` near `x₀`,
equals `v` at `x₀` and is differentiable at `x₀`. The conclusion has these parts.

* (a) `w ⬝ᵥ v ≠ 0`, and on some interval `(x₀ - ε, x₀ + ε)` inside `(a, b)` there are `C^k`
  maps `lam` and `u` with `A x u x = lam x u x`, `u x ≠ 0`, `lam x₀ = l₀`, `u x₀ = v`; the
  solutions of `Sys K₀` are exactly `u'(x₀) + c v`, `c ∈ ℂ`.
* (b) Every eigenvalue function of `A x` near `x₀` that equals `l₀` at `x₀` and is
  differentiable at `x₀` has derivative `K₀` there. So `K`, the derivative of the eigenvalue being
  followed, is `K₀`.
* (c) `Sys K` is solvable exactly when `K = K₀`; every solution of `Sys K₀` is the derivative at
  `x₀` of a branch; the derivative at `x₀` of every branch solves `Sys K₀`.
* (d) For every branch, every solution `v'` of `Sys K₀` and every `j` with `v j ≠ 0`, the
  derivative at `x₀` of the ratio of entries `vt x i / vt x j` is
  `(v' i * v j - v i * v' j) / (v j) ^ 2`, so it does not depend on the branch or the solution.

Derivatives are real derivatives (`deriv`, `HasDerivAt`) of functions of the real variable `x`.
Not formalized: the post's other listed facts (real eigenvalues, diagonalisability, a
6-dimensional nullspace, no symmetry or sign condition), which the claim says are not needed,
and the counterexamples showing that the method can fail without simplicity.
-/

namespace OMA.S_mo_248871

open Matrix Filter Topology

theorem main :
    ∀ (n : ℕ) (a b x₀ : ℝ) (k : ℕ∞) (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (l₀ : ℂ)
      (v w : Fin n → ℂ),
      x₀ ∈ Set.Ioo a b → 1 ≤ k →
      (∀ i j, ContDiffOn ℝ k (fun x => A x i j) (Set.Ioo a b)) →
      (A x₀).charpoly.rootMultiplicity l₀ = 1 →
      v ≠ 0 → w ≠ 0 → A x₀ *ᵥ v = l₀ • v → w ᵥ* A x₀ = l₀ • w →
      let A' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => deriv (fun x => A x i j) x₀
      let K₀ : ℂ := (w ⬝ᵥ (A' *ᵥ v)) / (w ⬝ᵥ v)
      let Sys : ℂ → (Fin n → ℂ) → Prop := fun K v' =>
        (A x₀ - l₀ • 1) *ᵥ v' = (K • 1 - A') *ᵥ v
      let Branch : (ℝ → Fin n → ℂ) → Prop := fun vt =>
        (∀ᶠ x in 𝓝 x₀, vt x ≠ 0 ∧ ∃ μ : ℂ, A x *ᵥ vt x = μ • vt x) ∧ vt x₀ = v ∧
          DifferentiableAt ℝ vt x₀
      (w ⬝ᵥ v ≠ 0 ∧
        ∃ ε > 0, ∃ (lam : ℝ → ℂ) (u : ℝ → Fin n → ℂ),
          Set.Ioo (x₀ - ε) (x₀ + ε) ⊆ Set.Ioo a b ∧
          ContDiffOn ℝ k lam (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
          ContDiffOn ℝ k u (Set.Ioo (x₀ - ε) (x₀ + ε)) ∧
          lam x₀ = l₀ ∧ u x₀ = v ∧
          (∀ x ∈ Set.Ioo (x₀ - ε) (x₀ + ε), A x *ᵥ u x = lam x • u x ∧ u x ≠ 0) ∧
          ∀ v' : Fin n → ℂ, Sys K₀ v' ↔ ∃ c : ℂ, v' = deriv u x₀ + c • v) ∧
      (∀ lt : ℝ → ℂ, (∀ᶠ x in 𝓝 x₀, ∃ y : Fin n → ℂ, y ≠ 0 ∧ A x *ᵥ y = lt x • y) →
        lt x₀ = l₀ → DifferentiableAt ℝ lt x₀ → deriv lt x₀ = K₀) ∧
      (∀ K : ℂ, (∃ v' : Fin n → ℂ, Sys K v') ↔ K = K₀) ∧
      (∀ v' : Fin n → ℂ, Sys K₀ v' → ∃ vt : ℝ → Fin n → ℂ, Branch vt ∧ deriv vt x₀ = v') ∧
      (∀ vt : ℝ → Fin n → ℂ, Branch vt → Sys K₀ (deriv vt x₀)) ∧
      (∀ vt : ℝ → Fin n → ℂ, Branch vt → ∀ v' : Fin n → ℂ, Sys K₀ v' → ∀ i j : Fin n,
        v j ≠ 0 →
        HasDerivAt (fun x => vt x i / vt x j) ((v' i * v j - v i * v' j) / v j ^ 2) x₀) := by
  sorry

end OMA.S_mo_248871
