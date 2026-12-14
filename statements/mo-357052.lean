import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Fiber of the projection on ordered configuration spaces of a punctured space

Source: https://mathoverflow.net/questions/357052 (comment on the question).
Credit: @yhay81

A comment on the question notes that for a space `M` with `m` punctures `S`, the
forgetful projection `C_{k+1}(M \ S) → M \ S` has fiber `C_k(M \ (S ∪ {x₀}))` over a
point `x₀ ∈ M \ S`, forming a fiber bundle `C_k(M \ (S ∪ {x₀})) → C_{k+1}(M \ S) → M \ S`.
Here we formalize the canonical homeomorphism between the fiber over `x₀` of the
projection `(x_0, ..., x_k) ↦ x_0` on ordered configuration spaces `Conf (k + 1) (M \ S)`
and the ordered configuration space `Conf k (M \ (S ∪ {x₀}))`, for any topological space
`M`, subset `S : Set M`, and `k : ℕ`.

Not stated here: local triviality of the fiber bundle for manifolds `M` (Fadell-Neuwirth)
and the main question's computation of the homology `H_*(C_k(M))` for punctured projective
spaces `ℂP^n` and `ℝP^n`.
-/

namespace OMA.S_mo_357052

/-- The ordered configuration space of `k` distinct points in `X`, equipped with the
subspace topology from `Fin k → X`. -/
abbrev Conf (k : ℕ) (X : Type) : Type :=
  {f : Fin k → X // Function.Injective f}

theorem main : ∀ (M : Type) [TopologicalSpace M] (S : Set M) (k : ℕ)
    (x₀ : {m : M // m ∉ S}),
    Nonempty
      ({f : Conf (k + 1) {m : M // m ∉ S} // f.val 0 = x₀} ≃ₜ
        Conf k {m : M // m ∉ insert x₀.val S}) := by
  sorry

end OMA.S_mo_357052
