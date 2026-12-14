import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Generalized viscosity sub(super)solution and its convolution

Source: https://mathoverflow.net/questions/298249 (question body, opening remark).
Credit: @yhay81

The question considers a proper open symmetric convex cone `Γ ⊂neq ℝ^n` containing the positive
orthant, and notes as a basic fact that `Γ ⊆ {x ∈ ℝ^n | ∑ i, x i > 0}`.

Conventions matched to Mathlib:
- `ℝ^n` is modeled as `Fin n → ℝ` with its product topology, for `n ≥ 1`.
- An open proper convex cone is a `ConvexCone ℝ (Fin n → ℝ)` whose carrier is open and not
  `Set.univ`.
- Symmetry means invariance under coordinate permutations `x ↦ x ∘ σ` for all
  `σ : Equiv.Perm (Fin n)`.
- The positive orthant is `{x : Fin n → ℝ | ∀ i, 0 < x i}`.

Not stated here: the main question about whether the mollified convolution `[u]_r` of a
continuous viscosity `Γ`-solution on `ℂ^n` is again a viscosity `Γ`-solution.
-/

namespace OMA.S_mo_298249

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (Γ : ConvexCone ℝ (Fin n → ℝ)),
      IsOpen (Γ : Set (Fin n → ℝ)) →
      (Γ : Set (Fin n → ℝ)) ≠ Set.univ →
      (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), x ∈ Γ → (x ∘ σ) ∈ Γ) →
      (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → x ∈ Γ) →
      ∀ x ∈ Γ, 0 < ∑ i, x i := by
  sorry

end OMA.S_mo_298249
