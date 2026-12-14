import Mathlib

/-!
# Families of unbounded operators

Source: https://mathoverflow.net/questions/275291
Credit: @marcusbuffett

For operators whose domains may vary, assume the common subspace has
dense image under the operator at the reference parameter. With locally
uniformly bounded inverses, strong continuity on that subspace gives
strong continuity of the inverses. A perturbation uniformly small
relative to the reference operator gives operator-norm continuity.
-/

open Filter Function
open scoped Topology

namespace OMA.S_mo_275291

theorem main : ∀ {X H : Type} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (t₀ : X) (A : X → (H →ₗ.[ℂ] H)) (B : X → H →L[ℂ] H)
    (hB : ∀ t (u : (A t).domain), B t (A t u) = (u : H))
    (D : Submodule ℂ H) (hD : ∀ t, D ≤ (A t).domain),
    let T (t : X) (u : D) : H := A t ⟨(u : H), hD t u.property⟩
    DenseRange (T t₀) →
    (∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝 t₀, ‖B t‖ ≤ M) →
    ((∀ u : D, ContinuousAt (fun t ↦ T t u) t₀) →
      ∀ y : H, ContinuousAt (fun t ↦ B t y) t₀) ∧
    ((∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 t₀,
        ∀ u : D, ‖T t u - T t₀ u‖ ≤ ε * ‖T t₀ u‖) →
      ContinuousAt B t₀) := by
  sorry

end OMA.S_mo_275291
