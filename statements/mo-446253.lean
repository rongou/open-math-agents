import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Real.Basic

/-!
# Affine isometric actions and 1-cocycles of orthogonal representations

Source: https://mathoverflow.net/questions/446253 (question body).

The question recalls that first cohomology `H¹(G, π)` of a group `G` with coefficients in an
orthogonal representation `(π, H)` classifies affine isometric actions of `G` on `H`. We model
an orthogonal representation on a real normed space `H` as a group homomorphism
`π : G →* (H ≃ₗᵢ[ℝ] H)` and an affine map family `α g v = π g v + b g`. We state that each
`α g` is an isometry, that `α` is a group action (`α (g * h) v = α g (α h v)` and `α 1 v = v`)
if and only if `b` is a 1-cocycle (`b (g * h) = b g + π g (b h)`), and that `α` has a global
fixed point if and only if `b` is a 1-coboundary (`∃ v₀, ∀ g, b g = v₀ - π g v₀`).

Credit: @yhay81

Not stated here: bounded cohomology, `ε`-representations, or the stability problem for unitary
representations.
-/

namespace OMA.S_mo_446253

theorem main :
    ∀ (G H : Type) [Group G] [SeminormedAddCommGroup H] [NormedSpace ℝ H]
      (π : G →* (H ≃ₗᵢ[ℝ] H)) (b : G → H),
      (∀ g : G, Isometry (fun v : H => π g v + b g)) ∧
      ((∀ g h : G, ∀ v : H, π (g * h) v + b (g * h) = π g (π h v + b h) + b g) ∧
        (∀ v : H, π 1 v + b 1 = v) ↔
        ∀ g h : G, b (g * h) = b g + π g (b h)) ∧
      ((∃ v₀ : H, ∀ g : G, π g v₀ + b g = v₀) ↔
        ∃ v₀ : H, ∀ g : G, b g = v₀ - π g v₀) := by
  sorry

end OMA.S_mo_446253
