import Mathlib

namespace OMA.S_mo_224745

/-- A continuous loop in a topological space `V`, represented as a continuous 1-periodic
map `ℝ → V`. -/
structure Loop (V : Type) [TopologicalSpace V] where
  toFun : ℝ → V
  continuous_toFun : Continuous toFun
  periodic : ∀ t : ℝ, toFun (t + 1) = toFun t

/-- Pointwise application of a continuous linear endomorphism `J` to a loop. -/
def loopMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] V) (ξ : Loop V) : Loop V where
  toFun t := J (ξ.toFun t)
  continuous_toFun := J.continuous.comp ξ.continuous_toFun
  periodic t := by rw [ξ.periodic t]

/-- Pullback of a 2-form `ω` on `V` along the evaluation map `e_{t₀} : LV → V`. -/
noncomputable def evalPullback {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (t₀ : ℝ) (ξ η : Loop V) : ℝ :=
  ω (ξ.toFun t₀) (η.toFun t₀)

/-- The `L²`-integrated 2-form `Ω(ξ, η) = ∫₀¹ ω(ξ(t), η(t)) dt` on the loop space `LV`. -/
noncomputable def loopForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ω : V →L[ℝ] V →L[ℝ] ℝ) (ξ η : Loop V) : ℝ :=
  ∫ t in (0 : ℝ)..1, ω (ξ.toFun t) (η.toFun t)

/-- On the loop space `LV` of a nontrivial Kähler vector space `(V, ω, J)`:
1. The pullback `e_{t₀}^* ω` via evaluation at any point `t₀` is degenerate (so it does
   not define a symplectic/Kähler form on `LV`).
2. The `L²`-integrated form `Ω(ξ, η) = ∫₀¹ ω(ξ(t), η(t)) dt` is alternating, invariant
   under the pointwise complex structure `J`, has positive-definite associated metric
   `g(ξ, ξ) = Ω(ξ, Jξ) > 0` for all nonzero loops `ξ`, and is therefore non-degenerate. -/
theorem main :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
      (ω : V →L[ℝ] V →L[ℝ] ℝ)
      (J : V →L[ℝ] V),
      (∀ v, ω v v = 0) →
      (∀ u v, ω (J u) (J v) = ω u v) →
      (∀ v, v ≠ 0 → 0 < ω v (J v)) →
      (∀ t₀ : ℝ, ∃ ξ : Loop V, (∃ t, ξ.toFun t ≠ 0) ∧
        ∀ η : Loop V, evalPullback ω t₀ ξ η = 0) ∧
      (∀ ξ : Loop V, loopForm ω ξ ξ = 0) ∧
      (∀ ξ η : Loop V, loopForm ω (loopMap J ξ) (loopMap J η) = loopForm ω ξ η) ∧
      (∀ ξ : Loop V, (∃ t, ξ.toFun t ≠ 0) → 0 < loopForm ω ξ (loopMap J ξ)) ∧
      (∀ ξ : Loop V, (∃ t, ξ.toFun t ≠ 0) → ∃ η : Loop V, loopForm ω ξ η ≠ 0) := by
  sorry

end OMA.S_mo_224745
