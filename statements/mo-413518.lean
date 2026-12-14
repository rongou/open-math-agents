import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Construct a non-unital nuclear C*-algebra without tracial states such that its multiplier algebra is also traceless

Source: https://mathoverflow.net/questions/413518 (question body).
Credit: @yhay81

In the background of the question, the author states that for an infinite-dimensional
separable Hilbert space `H`, the compact operators `K(H)` and its multiplier algebra `B(H)`
have no tracial states (are traceless).

We state the core obstruction for any complex inner product space `H` admitting an infinite
orthonormal sequence `e : ℕ → H`: every bounded tracial linear functional
`τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ` (satisfying `‖τ T‖ ≤ C * ‖T‖` and `τ (S * T) = τ (T * S)`)
must vanish on all matrix units `rankOne (e n) (e m)` (`x ↦ ⟪e m, x⟫_ℂ • e n`), and in
particular on every rank-one projection `rankOne (e n) (e n)` (so no nonzero bounded tracial
functional — and hence no tracial state — exists on `K(H)` or `B(H)`).

Not stated here: constructing other concrete non-unital nuclear `C*`-algebras `A` such that
both `A` and its multiplier algebra `M(A)` are traceless.
-/

namespace OMA.S_mo_413518

open scoped InnerProductSpace

/-- The rank-one operator `x ↦ ⟪v, x⟫_ℂ • u` on a complex inner product space `H`. -/
noncomputable def rankOne {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟪v, x⟫_ℂ • u
      map_add' := fun x y => by rw [inner_add_right, add_smul]
      map_smul' := fun c x => by simp [inner_smul_right, smul_smul] }
    (‖v‖ * ‖u‖)
    (fun x => by
      change ‖⟪v, x⟫_ℂ • u‖ ≤ ‖v‖ * ‖u‖ * ‖x‖
      rw [norm_smul]
      calc ‖⟪v, x⟫_ℂ‖ * ‖u‖ ≤ (‖v‖ * ‖x‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (norm_inner_le_norm v x) (norm_nonneg u)
        _ = ‖v‖ * ‖u‖ * ‖x‖ := by ring)

/-- Every bounded tracial linear functional `τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ` vanishes on all
matrix units `rankOne (e n) (e m)` of any orthonormal sequence `e : ℕ → H`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (e : ℕ → H), Orthonormal ℂ e →
      ∀ (τ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) (C : ℝ),
        (∀ T, ‖τ T‖ ≤ C * ‖T‖) →
        (∀ S T, τ (S * T) = τ (T * S)) →
        ∀ n m : ℕ, τ (rankOne (e n) (e m)) = 0 := by
  sorry

end OMA.S_mo_413518
