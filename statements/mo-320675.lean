import Mathlib.MeasureTheory.Function.Jacobian

/-!
# C^1-foliations are absolutely continuous

Source: https://mathoverflow.net/questions/320675
Credit: @yhay81

Brin and Stuck (Proposition 6.2.2) state that every `C^1` foliation is both transversely
absolutely continuous and absolutely continuous. Working in `C^1` foliated chart coordinates
(with transversals modeled by `Fin k → ℝ` and plaques by `Fin l → ℝ`), we prove both
exact integral characterizations directly from the `C^1` Jacobian change-of-variables formula
and Tonelli's theorem:

1. **Transverse absolute continuity:** For any injective `C^1` holonomy map
   `p : (Fin k → ℝ) → (Fin k → ℝ)` with nonvanishing Jacobian determinant `(Dp z).det ≠ 0`
   on a measurable set `U`, the density `q(z) = |(Dp z).det|` is strictly positive on `U`
   and satisfies `volume (p '' A) = ∫⁻ z in A, ENNReal.ofReal (q z)` for every measurable
   `A ⊆ U`; in particular `volume (p '' A) = 0 ↔ volume A = 0`.
2. **Absolute continuity (Fubini disintegration along plaques):** For any injective `C^1`
   foliated chart `φ : (Fin k → ℝ) × (Fin l → ℝ) → (Fin k → ℝ) × (Fin l → ℝ)` with
   nonvanishing Jacobian determinant `(Dφ z).det ≠ 0` on `U`, the strictly positive density
   `δ_x(y) = |(Dφ (x, y)).det|` satisfies
   `volume (φ '' E) = ∫⁻ x, ∫⁻ y, E.indicator (fun z => ENNReal.ofReal |(Dφ z).det|) (x, y)`
   for every measurable `E ⊆ U`.
-/

namespace OMA.S_mo_320675

open MeasureTheory

theorem main :
    -- (1) Transverse absolute continuity of C^1 holonomy maps
    (∀ {k : ℕ} (U : Set (Fin k → ℝ)) (p : (Fin k → ℝ) → (Fin k → ℝ))
      (Dp : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)),
      Set.InjOn p U →
      (∀ z ∈ U, HasFDerivAt p (Dp z) z) →
      (∀ z ∈ U, (Dp z).det ≠ 0) →
      ∀ A : Set (Fin k → ℝ), MeasurableSet A → A ⊆ U →
        (∀ z ∈ A, 0 < |(Dp z).det|) ∧
        volume (p '' A) = ∫⁻ z in A, ENNReal.ofReal |(Dp z).det| ∧
        (volume (p '' A) = 0 ↔ volume A = 0)) ∧
    -- (2) Absolute continuity (Fubini disintegration) in C^1 foliated charts
    (∀ {k l : ℕ} (U : Set ((Fin k → ℝ) × (Fin l → ℝ)))
      (φ : (Fin k → ℝ) × (Fin l → ℝ) → (Fin k → ℝ) × (Fin l → ℝ))
      (Dφ : (Fin k → ℝ) × (Fin l → ℝ) →
        ((Fin k → ℝ) × (Fin l → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin l → ℝ))),
      Set.InjOn φ U →
      (∀ z ∈ U, HasFDerivAt φ (Dφ z) z) →
      (∀ z ∈ U, (Dφ z).det ≠ 0) →
      ∀ E : Set ((Fin k → ℝ) × (Fin l → ℝ)), MeasurableSet E → E ⊆ U →
        (∀ z ∈ E, 0 < |(Dφ z).det|) ∧
        volume (φ '' E) =
          ∫⁻ x : Fin k → ℝ, ∫⁻ y : Fin l → ℝ,
            E.indicator (fun z => ENNReal.ofReal |(Dφ z).det|) (x, y)) := by
  sorry

end OMA.S_mo_320675
