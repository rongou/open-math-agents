import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Redundancy of closedness in de Rham's theorem via vanishing integrals on cubes

Source: https://mathoverflow.net/questions/199886
Credit: @yhay81

Question 1 asks whether the closedness hypothesis `dω = 0` in de Rham's theorem ("`ω` is exact
iff `∫_Z ω = 0` for all `p`-cycles `Z`") is redundant: by Stokes' theorem, vanishing of `∫_{∂C} ω`
forces `∫_C dω = 0` on every `(p + 1)`-chain `C`, and by a local non-degeneracy argument this
should force `dω = 0`.

We formalize this local non-degeneracy theorem in arbitrary dimension `n` and degree `m = p + 1`:
for any continuous `(p + 1)`-form `α` on an open chart `U ⊆ ℝ^n`, if at `x₀ ∈ U` and for a
tuple of tangent vectors `v : Fin m → (Fin n → ℝ)` the integral of `α` over the affine `m`-cube
`t ↦ x₀ + ∑ i, t i • v i` (`t ∈ [0, ε]^m`) vanishes for all sufficiently small `ε > 0`, then
`α x₀ v = 0`. In particular, vanishing of `∫_C dω` on all small embedded `(p + 1)`-cubes
implies `dω = 0` identically.
-/

namespace OMA.S_mo_199886

open MeasureTheory Set

theorem main :
    ∀ (n m : ℕ) (α : (Fin n → ℝ) → (Fin m → (Fin n → ℝ)) → ℝ)
      (x₀ : Fin n → ℝ) (v : Fin m → (Fin n → ℝ)),
      Continuous (fun x : Fin n → ℝ => α x v) →
      (∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < δ₀ →
          (∫ t : Fin m → ℝ in Set.univ.pi (fun _ : Fin m => Icc (0 : ℝ) ε),
            α (x₀ + ∑ i : Fin m, t i • v i) v) = 0) →
      α x₀ v = 0 := by
  sorry

end OMA.S_mo_199886
