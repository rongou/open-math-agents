import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic

/-! # Reflection-group finiteness dichotomy for rational vs. irrational polygon angles
Source: https://mathoverflow.net/questions/442780
Credit: @yhay81

The question asks whether the Kerckhoff-Masur-Smillie ergodicity theorem for billiard
flows on rational polygons extends to irrational polygons. As explained in the answer,
the fundamental dichotomy is that repeatedly reflecting across two sides meeting at
vertex angle θ generates a finite reflection group (producing a compact translation
surface) if and only if θ is a rational multiple of π, whereas for irrational polygons
the reflection group is infinite. We formalize the reflections R_0 and R_θ in O(2)
across lines through the origin at angles 0 and θ, proving that both are involutions,
their product R_θ * R_0 is rotation by 2θ, and the orbit of powers {(R_θ * R_0)^n | n ∈ ℕ}
(and equivalently the finiteness of the order of R_θ * R_0) is finite if and only if
θ ∈ ℚ · π.
-/
namespace OMA.S_mo_442780

theorem main :
    ∀ θ : ℝ,
    let R0 : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let Rθ : Matrix (Fin 2) (Fin 2) ℝ :=
      fun i j =>
        if i = 0 ∧ j = 0 then Real.cos (2 * θ)
        else if i = 0 ∧ j = 1 then Real.sin (2 * θ)
        else if i = 1 ∧ j = 0 then Real.sin (2 * θ)
        else -Real.cos (2 * θ)
    R0 * R0 = 1 ∧ Rθ * Rθ = 1 ∧
    ((Set.range (fun n : ℕ => (Rθ * R0) ^ n)).Finite ↔ ∃ q : ℚ, θ = (q : ℝ) * Real.pi) ∧
    ((∃ n : ℕ, 0 < n ∧ (Rθ * R0) ^ n = 1) ↔ ∃ q : ℚ, θ = (q : ℝ) * Real.pi) := by
  sorry

end OMA.S_mo_442780
