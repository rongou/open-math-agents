import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Conjugation of `Γ(N)` into `Γ₀(N²)` and of `S` into an Atkin–Lehner multiple

Source: https://mathoverflow.net/questions/81417 (first two comments on the question).

In discussing weight-2 modular forms for the principal congruence subgroup `Γ(N)`, the first
two comments note that conjugating by the diagonal matrix `D = !![N, 0; 0, 1]` (via `D⁻¹ g D`):
(1) sends every `g ∈ Γ(N)` (written `!![1 + N * a, N * b; N * c, 1 + N * d]` with `det g = 1`)
into an integer matrix `!![1 + N * a, b; N² * c, 1 + N * d]` of determinant `1` whose
lower-left entry is divisible by `N²` (so `D⁻¹ Γ(N) D ≤ Γ₀(N²)`); and
(2) sends `S = !![0, -1; 1, 0]` to `(1 / N) • !![0, -1; N², 0]`.
We state both matrix identities over `ℚ` for every integer `N ≠ 0`.

Credit: @yhay81

Not stated here: explicit bases of weight-2 modular forms for `Γ(N)` in terms of theta or eta
functions, or Atkin–Lehner pseudo-eigenvalues.
-/

namespace OMA.S_mo_81417

theorem main :
    ∀ (N : ℤ), N ≠ 0 →
      let D : Matrix (Fin 2) (Fin 2) ℚ := !![(N : ℚ), 0; 0, 1]
      let Dinv : Matrix (Fin 2) (Fin 2) ℚ := !![(N : ℚ)⁻¹, 0; 0, 1]
      Dinv * D = 1 ∧
      D * Dinv = 1 ∧
      (∀ (a b c d : ℤ),
        let g : Matrix (Fin 2) (Fin 2) ℤ := !![1 + N * a, N * b; N * c, 1 + N * d]
        let h : Matrix (Fin 2) (Fin 2) ℤ := !![1 + N * a, b; N ^ 2 * c, 1 + N * d]
        g.det = 1 →
        Dinv * (g.map (Int.cast : ℤ → ℚ)) * D = h.map (Int.cast : ℤ → ℚ) ∧
        h.det = 1 ∧
        N ^ 2 ∣ h 1 0) ∧
      Dinv * !![(0 : ℚ), -1; 1, 0] * D =
        ((N : ℚ)⁻¹) • !![(0 : ℚ), -1; (N : ℚ) ^ 2, 0] := by
  sorry

end OMA.S_mo_81417
