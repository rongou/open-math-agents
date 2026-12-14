import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Walsh-Fourier orthogonality, inversion, and Parseval's identity for Boolean functions

Source: https://mathoverflow.net/questions/412576 (question body: Boolean functions
`f : {0, 1}^n → ℝ` on the Boolean hypercube; we formalize the foundational Walsh-Fourier
expansion and Parseval's identity for Boolean functions).

Conventions: we represent `{0, 1}^n` as `Fin n → Bool`. For `S : Finset (Fin n)` and
`x : Fin n → Bool`, the Walsh character is `walshChar S x = ∏ i ∈ S, if x i then (-1 : ℝ) else 1`,
and the Fourier coefficient of `f : (Fin n → Bool) → ℝ` at `S` is
`fourierCoeff f S = ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x * walshChar S x`.
We state:
1. orthogonality: `((2 : ℝ) ^ n)⁻¹ * ∑ x, walshChar S x * walshChar T x = if S = T then 1 else 0`;
2. Fourier inversion: `f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x`;
3. Parseval's identity: `∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 = ((2 : ℝ) ^ n)⁻¹ * ∑ x, (f x) ^ 2`.

Credit: @yhay81

Not stated here: the main topological question asking whether every Boolean function is
realized by the unknottedness of a generalized `n`-tangle.
-/

namespace OMA.S_mo_412576

/-- The Walsh-Fourier character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` on `Fin n → Bool`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, if x i then (-1 : ℝ) else 1

/-- The Walsh-Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, f x * walshChar S x

/-- Orthogonality of Walsh characters, Fourier inversion, and Parseval's identity for
real-valued functions on the Boolean hypercube `Fin n → Bool`. -/
theorem main :
    ∀ (n : ℕ),
      (∀ S T : Finset (Fin n),
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, walshChar S x * walshChar T x =
          if S = T then 1 else 0) ∧
      (∀ (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
        f x = ∑ S : Finset (Fin n), fourierCoeff f S * walshChar S x) ∧
      (∀ f : (Fin n → Bool) → ℝ,
        ∑ S : Finset (Fin n), (fourierCoeff f S) ^ 2 =
          ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, (f x) ^ 2) := by
  sorry

end OMA.S_mo_412576
