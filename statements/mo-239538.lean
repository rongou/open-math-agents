import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Complex.Basic

/-!
# Dilation-invariant rational functions on a Hopf surface are homogeneous of degree 0

Source: https://mathoverflow.net/questions/239538
Credit: @yhay81

The question asks whether a proper smooth morphism `f : X → S` all of whose
fibers are Moishezon must be a Moishezon morphism. As pointed out in Jason
Starr's comment, the Hopf surface `X = (ℂ² \ {0}) / ⟨q⟩ → ℂℙ¹` (for a nonzero
complex number `q` with `|q| ≠ 1`, in particular not a root of unity) is a
counterexample: every fiber is the elliptic curve `ℂ* / ⟨q⟩` (hence Moishezon),
yet `X` is not Moishezon because every `q`-dilation-invariant rational function
`P(x, y) / Q(x, y)` on `ℂ²` equals a ratio `P₀(x, y) / Q₀(x, y)` of
homogeneous polynomials of the same degree `d` (hence depends only on `x / y`,
giving algebraic dimension `1 < 2 = dim X`).

We formalize this algebraic core for any `q : ℂ` with `q ≠ 0` and
`∀ m : ℕ, 0 < m → q ^ m ≠ 1` (in particular any `q` with `‖q‖ ≠ 1`):
for every `P, Q : MvPolynomial (Fin 2) ℂ` with `Q ≠ 0` satisfying the
`q`-invariance identity `dil q P * Q = P * dil q Q` (where `dil q` substitutes
`(x, y) ↦ (q x, q y)`), there exist `d : ℕ` and homogeneous polynomials
`P₀, Q₀ : MvPolynomial (Fin 2) ℂ` of the same degree `d` with `Q₀ ≠ 0` such
that `P * Q₀ = Q * P₀`.
-/

open MvPolynomial

namespace OMA.S_mo_239538

/-- The dilation endomorphism `(x, y) ↦ (q x, q y)` on `ℂ[x, y]`. -/
noncomputable def dil (q : ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval (fun i : Fin 2 => C q * X i)

theorem main :
    ∀ (q : ℂ), q ≠ 0 → (∀ m : ℕ, 0 < m → q ^ m ≠ 1) →
      ∀ (P Q : MvPolynomial (Fin 2) ℂ), Q ≠ 0 →
        dil q P * Q = P * dil q Q →
        ∃ (d : ℕ) (P₀ Q₀ : MvPolynomial (Fin 2) ℂ),
          P₀.IsHomogeneous d ∧ Q₀.IsHomogeneous d ∧ Q₀ ≠ 0 ∧ P * Q₀ = Q * P₀ := by
  sorry

end OMA.S_mo_239538
