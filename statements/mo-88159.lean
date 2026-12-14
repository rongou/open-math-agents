import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Real.Basic

/-!
# `O(k)`-invariance of the polynomial Laplacian and spherical harmonics

Source: https://mathoverflow.net/questions/88159 (question body and comments).
The question studies spherical harmonics — homogeneous polynomials `P` on `ℝ^k` satisfying
`Δ P = 0` — and a comment notes that spherical harmonics naturally form a representation of
`O(k)`. We formalize the `O(k)`-invariance of the polynomial Laplacian on `MvPolynomial (Fin k) ℝ`:
defining `laplacian P := ∑ i : Fin k, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)` and the
linear substitution `orthAct Q P := MvPolynomial.aeval (fun i => ∑ j, C (Q.1 i j) * X j) P`
(corresponding to `(Q · P)(x) = P(Q x)`), we have `laplacian (orthAct Q P) = orthAct Q (laplacian P)`
for every `Q : Matrix.orthogonalGroup (Fin k) ℝ` and `P : MvPolynomial (Fin k) ℝ`, so harmonic
polynomials (`laplacian P = 0`) are preserved by `O(k)`.
Credit: @yhay81

Not stated here: the Hankel/Bessel Fourier-transform identity for `P(x) g(|x|²) |x|^{-k/2+1}`
and its interpretation via unitary representations.
-/

namespace OMA.S_mo_88159

noncomputable def laplacian {k : ℕ} (P : MvPolynomial (Fin k) ℝ) : MvPolynomial (Fin k) ℝ :=
  ∑ i : Fin k, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

noncomputable def orthAct {k : ℕ} (Q : Matrix.orthogonalGroup (Fin k) ℝ)
    (P : MvPolynomial (Fin k) ℝ) : MvPolynomial (Fin k) ℝ :=
  MvPolynomial.aeval (fun i : Fin k => ∑ j : Fin k, MvPolynomial.C (Q.1 i j) * MvPolynomial.X j) P

theorem main :
    ∀ (k : ℕ) (Q : Matrix.orthogonalGroup (Fin k) ℝ) (P : MvPolynomial (Fin k) ℝ),
      laplacian (orthAct Q P) = orthAct Q (laplacian P) := by
  sorry

end OMA.S_mo_88159
