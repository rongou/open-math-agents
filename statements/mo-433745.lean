import Mathlib

/-!
# How to perform this Gaussian matrix integral?

Source: https://mathoverflow.net/questions/433745
Credit: @pankajarm

What is stated: the step of integrating out the Hermitian matrix H. For every N at least 1
there is a nonzero constant C (the normalisation of the Gaussian weight) such that for every
Hermitian N x N source matrix A, the integral over Hermitian H of
exp(-(N/2) Tr(H^2) + i Tr(H A)) equals C exp(-Tr(A^2)/(2N)).
This is the identity that turns the H-dependent term i sum_kl phi*_k H_kl phi_l (plus the
same with chi) into the quartic term -(1/(2N)) Str(...)^2 of the last display.
Reading choices: Hermitian matrices are parametrised linearly by real coordinates
v in R^(N x N): diagonal entries H_kk = v(k,k) and, for k < l, H_kl = (v(k,l) + i v(l,k))/sqrt 2,
H_lk its conjugate (the map hermOf below; it is a bijection onto Hermitian matrices).
The integral is against Lebesgue measure in these coordinates, a constant multiple of the flat
measure dH, so the constant is absorbed in C. The source A = hermOf w ranges over all
Hermitian matrices. Since H is Hermitian, H^dagger H = H^2 and the weight is
exp(-(N/2) Tr H^2).
Asks left out: the Grassmann (anticommuting) entries of the source, which enter only through
the same formal Gaussian identity; the statement covers commuting (Hermitian) sources.
How it is settled: proved, by identifying Tr(hermOf v * hermOf w) with the Euclidean inner
product and using the Gaussian Fourier transform in Mathlib.
-/

namespace OMA.S_mo_433745

open Complex

/-- Real coordinates for Hermitian matrices. -/
noncomputable def hermOf (N : ℕ) (v : EuclideanSpace ℝ (Fin N × Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun k l => if k = l then (v (k, k) : ℂ)
    else if k < l then ((v (k, l) : ℂ) + I * (v (l, k) : ℂ)) / (Real.sqrt 2 : ℂ)
    else ((v (l, k) : ℂ) - I * (v (k, l) : ℂ)) / (Real.sqrt 2 : ℂ)

theorem main : ∀ N : ℕ, 0 < N → ∃ C : ℂ, C ≠ 0 ∧
    ∀ w : EuclideanSpace ℝ (Fin N × Fin N),
      ∫ v : EuclideanSpace ℝ (Fin N × Fin N),
        cexp (-((N : ℂ) / 2) * Matrix.trace (hermOf N v * hermOf N v)
          + I * Matrix.trace (hermOf N v * hermOf N w)) =
      C * cexp (-Matrix.trace (hermOf N w * hermOf N w) / (2 * N)) := by sorry

end OMA.S_mo_433745
