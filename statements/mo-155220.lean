import Mathlib

/-!
# Half-wave group e^{it sqrt(-Delta_g)} for large t

Source: https://mathoverflow.net/questions/155220
Credit: @pankajarm

What is stated: the periodicity part of the question for the round sphere S^n, n at least 2,
at the level of the spectrum. The eigenvalues of -Delta on S^n are k(k+n-1), k = 0, 1, 2, ...
(spherical harmonics of degree k), so the half-wave operator e^{iT sqrt(-Delta)} acts on degree k
harmonics by exp(i T sqrt(k(k+n-1))). First conjunct: there is no T > 0 with
exp(i T sqrt(k(k+n-1))) = 1 for all k, i.e. the half-wave group itself is never periodic.
Second conjunct: for the shifted operator P = sqrt(-Delta + ((n-1)/2)^2) one has
exp(2 pi i sqrt(k(k+n-1) + ((n-1)/2)^2)) = (-1)^(n-1) for every k, i.e. e^{2 pi i P} = (-1)^(n-1) Id,
so the corrected group is periodic (period 2 pi up to the sign, 4 pi exactly), matching the
period 2 pi of the geodesic flow.
Reading choices: the operators are described through their eigenvalues on the spherical-harmonic
decomposition (spectral theorem); n is a natural number at least 2 (for n = 1 the eigenvalues are
integers and the group is 2 pi periodic); the sign convention of the time variable does not matter.
Asks left out: an explicit formula for the kernel at all times t, and general manifolds.
How it is settled: proved; for a prime p > n, the equations T sqrt n and T sqrt(p(p+n-1)) in
2 pi Z force n p (p+n-1) to be a rational square, contradicted by the p-adic valuation;
the second part is sqrt((k+(n-1)/2)^2) = k+(n-1)/2.
-/

namespace OMA.S_mo_155220

theorem main : ∀ n : ℕ, 2 ≤ n →
    (¬ ∃ T : ℝ, 0 < T ∧ ∀ k : ℕ,
        Complex.exp (Complex.I * (T : ℂ) * (Real.sqrt ((k : ℝ) * ((k : ℝ) + n - 1)) : ℂ)) = 1) ∧
    (∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I *
        (Real.sqrt ((k : ℝ) * ((k : ℝ) + n - 1) + (((n : ℝ) - 1) / 2) ^ 2) : ℂ)) =
        (-1) ^ (n - 1)) := by sorry

end OMA.S_mo_155220
