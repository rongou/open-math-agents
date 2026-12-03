import Mathlib

/-!
# Magnetic advection and Gauss law for the semi-discrete scheme

Mingdong He, Patrick E. Farrell, Kaibo Hu, and Boris D. Andrews,
*Helicity-preserving finite element discretization for magnetic relaxation*,
Theorem 3.2(1)–(2) in v2, equations (3.2a)–(3.2b).
https://arxiv.org/abs/2501.11654v2

The discrete curl and divergence are maps of the finite element subcomplex.
The weak induction equation implies the strong discrete advection equation
and preserves zero divergence from the initial condition. Exactness at
the discrete divergence space then gives a discrete magnetic potential.
-/

open Set
open scoped InnerProductSpace

namespace OMA.S_arxiv_2501_11654

theorem main : ∀ {Hcurl Hdiv Hvol : Type*}
    [NormedAddCommGroup Hcurl] [NormedSpace ℝ Hcurl]
    [NormedAddCommGroup Hdiv] [InnerProductSpace ℝ Hdiv]
    [NormedAddCommGroup Hvol] [NormedSpace ℝ Hvol]
    (curl : Hcurl →L[ℝ] Hdiv) (div : Hdiv →L[ℝ] Hvol)
    (hcomplex : ∀ e, div (curl e) = 0)
    (hexact : ∀ b, div b = 0 → ∃ a, curl a = b)
    (B : ℝ → Hdiv) (E : ℝ → Hcurl) (dB : ℝ → Hdiv)
    (B₀ : Hdiv) (hB₀ : B 0 = B₀) (hdiv₀ : div B₀ = 0)
    (hderiv : ∀ t ∈ Ici 0, HasDerivWithinAt B (dB t) (Ici 0) t)
    (hweak : ∀ t ∈ Ici 0, ∀ C : Hdiv, ⟪dB t, C⟫_ℝ + ⟪curl (E t), C⟫_ℝ = 0),
    ∀ t ∈ Ici 0, dB t + curl (E t) = 0 ∧
      div (B t) = div B₀ ∧ div (B t) = 0 ∧ ∃ A, curl A = B t := by
  sorry

end OMA.S_arxiv_2501_11654
