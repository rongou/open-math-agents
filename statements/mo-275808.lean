import Mathlib

namespace OMA.S_mo_275808

open Filter NumberField
open scoped BigOperators Topology

noncomputable def localEulerFactor (F : Type*) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (s : ℂ) : ℂ :=
  ∏ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F),
    (1 - (Ideal.absNorm P : ℂ) ^ (-s))⁻¹

noncomputable def partialEulerProduct (K : Type*) [Field K] [NumberField K]
    (s : ℂ) (N : ℕ) : ℂ :=
  ∏ p ∈ Finset.range N, if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    localEulerFactor K p s / localEulerFactor (maximalRealSubfield K) p s
  else 1

/--
Job Rauch, https://mathoverflow.net/questions/275808.

For a quartic non-Galois CM field, does the increasing-prime product of
the local Euler-factor ratios at `s = 1` equal the limit at `s = 1` of
the infinite product of the ratios?

The opening two paragraphs specify the field and its maximal totally real
subfield. The last equality in the display identifies the factors as
Dedekind zeta Euler factors, so each factor for a prime ideal `P` is
`(1 - (N P)^(-s))⁻¹`, with `N P` its absolute ideal norm. This restores
the outer inverses in the limit display and reads the initial formula for
`v_p` as the specialization at `s = 1`, as required by the first equality
of the limit display and continuity of the finite local factors.

The author's follow-up comment specifies products over `p < N`. The complex
limit is taken from `Re(s) > 1`, the domain of the Euler products in the
last displayed equality, as in reuns's summation-by-parts comment. The function
`E` gives the infinite product on that half-plane and `L` is the common limit.

Not stated here: the Euler-product identification with the zeta quotient
and the analytic class number formula, which motivate the interchange.

Numerical control with PARI/GP used the quartic field defined by
`X^4 + 6 X^2 + 7`, with Galois closure of group order 8 and maximal real
subfield defined by `X^2 - 2`. From prime ideal decompositions, the
products at 1 for cutoffs 1000, 10000 and 100000 were approximately
1.30518, 1.32369 and 1.31833. The zeta quotient at
`1.0001 + 0.0001 i` was approximately `1.31881 - 0.000074 i`.
-/
theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] [IsCMField K],
      Module.finrank ℚ K = 4 → ¬ IsGalois ℚ K →
      ∃ (E : ℂ → ℂ) (L : ℂ),
        Tendsto (partialEulerProduct K 1) atTop (𝓝 L) ∧
        (∀ s : ℂ, 1 < s.re → Tendsto (partialEulerProduct K s) atTop (𝓝 (E s))) ∧
        Tendsto E (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 L) := by
  sorry

end OMA.S_mo_275808
