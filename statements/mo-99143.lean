import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Specialization closure and Zariski closedness of the support of a module

Source: https://mathoverflow.net/questions/99143 (question body)

The question notes that the usual support of a module `M` over a commutative ring `R` —
the set of prime ideals `p` at which the localization `M_p` is nonzero — is closed under
specialization, and that for finitely generated modules the support is Zariski closed in
`PrimeSpectrum R` (equal to the zero locus `V(Ann M)`).

We formalize both statements for any commutative ring `R` and `R`-module `M`:
1. `Module.support R M` is closed under specialization: if `p, q : PrimeSpectrum R` satisfy
   `p.asIdeal ≤ q.asIdeal` and `p ∈ Module.support R M`, then `q ∈ Module.support R M`.
2. If `M` is finitely generated (`Module.Finite R M`), then
   `Module.support R M = PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R)` and
   `IsClosed (Module.support R M)` in `PrimeSpectrum R`.

Conventions: `Module.support`, `PrimeSpectrum`, `PrimeSpectrum.zeroLocus`, and
`Module.annihilator` from Mathlib.

Credit: @yhay81

Not stated: Hopkins–Neeman / Thomason derived tensor product support, `ℚ_p` and `ℚ_p/ℤ_p`
as `ℤ_p`-modules, and simplicial nerves of the poset of prime ideals.
-/

namespace OMA.S_mo_99143

theorem main :
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
      (p q : PrimeSpectrum R),
      p.asIdeal ≤ q.asIdeal → p ∈ Module.support R M → q ∈ Module.support R M) ∧
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M],
      Module.support R M = PrimeSpectrum.zeroLocus (Module.annihilator R M : Set R) ∧
      IsClosed (Module.support R M)) := by
  sorry

end OMA.S_mo_99143
