import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Connectedness of `Spec(R)` via triviality of idempotents

Source: https://mathoverflow.net/questions/349702, question body ("over a noetherian ring
$A$, with $\operatorname{Spec}(A)$ connected").

In Mathlib, the prime spectrum of a commutative ring `R` is `PrimeSpectrum R` with the
Zariski topology, and connectedness is `ConnectedSpace (PrimeSpectrum R)`. We formalize
the standard characterization: `PrimeSpectrum R` is connected if and only if `R` is
nontrivial and has no nontrivial idempotents (`∀ e : R, e * e = e → e = 0 ∨ e = 1`).

Credit: @yhay81

Not stated here: Bass's theorem that every projective module of infinite type over a
noetherian ring with connected spectrum is free, or its generalization to non-affine
connected noetherian schemes.
-/

namespace OMA.S_mo_349702

theorem main :
    ∀ (R : Type) [CommRing R],
      ConnectedSpace (PrimeSpectrum R) ↔
        (Nontrivial R ∧ ∀ e : R, e * e = e → e = 0 ∨ e = 1) := by
  sorry

end OMA.S_mo_349702
