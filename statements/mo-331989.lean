import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.Defs

/-! # Functorial subscheme structure on non-locally closed subsets
Source: https://mathoverflow.net/questions/331989
Credit: @yhay81

The question asks whether locally closed subsets are the most general class
of subsets of a scheme that admit a functorial compatible scheme structure
(with surjective map on structure sheaves / stalk maps, as in localization
at a prime or the residue field Spec(κ(p)) → Spec(R)).
We formalize and disprove the claim that for every commutative ring R, prime
ideal p of R, and localization S of R at p (`IsLocalization p.primeCompl S`),
the image of `Spec(S) → Spec(R)` is locally closed in `Spec(R)`: for R = ℤ,
p = (0), and S = ℚ (both the local ring and residue field at the generic point),
the image is the singleton `{(0)}`, which is not locally closed in `Spec(ℤ)`.
-/
namespace OMA.S_mo_331989

theorem main :
    ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
      (p : Ideal R) [p.IsPrime] [IsLocalization p.primeCompl S],
      IsLocallyClosed (Set.range (PrimeSpectrum.comap (algebraMap R S))) := by
  sorry

end OMA.S_mo_331989
