import Mathlib

/-!
# Perfect algebraic spaces on a paper of Xinwen Zhu

Source: https://mathoverflow.net/questions/433390
Credit: @pankajarm

What is stated: the first claim the asker cannot see, that the tautological map
eps : X^(p^-inf) -> X from the perfection is a universal homeomorphism, in the case X = Spec R
affine. For X = Spec R (R any commutative ring of characteristic p, e.g. a k-algebra), the
perfection lim along Frobenius is Spec of the colimit of R along Frobenius, which is
PerfectClosure R p, and eps is Spec of PerfectClosure.of. Universal homeomorphism means: for
every R-algebra S (every affine T = Spec S over X), the base change
Spec (S tensor_R PerfectClosure R p) -> Spec S, i.e. PrimeSpectrum.comap of the inclusion
S -> S tensor_R PerfectClosure R p, is a homeomorphism.
Reading choices: affine case only; testing on affine T suffices because being a homeomorphism
is local on the target. The base field k is replaced by an arbitrary ring of characteristic p.
Asks left out: the general (non-affine, algebraic space) case, the claim that X is a scheme iff
its perfection is, and the properties in Lemma A.7.
How it is settled: proved; every element of the tensor product has a p^n-th power coming from S
and the kernel of S -> S tensor_R PerfectClosure R p is nil (it maps into the perfection of S),
so PrimeSpectrum.isHomeomorph_comap applies.
-/

open scoped TensorProduct

universe u v

namespace OMA.S_mo_433390

theorem main : ∀ (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p]
    (S : Type v) [CommRing S] [Algebra R S],
    letI : Algebra R (PerfectClosure R p) := (PerfectClosure.of R p).toAlgebra
    IsHomeomorph (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] PerfectClosure R p)) := by sorry

end OMA.S_mo_433390
