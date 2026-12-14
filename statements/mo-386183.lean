import Mathlib

/-!
# Injective hulls of R/p over R (Matlis theory)
Source: https://mathoverflow.net/questions/386183
The asker knows the case R = Z (injective hull of Z/p is Z(p^infinity)) and asks whether there is a
theory of the injective hull of R/p as an R-module for a prime ideal p. This is Matlis theory.
Claim formalized: let R be a commutative Noetherian ring, p a prime ideal, E an injective
R-module and iota : R/p -> E an injective R-linear map which is an essential extension (every
nonzero submodule of E meets the image of iota), i.e. E is an injective hull of R/p. Then
(1) the only associated prime of E is p,
(2) every element of R outside p acts bijectively on E (so E is a module over the localization R_p),
(3) every element of E is killed by some power of p.
These are the standard structure results of Matlis (Bruns-Herzog, Cohen-Macaulay Rings, 3.2).
For R = Z, p = (q) they recover that Z(q^infinity) is q-primary torsion with all integers prime
to q acting bijectively.
-/

namespace OMA.S_mo_386183

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime]
    (E : Type) [AddCommGroup E] [Module R E] [Module.Injective R E]
    (ι : (R ⧸ p) →ₗ[R] E), Function.Injective ι →
    (∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥) →
    (associatedPrimes R E = {p} ∧
      (∀ s : R, s ∉ p → Function.Bijective (fun e : E => s • e)) ∧
      (∀ e : E, ∃ n : ℕ, ∀ a ∈ p ^ n, a • e = 0)) := by
  sorry

end OMA.S_mo_386183
