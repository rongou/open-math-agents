import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# MathOverflow 449226: Explicit construction for Cohen's `p`-ring with imperfect residue field

Let `p > 0` be a prime. A `p`-ring (Cohen ring) is a complete discrete valuation ring `A` with
residue field `k` of characteristic `p` such that `p` is a uniformizer. When `k` is perfect, the
ring of `p`-typical Witt vectors `W(k)` provides an explicit construction. What happens when `k` is
imperfect, and how can a Cohen `p`-ring be constructed explicitly?

We establish:

1. **Exact characterization of when `W(k)` is a `p`-ring**:
   For every prime `p` and every field `k` of characteristic `p`, the principal ideal `(p)` in
   `WittVector p k` equals the kernel of the residue map `WittVector.constantCoeff : W(k) →+* k`
   if and only if `k` is perfect (`∀ y : k, ∃ x : k, x ^ p = y`). In particular, when `k` is
   imperfect, `W(k)` fails to have `p` as a uniformizer.

2. **Explicit Cohen `p`-ring construction for imperfect residue fields**:
   For every prime `p` and every index type `I` (parametrizing a `p`-basis), let
   `primeIdealP p I = ker(ℤ[X_i : i ∈ I] → 𝔽_p[X_i : i ∈ I]) = (p)`, let `localizedPoly p I` be
   the localization `ℤ[X_i : i ∈ I]_(p)`, and let `CohenRing p I` be its `p`-adic completion
   `AdicCompletion (Ideal.span {p}) (localizedPoly p I)`. We prove that `CohenRing p I` is an
   integral domain and a `p`-adically complete discrete valuation ring with maximal ideal `(p)`
   and residue field isomorphic to `𝔽_p(X_i : i ∈ I) = FractionRing (MvPolynomial I (ZMod p))`.

3. **Imperfect witness and sharp contrast with `W(k)`**:
   Whenever `I` is nonempty, the residue field `k = FractionRing (MvPolynomial I (ZMod p))` is
   imperfect, so `WittVector p k` does not have `(p)` as its maximal ideal, whereas `CohenRing p I`
   explicitly realizes Cohen's `p`-ring with residue field `k`.
-/

namespace OMA.S_mo_449226

/-- The prime ideal `(p)` in `ℤ[X_i : i ∈ I]`, defined as the kernel of reduction modulo `p`
to the integral domain `𝔽_p[X_i : i ∈ I]`. -/
noncomputable def primeIdealP (p : ℕ) [Fact p.Prime] (I : Type*) : Ideal (MvPolynomial I ℤ) :=
  RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p)))

/-- Primality of `primeIdealP p I` since `MvPolynomial I (ZMod p)` is an integral domain. -/
instance primeIdealP_isPrime (p : ℕ) [Fact p.Prime] (I : Type*) :
    (primeIdealP p I).IsPrime :=
  RingHom.ker_isPrime _

/-- The localization `ℤ[X_i : i ∈ I]_(p)` at the prime ideal `(p)`. -/
abbrev localizedPoly (p : ℕ) [Fact p.Prime] (I : Type*) :=
  Localization.AtPrime (primeIdealP p I)

/-- Explicit Cohen `p`-ring `C_p(I)` with residue field `𝔽_p(X_i : i ∈ I)`:
the `p`-adic completion of the localized polynomial ring `ℤ[X_i : i ∈ I]_(p)`. -/
abbrev CohenRing (p : ℕ) [Fact p.Prime] (I : Type*) :=
  AdicCompletion (Ideal.span {(p : localizedPoly p I)}) (localizedPoly p I)

/-- Main theorem for MathOverflow 449226:
1. Over a field `k` of characteristic `p`, `(p) = ker(constantCoeff : W(k) → k)` iff `k` is
   perfect.
2. For every prime `p` and every index type `I`, `CohenRing p I` is a `p`-adically complete
   discrete valuation ring with uniformizer `p` (maximal ideal `(p)`) and residue field
   `FractionRing (MvPolynomial I (ZMod p))`.
3. Whenever `I` is nonempty, `FractionRing (MvPolynomial I (ZMod p))` is imperfect, so `W(k)`
   fails to be a `p`-ring while `CohenRing p I` explicitly constructs Cohen's `p`-ring. -/
theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p],
      (Ideal.span {(p : WittVector p k)} =
        RingHom.ker (WittVector.constantCoeff (p := p) (R := k))) ↔
      (∀ y : k, ∃ x : k, x ^ p = y)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (I : Type*),
      ∃ (_ : IsDomain (CohenRing p I)) (_ : IsDiscreteValuationRing (CohenRing p I)),
        IsLocalRing.maximalIdeal (CohenRing p I) = Ideal.span {(p : CohenRing p I)} ∧
        IsAdicComplete (Ideal.span {(p : CohenRing p I)}) (CohenRing p I) ∧
        Nonempty ((CohenRing p I ⧸ Ideal.span {(p : CohenRing p I)}) ≃+*
          FractionRing (MvPolynomial I (ZMod p)))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (I : Type*) [Nonempty I],
      (∃ t : FractionRing (MvPolynomial I (ZMod p)),
        ∀ x : FractionRing (MvPolynomial I (ZMod p)), x ^ p ≠ t) ∧
      Ideal.span {(p : WittVector p (FractionRing (MvPolynomial I (ZMod p))))} ≠
        RingHom.ker (WittVector.constantCoeff (p := p)
          (R := FractionRing (MvPolynomial I (ZMod p))))) := by
  sorry

end OMA.S_mo_449226
