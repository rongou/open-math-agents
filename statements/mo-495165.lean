import Mathlib

/-!
# S-ramified extensions and Hilbert modular forms

Source: https://mathoverflow.net/questions/495165
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The source is a question with no answers posted: given a totally real field `F` of even degree,
  a Hilbert cusp form eigenform `f` of level `n`, an odd prime `p`, a prime above `p`, the
  continuous `p`-adic representation `rho` associated to `f` at that prime (with unspecified
  determinant and trace properties), the set `S` of primes dividing `p*n`, and `X_S` the Galois
  group of the maximal abelian pro-`p` extension of `F` unramified outside `S`, it asks whether
  information about the `Z_p`-torsion of `X_S` can be obtained from the image of `rho`.
* The question is converted to the corresponding existence assertion: the `Z_p`-torsion
  submodule of `X_S` (elements killed by some power of `p`) admits an injective group
  homomorphism into the image of `rho`, read additively. In other words, the torsion structure
  of `X_S` is carried by a subgroup of the image of `rho`.
* Encoding: `F` is a number field (Mathlib `NumberField`) with the totally real hypothesis
  written out (every embedding into the complex numbers factors through the reals) and even
  degree written as `Even (finrank_Q F)`. The level `n` and the prime above `p` are ideals of
  the ring of integers, and `S` is the finset of prime ideals dividing `p * n`, with both
  inclusions recorded. `X_S` is encoded additively as a compact totally disconnected abelian
  group with a `Z_p`-module structure, together with a surjective continuous homomorphism from
  the absolute Galois group of `F` (in its Krull topology) onto it; maximality and the
  unramified-outside-`S` condition are part of the intended reading of this quotient, since
  Mathlib has no ramification theory for the maximal `S`-ramified abelian pro-`p` extension.
  The Hilbert cusp form `f` itself and its Hecke eigenvalues are not encoded, as neither Hilbert
  modular forms nor their attached Galois representations exist in Mathlib; `rho` is encoded
  directly as a continuous homomorphism from the absolute Galois group to `GL_2(Z_p)`, as the
  representation associated to `f` at the chosen prime above `p` in the source. Of the
  parenthetical determinant and trace properties in the source, only the determinant is encoded,
  as the assertion that the determinant character of `rho` factors through `X_S` (so is
  unramified outside `S` and pro-`p` in the intended reading); the source does not specify the
  trace property, so none is assumed.
* Research behind this reading: the structure of `X_S` and its torsion is classical Iwasawa and
  class-field theory (the `S`-ramified torsion studied e.g. by Gras, Practice of incomplete
  `p`-ramification over a number field, arXiv:1904.10707, and the `S`-ramified Iwasawa modules
  of Itoh-Mizusawa-Ozaki), and `p`-adic Galois representations attached to Hilbert modular forms
  are constructed by Taylor (Invent. Math. 98 (1989) 265-280) with `p`-adic Hodge properties by
  Saito and Skinner. No published result relating the torsion of `X_S` to the image of the
  representation attached to a Hilbert cusp form was found, so this is a statement-only
  formalization of the question as posed, with the body of `main` staying `sorry` by design.
-/

namespace OMA.S_mo_495165

/-- Data of the source question: a totally real number field `F` of even degree, an odd prime
`p`, a level ideal, the set `S` of primes dividing `p` times the level, a chosen prime above
`p`, the additive form of `X_S`, and the continuous representation `rho` attached to a Hilbert
cusp form eigenform of that level at the chosen prime. -/
structure SRamifiedData
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (XS : Type)
    [AddCommGroup XS] [Module (PadicInt p) XS]
    [TopologicalSpace XS] [CompactSpace XS] [TotallyDisconnectedSpace XS] where
  /-- `p` is odd. -/
  hpodd : Odd p
  /-- `F` is totally real: every embedding into the complex numbers is a real embedding. -/
  totallyReal : ∀ σ : F →+* ℂ, ∃ τ : F →+* ℝ, ∀ x : F, σ x = (τ x : ℂ)
  /-- `F` has even degree over the rationals. -/
  evenDegree : Even (Module.finrank ℚ F)
  /-- The level `n` of the Hilbert cusp form, an ideal of the ring of integers. -/
  level : Ideal (NumberField.RingOfIntegers F)
  /-- The chosen prime of `F` above `p` at which `rho` is attached. -/
  primeAbove : Ideal (NumberField.RingOfIntegers F)
  /-- The chosen prime above `p` is prime. -/
  primeAbove_prime : Ideal.IsPrime primeAbove
  /-- The chosen prime lies above `p`. -/
  primeAbove_above : primeAbove ∣ Ideal.span {(p : NumberField.RingOfIntegers F)}
  /-- The finite set `S` of primes of `F` dividing `p * n`. -/
  S : Finset (Ideal (NumberField.RingOfIntegers F))
  /-- Every prime in `S` is prime and divides `p * n`. -/
  S_prime_dvd : ∀ P ∈ S, Ideal.IsPrime P ∧
    P ∣ Ideal.span {(p : NumberField.RingOfIntegers F)} * level
  /-- Every prime dividing `p * n` lies in `S`. -/
  S_maximal : ∀ P : Ideal (NumberField.RingOfIntegers F), Ideal.IsPrime P →
    P ∣ Ideal.span {(p : NumberField.RingOfIntegers F)} * level → P ∈ S
  /-- The quotient map from the absolute Galois group of `F` onto `X_S` (written multiplicatively):
  surjective, as `X_S` is that Galois group, and continuous for the Krull topology. -/
  toXS : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Multiplicative XS
  toXS_surjective : Function.Surjective toXS
  toXS_continuous : Continuous toXS
  /-- The continuous `p`-adic representation `rho` attached to the Hilbert cusp form at the
  chosen prime above `p`, valued in `GL_2(Z_p)`. -/
  rho : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →*
    (Matrix (Fin 2) (Fin 2) (PadicInt p))ˣ
  rho_continuous : Continuous rho
  /-- Determinant property of `rho` (the part specified in the source): the determinant
  character factors through `X_S`, i.e. through the maximal abelian pro-`p` extension
  unramified outside `S`. -/
  det_through_XS : ∃ φ : Multiplicative XS →* (PadicInt p)ˣ,
    ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
      Matrix.det ((rho σ : (Matrix (Fin 2) (Fin 2) (PadicInt p))ˣ) :
        Matrix (Fin 2) (Fin 2) (PadicInt p)) =
      ((φ (toXS σ) : (PadicInt p)ˣ) : PadicInt p)

/-- The `Z_p`-torsion submodule of `X_S`: the union of the kernels of multiplication by `p^k`,
for `k` ranging over the naturals. -/
noncomputable def torsionSubmodule {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    {XS : Type} [AddCommGroup XS] [Module (PadicInt p) XS]
    [TopologicalSpace XS] [CompactSpace XS] [TotallyDisconnectedSpace XS]
    (D : SRamifiedData F p XS) : Submodule (PadicInt p) XS :=
  ⨆ k : ℕ, LinearMap.ker
    (((p : PadicInt p) ^ k) • (LinearMap.id : XS →ₗ[PadicInt p] XS))

theorem main :
    ∀ {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] {XS : Type}
      [AddCommGroup XS] [Module (PadicInt p) XS]
      [TopologicalSpace XS] [CompactSpace XS] [TotallyDisconnectedSpace XS]
      (D : SRamifiedData F p XS),
      ∃ f : (↥(torsionSubmodule p D)) →+ Additive (MonoidHom.range D.rho),
        Function.Injective f := by
  sorry

end OMA.S_mo_495165
