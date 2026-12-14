import Mathlib

/-!
# Infinite tamely ramified $p$-extensions of $\mathbb{Q}$ contain infinite unramified subextensions?

Source: https://mathoverflow.net/questions/439646 (MathOverflow question, no answers)

The source says: "Let $p$ be a prime. By a $p$-extension we mean a Galois extension whose Galois
group is a $p$-group. Let $L$ be an infinite tamely ramified $p$-extension of $\mathbb{Q}$, i.e.
all primes ramified in $L/\mathbb{Q}$ are tamely ramified. Question: Are there intermediate fields
$L\supset K\supset F\supset\mathbb{Q}$ such that $F/\mathbb{Q}$ is finite and $K/F$ is an infinite
everywhere unramified $p$-extension?"

Added hypothesis from the comments. In the comments under the question (2023-01-30), Joachim König
points out that the compositum of infinitely many tame `C_p`-extensions of `ℚ` is an infinite tame
abelian `p`-extension, and for an abelian `L` every unramified `K/F` is finite (finiteness of the
class group), so the question as first written has answer no. The asker replies that `L/ℚ` should
also be assumed unramified outside a finite set of primes. The question body was never edited;
`main` includes this added condition, since that is the question the asker means.

What is stated: a single `main` that says "there exist `F`, `K` with `L ⊇ K ⊇ F ⊇ ℚ`, `F` a
number field, and `K/F` an infinite everywhere unramified Galois `p`-extension", for every prime
`p` and every infinite tamely ramified `p`-extension `L/ℚ` that is unramified outside a finite set
of primes. Nothing is proved or refuted here; the body of `main` is a placeholder.

Conventions (the standard readings):
* `L` is a field with an algebra structure over `ℚ`; intermediate fields are `IntermediateField ℚ L`.
* A `p`-extension `L/ℚ` is a Galois extension whose Galois group is a pro-`p` group. For Galois `L`
  this is equivalent to: every finite subextension has `p`-power degree over `ℚ`.
* `L/ℚ` is tamely ramified: for every finite subextension `M` and every prime `𝔓` of `𝓞 M` over a
  prime `ℓ`, the ramification index `e(𝔓 | ℓ)` is prime to `ℓ`. Primes that are unramified have
  `e = 1`, so this is exactly the condition on the ramified primes.
* `L/ℚ` is unramified outside a finite set of primes: there is a finite set `S` of primes such
  that for every finite subextension `M`, every prime `𝔓` of `𝓞 M` over a prime `ℓ ∉ S` has
  `e(𝔓 | ℓ) = 1` (residue field extensions of finite fields are separable, so this is
  "unramified").
* "Infinite" means `[L : ℚ] = ∞`, and `K/F` infinite means `K` is not finite-dimensional over `F`.
* `F/ℚ` finite means `F` is a number field (`NumberField F`).
* `K/F` is a `p`-extension in the same sense as above, relative to `F`: Galois, and every finite
  subextension of `K/F` has `p`-power degree over `F`.
* "Everywhere unramified" is the usual Hilbert-class-field meaning, so it includes the infinite
  places: every finite intermediate field `M` with `F ≤ M ≤ K` is unramified over `F` at all finite
  primes (`Algebra.Unramified` of the rings of integers) and at all infinite places
  (`IsUnramifiedAtInfinitePlaces`, so no real place of `F` becomes complex in `M`). For odd `p`
  infinite places never ramify in a `p`-extension; for `p = 2` the answer is the same under either
  reading (if `L` is not totally real, enlarge `F` and `K` by a totally imaginary finite Galois
  subextension of `L`).
-/

open scoped NumberField

namespace OMA.S_mo_439646

variable {L : Type*} [Field L] [Algebra ℚ L]

/-- The inclusion `F → K` of subfields of `L` with `F ≤ K`, as a ring homomorphism. -/
def inclRingHom {F K : IntermediateField ℚ L} (h : F ≤ K) : F →+* K where
  toFun x := ⟨x.1, h x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `L/ℚ` is a `p`-extension: it is Galois and every finite subextension has `p`-power degree.
For Galois `L` this says that the Galois group is a pro-`p` group. -/
def IsPExtension (p : ℕ) (L : Type*) [Field L] [Algebra ℚ L] : Prop :=
  IsGalois ℚ L ∧
    ∀ M : IntermediateField ℚ L, FiniteDimensional ℚ M → ∃ n : ℕ, Module.finrank ℚ M = p ^ n

/-- `L/ℚ` is tamely ramified: for every finite subextension `M`, every prime `𝔓` of `𝓞 M` lying
over a prime `ℓ` has ramification index prime to `ℓ`. -/
def IsTamelyRamified (L : Type*) [Field L] [Algebra ℚ L] : Prop :=
  ∀ (M : IntermediateField ℚ L) [NumberField M] (ℓ : ℕ), ℓ.Prime →
    ∀ 𝔓 : Ideal (𝓞 M), 𝔓.IsPrime →
      Ideal.comap (algebraMap ℤ (𝓞 M)) 𝔓 = Ideal.span {(ℓ : ℤ)} →
        Nat.Coprime (𝔓.ramificationIdx ℤ) ℓ

/-- `L/ℚ` is unramified outside a finite set of primes: there is a finite set `S` such that for
every finite subextension `M`, every prime `𝔓` of `𝓞 M` lying over a prime `ℓ ∉ S` has
ramification index `1`. -/
def IsUnramifiedOutsideFiniteSet (L : Type*) [Field L] [Algebra ℚ L] : Prop :=
  ∃ S : Finset ℕ, ∀ (M : IntermediateField ℚ L) [NumberField M] (ℓ : ℕ), ℓ.Prime → ℓ ∉ S →
    ∀ 𝔓 : Ideal (𝓞 M), 𝔓.IsPrime →
      Ideal.comap (algebraMap ℤ (𝓞 M)) 𝔓 = Ideal.span {(ℓ : ℤ)} →
        𝔓.ramificationIdx ℤ = 1

/-- `K/F` is an infinite `p`-extension: Galois, every finite subextension has `p`-power degree over
`F`, and `K` is not finite-dimensional over `F`. -/
def IsInfinitePExtension (p : ℕ) {F K : IntermediateField ℚ L} (h : F ≤ K) : Prop :=
  letI : Algebra F K := (inclRingHom h).toAlgebra
  IsGalois F K ∧
    (∀ M : IntermediateField F K, FiniteDimensional F M → ∃ n : ℕ, Module.finrank F M = p ^ n) ∧
    ¬ FiniteDimensional F K

/-- `K/F` is everywhere unramified: every finite intermediate field `M` with `F ≤ M ≤ K` is
unramified over `F` at all finite primes and at all infinite places. -/
def IsEverywhereUnramified (F K : IntermediateField ℚ L) [NumberField F] : Prop :=
  ∀ (M : IntermediateField ℚ L) [NumberField M] (hFM : F ≤ M), M ≤ K →
    letI : Algebra F M := (inclRingHom hFM).toAlgebra
    Algebra.Unramified (𝓞 F) (𝓞 M) ∧ IsUnramifiedAtInfinitePlaces F M

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (L : Type) [Field L] [Algebra ℚ L],
      IsPExtension p L → IsTamelyRamified L → IsUnramifiedOutsideFiniteSet L →
      ¬ FiniteDimensional ℚ L →
        ∃ (F : IntermediateField ℚ L) (_ : NumberField F) (K : IntermediateField ℚ L)
          (h : F ≤ K), IsInfinitePExtension p h ∧ IsEverywhereUnramified F K := by
  sorry

end OMA.S_mo_439646
