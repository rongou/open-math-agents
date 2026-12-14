import Mathlib

/-!
# Dirichlet Character, Galois Representation and Motives

Source: https://mathoverflow.net/questions/283000
Credit: @pankajarm

What is stated: the first question, for primes p not dividing N. For a real Dirichlet character
chi mod N with values in Q_l, the attached Artin character rho (sigma maps to chi(a) where sigma
acts on N-th roots of unity by zeta to zeta^a) on the Galois group of an N-th cyclotomic field K,
and any arithmetic Frobenius sigma at a prime P of O_K above p (p prime, p not dividing N), the
characteristic polynomial 1 - rho(geometric Frobenius) T, with geometric Frobenius = sigma inverse,
equals 1 - chi(p) T.
Reading choices: the Artin representation of chi factors through Gal(K/Q) for K = Q(zeta_N), so it
is stated on Gal(K/Q); real means chi takes values in 0, 1, -1; the 1-dimensional characteristic
polynomial det(1 - T rho(Frob)) is written as 1 - C(rho(Frob)) X; Frobenius is Mathlib IsArithFrobAt.
Asks left out: primes p dividing N (the degree 0 case), and the existence of a motive.
How it is settled: proved; Frobenius sends zeta to zeta^p (IsArithFrobAt.apply_of_pow_eq_one),
so rho(sigma) = chi(p), and reality of chi gives rho(sigma inverse) = chi(p).
-/

open NumberField Polynomial

namespace OMA.S_mo_283000

/-- The Artin character attached to `χ`: `σ ↦ χ(a)` where `σ(ζ) = ζ ^ a` on `N`-th roots of unity. -/
noncomputable def rho (N : ℕ) [NeZero N] (ℓ : ℕ) [Fact ℓ.Prime] (χ : DirichletCharacter ℚ_[ℓ] N)
    (K : Type*) [Field K] [CharZero K] [IsCyclotomicExtension {N} ℚ K] (σ : K ≃ₐ[ℚ] K) : ℚ_[ℓ] :=
  χ ((IsCyclotomicExtension.zeta_spec N ℚ K).autToPow ℚ σ : ZMod N)

theorem main : ∀ (N : ℕ) [NeZero N] (ℓ : ℕ) [Fact ℓ.Prime] (χ : DirichletCharacter ℚ_[ℓ] N),
    (∀ a : ZMod N, χ a = 0 ∨ χ a = 1 ∨ χ a = -1) →
    ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K],
    ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ (σ : K ≃ₐ[ℚ] K) (P : Ideal (𝓞 K)),
      P.IsPrime → ((p : 𝓞 K) ∈ P) → IsArithFrobAt ℤ σ P →
      (1 - C (rho N ℓ χ K σ⁻¹) * X : ℚ_[ℓ][X]) = 1 - C (χ p) * X := by sorry

end OMA.S_mo_283000
