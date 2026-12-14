import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# K-Theory of Infinite-Dimensional Projective Space

This file formalizes the algebraic core of MathOverflow 288876
("K-theory of the infinite dimensional projective space"):

By Quillen's projective bundle theorem, the Grothendieck ring of finite-dimensional
projective space over a base with K-theory ring `R` is the truncated polynomial ring
`K_0(P^n) ≅ R[t] / (t^{n+1})`, where `t = 1 - [O(-1)]`.

1. **Inverse system and ring homomorphism truncations**: The pullback along
   `P^n ↪ P^{n+1}` is the surjective truncation ring homomorphism
   `truncMap R n : R[t]/(t^{n+2}) →+* R[t]/(t^{n+1})`, and the canonical maps
   `powerSeriesTrunc R n : R⟦t⟧ → R[t]/(t^{n+1})` are surjective ring homomorphisms
   forming a compatible cone over the inverse system.
2. **Universal property of the inverse limit `lim_n K_0(P^n) ≅ R⟦t⟧`**:
   Every compatible sequence `(c_n)_{n ≥ 0}` in `∏_n K_0(P^n)` (with
   `truncMap R n (c (n + 1)) = c n`) arises from a **unique** formal power series
   `f ∈ R⟦t⟧`, establishing `K_0(P^∞_ind) ≅ R⟦t⟧` for the ind-scheme definition
   `P^∞_ind = colim_n P^n`.
3. **Invertibility of the tautological line bundle `[O(-1)] = 1 - t`**:
   In every `K_0(P^n)`, `(1 - t) * ∑_{k=0}^n t^k = 1`, and in `R⟦t⟧`,
   `(1 - t) * geomSeries R = 1` where `geomSeries R = ∑_{k=0}^∞ t^k` projects to
   the finite geometric sum in every `K_0(P^n)`.
4. **Strict separation between finite-support polynomial K-theory and `R⟦t⟧`**:
   For any nontrivial commutative ring `R`, the canonical embedding
   `R[t] →+* R⟦t⟧` is injective but not surjective; in particular `geomSeries R`
   lies outside the image of `R[t]`, reflecting the genuine divergence between
   different definitions of infinite-dimensional projective space.
-/

namespace OMA.S_mo_288876

/-- Truncation ideal `(X^{n+1}) ⊆ R[X]` defining `K_0(P^n) ≅ R[X]/(X^{n+1})`. -/
noncomputable def truncIdeal (R : Type*) [CommRing R] (n : ℕ) : Ideal (Polynomial R) :=
  Ideal.span {(Polynomial.X : Polynomial R) ^ (n + 1)}

/-- Grothendieck ring model `K_0(P^n) = R[X]/(X^{n+1})` over a commutative ring `R`. -/
abbrev K0Proj (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  Polynomial R ⧸ truncIdeal R n

/-- Pullback transition map `K_0(P^{n+1}) →+* K_0(P^n)` induced by `P^n ↪ P^{n+1}`. -/
noncomputable def truncMap (R : Type*) [CommRing R] (n : ℕ) : K0Proj R (n + 1) →+* K0Proj R n :=
  Ideal.Quotient.factor (by
    rw [truncIdeal, truncIdeal, Ideal.span_singleton_le_span_singleton]
    exact ⟨Polynomial.X, by ring⟩)

/-- Canonical truncation map `R⟦X⟧ → K_0(P^n) = R[X]/(X^{n+1})`. -/
noncomputable def powerSeriesTrunc (R : Type*) [CommRing R] (n : ℕ) (f : PowerSeries R) : K0Proj R n :=
  Ideal.Quotient.mk (truncIdeal R n) (PowerSeries.trunc (n + 1) f)

/-- The geometric series `∑_{k=0}^∞ X^k ∈ R⟦X⟧`, inverse to `[O(-1)] = 1 - X`. -/
noncomputable def geomSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk (fun _ => (1 : R))

/-- Core theorem for MathOverflow 288876:
(1) `powerSeriesTrunc R n` is a surjective ring homomorphism compatible with the
    surjective transition maps `truncMap R n`;
(2) `R⟦X⟧` satisfies the exact inverse limit universal property for the system
    `(K0Proj R n, truncMap R n)`: every compatible family is realized by a unique `f ∈ R⟦X⟧`;
(3) `[O(-1)] = 1 - X` has explicit inverse `∑_{k=0}^n X^k` in `K0Proj R n` and
    `geomSeries R` in `R⟦X⟧`, whose truncations match the finite sums;
(4) For any nontrivial ring `R`, `R[X] →+* R⟦X⟧` is injective and `geomSeries R`
    is not in its image (hence the embedding is not surjective). -/
theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ),
      Function.Surjective (truncMap R n) ∧
      Function.Surjective (powerSeriesTrunc R n) ∧
      powerSeriesTrunc R n 1 = 1 ∧
      (∀ f g : PowerSeries R,
        powerSeriesTrunc R n (f + g) = powerSeriesTrunc R n f + powerSeriesTrunc R n g) ∧
      (∀ f g : PowerSeries R,
        powerSeriesTrunc R n (f * g) = powerSeriesTrunc R n f * powerSeriesTrunc R n g) ∧
      (∀ f : PowerSeries R,
        truncMap R n (powerSeriesTrunc R (n + 1) f) = powerSeriesTrunc R n f)) ∧
    (∀ (R : Type) [CommRing R] (c : ∀ n : ℕ, K0Proj R n),
      (∀ n : ℕ, truncMap R n (c (n + 1)) = c n) →
        ∃! f : PowerSeries R, ∀ n : ℕ, powerSeriesTrunc R n f = c n) ∧
    (∀ (R : Type) [CommRing R],
      ((1 - PowerSeries.X) * geomSeries R = 1) ∧
      ∀ n : ℕ,
        let t : K0Proj R n := Ideal.Quotient.mk (truncIdeal R n) Polynomial.X
        (1 - t) * (∑ k ∈ Finset.range (n + 1), t ^ k) = 1 ∧
        powerSeriesTrunc R n (geomSeries R) = ∑ k ∈ Finset.range (n + 1), t ^ k) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := R)) ∧
      geomSeries R ∉ Set.range (Polynomial.coeToPowerSeries.ringHom (R := R))) := by
  sorry

end OMA.S_mo_288876
