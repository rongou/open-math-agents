import Mathlib.Algebra.Polynomial.Coeff

/-!
# MathOverflow mo-238334: Localization in equivariant cohomology theory for groups other than (p-)tori

Formalization of the algebraic mechanism behind Hsiang's localization theorem and its failure
for groups other than tori and elementary abelian `p`-groups:
1. Exactness of localization `S⁻¹(-)` on the equivariant cohomology long exact sequence of `(X, F)`.
2. Non-integrality of `H^*(Bℤ_p; ℤ) ≅ ℤ[x]/(px)` (`p ≠ 0`, `x ≠ 0`, `p·x = 0`), showing `R \ {0}`
   is not multiplicative.
3. Any multiplicative set `S ⊆ ℤ[x]/(px)` annihilating the free orbit `H^*_G(G/1; ℤ) ≅ ℤ`
   automatically kills `p` (collapsing integral cohomology to mod-`p` cohomology), whereas
   `{x^k}` remains nonzero.
4. Total collapse (`0 ∈ S`, `S⁻¹ M = 0`) for `G = ℤ_p × ℤ_q` (`gcd(p, q) = 1`) over any ring `R`
   and for `G = (S¹)^k × ℤ_p` over any ring in which `p` is invertible (such as `ℚ`).
-/

namespace OMA.S_mo_238334

/-- The commutative localization equivalence relation `(m₁, s₁) ~ (m₂, s₂)` on `M × S`
defining `S⁻¹ M`: there exists `t ∈ S` with `t • (s₂ • m₁ - s₁ • m₂) = 0`. -/
def locRel {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) (a b : M × S) : Prop :=
  ∃ t : S, (t : R) • ((b.2 : R) • a.1 - (a.2 : R) • b.1) = 0

/-- Condition that the localized module `S⁻¹ M` vanishes: every element of `M` is
annihilated by some element of `S`. -/
def isLocZero {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submonoid R) : Prop :=
  ∀ m : M, ∃ s : S, (s : R) • m = 0

/-- Map on localization representatives `M × S → N × S` induced by an `R`-linear map `f : M →ₗ[R] N`. -/
def locMap {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (S : Submonoid R) (f : M →ₗ[R] N)
    (p : M × S) : N × S :=
  (f p.1, p.2)

/-- Congruence relation on `Polynomial ℤ` defining `H^*(Bℤ_p; ℤ) ≅ ℤ[x]/(px)`:
two polynomials agree modulo `(px)` iff their constant terms agree and all higher
coefficients are congruent modulo `p`. -/
def zpRel (p : ℕ) (f g : Polynomial ℤ) : Prop :=
  f.coeff 0 = g.coeff 0 ∧ ∀ n : ℕ, 1 ≤ n → (p : ℤ) ∣ (f.coeff n - g.coeff n)

/--
Main theorem for `mo-238334`:
1. **Borel–Hsiang localization isomorphism**: For any commutative ring `R`, multiplicative
   submonoid `S : Submonoid R`, and exact sequence of `R`-modules
   `H_rel →[j] H_X →[iStar] H_F →[δ] H_rel'`, if `S⁻¹ H_rel = 0` and `S⁻¹ H_rel' = 0`, then
   `S⁻¹ iStar` is well-defined, injective, and surjective modulo `locRel S`.
2. **Failure of `R \ {0}` for `H^*(Bℤ_p; ℤ) ≅ ℤ[x]/(px)`**: For every `p ≥ 2`, `C p ≠ 0`
   and `X ≠ 0` modulo `(px)`, yet `C p * X = 0` modulo `(px)`.
3. **Integral localization of `Bℤ_p` forces characteristic `p` (while `{X^k}` stays nonzero)**:
   For `p ≥ 2`, any `s ∈ ℤ[x]` in the augmentation kernel (`s.coeff 0 = 0`) satisfies
   `C p * s ≡ 0 (mod px)`, while `X^k ≢ 0 (mod px)` for all `k : ℕ`.
4. **Total collapse for `G = ℤ_p × ℤ_q` (`gcd(p, q) = 1`)**: In any commutative ring `R` with
   `x, y ∈ R` satisfying `(p : R) * x = 0`, `(q : R) * y = 0`, and `a * p + b * q = 1` in `ℤ`,
   any `S : Submonoid R` containing a multiple of `x` and a multiple of `y` satisfies `0 ∈ S`
   and collapses `S⁻¹ M = 0` for every `R`-module `M`.
5. **Total collapse for `(S¹)^k × ℤ_p` over `ℚ` (or any ring with `p` invertible)**: In any
   commutative ring `R` where `(p : R)` has a multiplicative inverse, `(p : R) * x = 0` forces
   `x = 0`, so any `S : Submonoid R` containing a multiple of `x` satisfies `0 ∈ S` and
   collapses `S⁻¹ M = 0` for every `R`-module `M`.
-/
theorem main :
    (∀ {R H_rel H_X H_F H_rel' : Type} [CommRing R]
      [AddCommGroup H_rel] [Module R H_rel]
      [AddCommGroup H_X] [Module R H_X]
      [AddCommGroup H_F] [Module R H_F]
      [AddCommGroup H_rel'] [Module R H_rel']
      (S : Submonoid R)
      (j : H_rel →ₗ[R] H_X) (iStar : H_X →ₗ[R] H_F) (δ : H_F →ₗ[R] H_rel')
      (hexact₁ : ∀ x : H_X, iStar x = 0 ↔ ∃ u : H_rel, j u = x)
      (hexact₂ : ∀ y : H_F, δ y = 0 ↔ ∃ x : H_X, iStar x = y)
      (hloc₁ : isLocZero (M := H_rel) S)
      (hloc₂ : isLocZero (M := H_rel') S),
      (∀ a b : H_X × S, locRel S a b → locRel S (locMap S iStar a) (locMap S iStar b)) ∧
      (∀ a b : H_X × S, locRel S (locMap S iStar a) (locMap S iStar b) → locRel S a b) ∧
      (∀ y : H_F × S, ∃ x : H_X × S, locRel S (locMap S iStar x) y))
    ∧
    (∀ p : ℕ, 2 ≤ p →
      ¬ zpRel p (Polynomial.C (p : ℤ)) 0 ∧
      ¬ zpRel p Polynomial.X 0 ∧
      zpRel p (Polynomial.C (p : ℤ) * Polynomial.X) 0)
    ∧
    (∀ p : ℕ, 2 ≤ p →
      (∀ s : Polynomial ℤ, s.coeff 0 = 0 → zpRel p (Polynomial.C (p : ℤ) * s) 0) ∧
      (∀ k : ℕ, ¬ zpRel p (Polynomial.X ^ k) 0))
    ∧
    (∀ {R : Type} [CommRing R] (p q : ℕ) (a b : ℤ)
      (hcoprime : a * (p : ℤ) + b * (q : ℤ) = 1)
      (x y : R) (hpx : (p : R) * x = 0) (hqy : (q : R) * y = 0)
      (S : Submonoid R)
      (hxS : ∃ r₁ : R, r₁ * x ∈ S) (hyS : ∃ r₂ : R, r₂ * y ∈ S),
      (0 : R) ∈ S ∧
      ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S)
    ∧
    (∀ {R : Type} [CommRing R] (p : ℕ) (u : R) (hpu : u * (p : R) = 1)
      (x : R) (hpx : (p : R) * x = 0)
      (S : Submonoid R) (hxS : ∃ r : R, r * x ∈ S),
      x = 0 ∧ (0 : R) ∈ S ∧
      ∀ {M : Type} [AddCommGroup M] [Module R M], isLocZero (M := M) S) := by
  sorry

end OMA.S_mo_238334
