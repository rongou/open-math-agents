import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# MO-198233: Weierstrass division theorem for Henselian rings

MathOverflow 198233 discusses Lafon's theorem (1967) on when a Henselian local
Noetherian ring satisfies the Weierstrass division and preparation theorems.

We formalize three results directly using Mathlib's `IsLocalRing`,
`IsAdicComplete`, `HenselianLocalRing`, `PowerSeries.IsWeierstrassDivision`,
`PowerSeries.IsWeierstrassFactorization`, and `Localization.AtPrime`:
1. Every `𝔪`-adically complete local ring satisfies both Weierstrass division
   and Weierstrass preparation for every power series `g` with nonzero image in
   the residue field.
2. Conversely, the Henselian hypothesis is necessary: any `𝔪`-adically
   separated local ring `(A, 𝔪)` in which every order-1 polynomial
   (`g.coeff 0 ∈ 𝔪`, `IsUnit (g.coeff 1)`) admits a Weierstrass factorization
   `g = (X - r) * u` in `A⟦X⟧` with `r ∈ 𝔪` is necessarily a
   `HenselianLocalRing`.
3. In the concrete characteristic-zero discrete valuation ring
   `ℤ_{(5)} = Localization.AtPrime (Ideal.span {(5 : ℤ)})` (which is regular,
   Noetherian, and `𝔪`-adically separated, but not Henselian), the polynomial
   `X^2 + 4X + 5` has constant term in `𝔪` and unit linear coefficient, yet
   admits no order-1 Weierstrass factorization in `ℤ_{(5)}⟦X⟧`.
-/

namespace OMA.S_mo_198233

/-- Part 1: Every `𝔪`-adically complete local ring satisfies Weierstrass
division and Weierstrass preparation. -/
def part1_complete_local_weierstrass : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (f g : PowerSeries A),
    g.map (IsLocalRing.residue A) ≠ 0 →
    (∃ q r, f.IsWeierstrassDivision g q r) ∧
    (∃ p u, g.IsWeierstrassFactorization p u)

/-- Part 2: Order-1 Weierstrass factorization over an `𝔪`-adically separated
local ring implies the ring is a `HenselianLocalRing`. -/
def part2_weierstrass_implies_henselian : Prop :=
  ∀ (A : Type) [CommRing A] [IsLocalRing A],
    (∀ x : A, (∀ n : ℕ, x ∈ IsLocalRing.maximalIdeal A ^ n) → x = 0) →
    (∀ g : Polynomial A,
      g.coeff 0 ∈ IsLocalRing.maximalIdeal A →
      IsUnit (g.coeff 1) →
      ∃ (r : A) (u : PowerSeries A), r ∈ IsLocalRing.maximalIdeal A ∧
        (Polynomial.coeToPowerSeries.ringHom g) =
          (Polynomial.coeToPowerSeries.ringHom (R := A) ((Polynomial.X : Polynomial A) - Polynomial.C r)) * u) →
    HenselianLocalRing A

/-- Part 3: The non-Henselian characteristic-zero local ring `ℤ_{(5)}` fails
order-1 Weierstrass preparation on `X^2 + 4X + 5`. -/
def part3_non_henselian_z5_weierstrass_failure : Prop :=
  ∃ hp : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime,
    letI : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime := hp
    let A := Localization.AtPrime (Ideal.span ({(5 : ℤ)} : Set ℤ))
    let g : Polynomial A :=
      Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    g.coeff 0 ∈ IsLocalRing.maximalIdeal A ∧
    IsUnit (g.coeff 1) ∧
    ¬ ∃ (r : A) (u : PowerSeries A), r ∈ IsLocalRing.maximalIdeal A ∧
      (Polynomial.coeToPowerSeries.ringHom g) =
        (Polynomial.coeToPowerSeries.ringHom (R := A) ((Polynomial.X : Polynomial A) - Polynomial.C r)) * u

theorem main :
    part1_complete_local_weierstrass ∧
    part2_weierstrass_implies_henselian ∧
    part3_non_henselian_z5_weierstrass_failure := by
  sorry

end OMA.S_mo_198233
