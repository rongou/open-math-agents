import Mathlib.RingTheory.PowerSeries.Basic

/-! # Ramanujan theta operator as a derivation on formal power series R[[q]]
Source: https://mathoverflow.net/questions/143165
Credit: @yhay81

From MO 143165 on the Ramanujan theta operator `θ f = q f'(q) = ∑ n a_n q^n`
on formal power series `R[[q]]` (which is a vector field / derivation on
`Spec R[[q]]`):
For any commutative ring `R`, define `thetaOp R : PowerSeries R → PowerSeries R`
by `coeff n (thetaOp R f) = (n : R) * coeff n f`. Then:
1. `thetaOp R` is `R`-linear (`thetaOp R (f + g) = thetaOp R f + thetaOp R g`,
   `thetaOp R (r • f) = r • thetaOp R f`) and satisfies the Leibniz rule
   `thetaOp R (f * g) = thetaOp R f * g + f * thetaOp R g`.
2. `thetaOp R (PowerSeries.X ^ n) = (n : R) • (PowerSeries.X ^ n)` for all `n : ℕ`.
3. If `R` is an integral domain of characteristic zero (`[IsDomain R] [CharZero R]`),
   then `thetaOp R f = 0` if and only if `f` is a constant power series
   (`∃ c : R, f = PowerSeries.C c`).
-/
namespace OMA.S_mo_143165

/-- The Ramanujan theta operator `θ(∑ a_n q^n) = ∑ n a_n q^n` on `PowerSeries R`. -/
noncomputable def thetaOp (R : Type) [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => (n : R) * PowerSeries.coeff n f

theorem main :
    (∀ (R : Type) [CommRing R],
      (∀ f g : PowerSeries R, thetaOp R (f + g) = thetaOp R f + thetaOp R g) ∧
      (∀ (r : R) (f : PowerSeries R), thetaOp R (r • f) = r • thetaOp R f) ∧
      (∀ f g : PowerSeries R, thetaOp R (f * g) = thetaOp R f * g + f * thetaOp R g) ∧
      (∀ n : ℕ, thetaOp R (PowerSeries.X ^ n) = (n : R) • (PowerSeries.X ^ n))) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (f : PowerSeries R),
      thetaOp R f = 0 ↔ ∃ c : R, f = PowerSeries.C c) := by
  sorry

end OMA.S_mo_143165
