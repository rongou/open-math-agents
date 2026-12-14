import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Prime.Defs

/-!
# Blowups of Parametrized Plane Curve Singularities (MO 277305)

Given a parametrized plane curve branch `(x(t), y(t))` in `K⟦X⟧ × K⟦X⟧` passing through `(0, 0)`,
we model the strict transform under a blowup at the origin translated back to `(0, 0)` and
characterize the exact minimal number of blowups required to reach a smooth branch
(`ord(x) = 1 ∨ ord(y) = 1`):

1. Whenever `ord(x) = a ≥ 1` and `ord(y) = b ≥ 1` are coprime, the exact minimal number of blowups
   to smoothness equals the subtractive Euclidean step count `euclidBlowupCount a b`, independent
   of all higher-order terms.
2. For any prime `p` and any branch `(X ^ p, y)` with `y(0) = 0` whose smallest exponent not
   divisible by `p` is `r`, the exact minimal number of blowups equals `euclidBlowupCount p r`.
3. When leading orders are not coprime, the leading orders alone do not determine or bound the
   blowup count: `(X ^ 2, X ^ 2 + X ^ (2 * m + 1))` has leading orders `(2, 2)` yet requires
   exactly `m` blowups.
4. Without reducedness (all exponents divisible by `d ≥ 2`), `(X ^ (d * a), X ^ (d * b))` never
   becomes smooth under any finite number of blowups.
-/

namespace OMA.S_mo_277305

noncomputable def divXPow {K : Type} [Field K] (f : PowerSeries K) (k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + k) f

noncomputable def powerSeriesDiv {K : Type} [Field K] (g f : PowerSeries K) : PowerSeries K :=
  divXPow g f.order.toNat * Ring.inverse (divXPow f f.order.toNat)

noncomputable def blowupStep {K : Type} [Field K] (b : PowerSeries K × PowerSeries K) :
    PowerSeries K × PowerSeries K :=
  if b.1.order ≤ b.2.order then
    let q := powerSeriesDiv b.2 b.1
    (b.1, q - PowerSeries.C (PowerSeries.constantCoeff q))
  else
    let q := powerSeriesDiv b.1 b.2
    (q - PowerSeries.C (PowerSeries.constantCoeff q), b.2)

def IsSmoothBranch {K : Type} [Field K] (b : PowerSeries K × PowerSeries K) : Prop :=
  b.1.order = 1 ∨ b.2.order = 1

def euclidBlowupCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | a + 1, b + 1 =>
      if a = 0 ∨ b = 0 then 0
      else if a < b then 1 + euclidBlowupCount (a + 1) (b - a)
      else if b < a then 1 + euclidBlowupCount (a - b) (b + 1)
      else 0
termination_by a b => a + b

def part1_coprime_orders_exact_blowup_count : Prop :=
  ∀ (K : Type) [Field K] (x y : PowerSeries K) (a b : ℕ),
    1 ≤ a → 1 ≤ b → Nat.Coprime a b →
    x.order = (a : ℕ∞) → y.order = (b : ℕ∞) →
    IsSmoothBranch (blowupStep^[euclidBlowupCount a b] (x, y)) ∧
      ∀ n < euclidBlowupCount a b, ¬ IsSmoothBranch (blowupStep^[n] (x, y))

def part2_prime_power_branch_exact_blowup_count : Prop :=
  ∀ (K : Type) [Field K] (p r : ℕ) (y : PowerSeries K),
    Nat.Prime p →
    PowerSeries.constantCoeff y = 0 →
    ¬ p ∣ r →
    PowerSeries.coeff r y ≠ 0 →
    (∀ j < r, ¬ p ∣ j → PowerSeries.coeff j y = 0) →
    IsSmoothBranch (blowupStep^[euclidBlowupCount p r] ((PowerSeries.X : PowerSeries K) ^ p, y)) ∧
      ∀ n < euclidBlowupCount p r,
        ¬ IsSmoothBranch (blowupStep^[n] ((PowerSeries.X : PowerSeries K) ^ p, y))

def part3_same_leading_orders_unbounded_blowups : Prop :=
  ∀ (K : Type) [Field K] (m : ℕ), 1 ≤ m →
    let x : PowerSeries K := PowerSeries.X ^ 2
    let y : PowerSeries K := PowerSeries.X ^ 2 + PowerSeries.X ^ (2 * m + 1)
    x.order = 2 ∧ y.order = 2 ∧
      IsSmoothBranch (blowupStep^[m] (x, y)) ∧
      ∀ n < m, ¬ IsSmoothBranch (blowupStep^[n] (x, y))

def part4_nonreduced_never_smooth : Prop :=
  ∀ (K : Type) [Field K] (d a b : ℕ),
    2 ≤ d → 1 ≤ a → 1 ≤ b →
    ∀ n : ℕ,
      ¬ IsSmoothBranch
        (blowupStep^[n] ((PowerSeries.X : PowerSeries K) ^ (d * a),
                         (PowerSeries.X : PowerSeries K) ^ (d * b)))

theorem main :
    part1_coprime_orders_exact_blowup_count ∧
    part2_prime_power_branch_exact_blowup_count ∧
    part3_same_leading_orders_unbounded_blowups ∧
    part4_nonreduced_never_smooth := by
  sorry

end OMA.S_mo_277305
