import Mathlib.Data.Nat.Choose.Basic

/-!
# Killing Cohomology Classes from BSO(2n) (MO 342815)

Formalization of the Steenrod algebra and Wu formula obstructions to killing
Stiefel–Whitney classes in `H*(BSO(2n); F_2) = F_2[w_2, ..., w_{2n}]` to obtain
a space `Y` with mod-2 cohomology `F_2[y]` on a single generator `y` of degree `2n`.

We prove:
1. For every `d ≥ 1`, the graded polynomial algebra `F_2[y]` with `deg(y) = d`
   admits an unstable algebra structure over the mod-2 Steenrod algebra `A_2`
   (unital, unstable, satisfying the Cartan formula and all Adem relations)
   if and only if `d` is a power of `2`.
2. For every `n ≥ 1`, the ideal `I_n = (w_2, ..., w_{2n-1})` in
   `H*(BSO(2n); F_2) = F_2[w_2, ..., w_{2n}]` is closed under the mod-2 Steenrod
   squares (given by the Wu formula) if and only if `2n` is a power of `2`.
3. Explicitly for `BSO(6)` (`n = 3`), `Sq^2(w_4) ≡ w_6 (mod I_3)`, so killing
   `w_2, w_3, w_4, w_5` forces `w_6 = 0`, and `F_2[y]` with `deg(y) = 6` admits
   no unstable `A_2`-algebra structure.
-/

namespace OMA.S_mo_342815

/-- Binomial coefficient modulo 2, represented as a `Bool` (`true` for `1`, `false` for `0`). -/
def chooseMod2 (n k : Nat) : Bool :=
  Nat.choose n k % 2 == 1

/-- Finite sum in `F_2` (`xor`) over `0 ≤ i < n`. -/
def f2Sum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f2Sum n f) (f n)

/-- An unstable algebra structure over the mod-2 Steenrod algebra `A_2` on the
graded polynomial algebra `F_2[y]` with a single generator `y` in degree `d`.
Here `sq i m` is the `F_2`-coefficient of `y^(m + i / d)` in `Sq^i(y^m)`. -/
structure UnstableSteenrodPoly (d : Nat) where
  sq : Nat → Nat → Bool
  sq_vanish_not_dvd : ∀ i m, ¬ (d ∣ i) → sq i m = false
  sq_zero : ∀ m, sq 0 m = true
  sq_top : ∀ m, sq (m * d) m = true
  sq_excess : ∀ i m, m * d < i → sq i m = false
  cartan : ∀ k m1 m2,
    sq k (m1 + m2) = f2Sum (k + 1) (fun i => sq i m1 && sq (k - i) m2)
  adem : ∀ a b m, 0 < a → a < 2 * b →
    (sq b m && sq a (m + b / d)) =
      f2Sum (a / 2 + 1) (fun c =>
        chooseMod2 (b - c - 1) (a - 2 * c) && sq c m && sq (a + b - c) (m + c / d))

/-- Mod-2 binomial coefficient appearing in the Wu formula
`Sq^i(w_j) = ∑_{t=0}^i C(j - i + t - 1, t) w_{i - t} w_{j + t}` for `0 ≤ i ≤ j`. -/
def wuCoeff (i j t : Nat) : Bool :=
  if t = 0 then true else chooseMod2 (j - i + t - 1) t

/-- Indicator of whether the Stiefel–Whitney class `w_k` in `H*(BSO(2n); F_2)`
survives modulo the ideal `I_n = (w_2, ..., w_{2n-1})`: only `w_0 = 1` and `w_{2n}` survive
(since `w_1 = 0` for `BSO(2n)` and `w_k = 0` for `k > 2n`). -/
def bsoGenModKill (n k : Nat) : Bool :=
  (k == 0) || (k == 2 * n)

/-- Coefficient of the surviving image of `Sq^i(w_j)` in
`H*(BSO(2n); F_2) / (w_2, ..., w_{2n-1}) ≅ F_2[w_{2n}]` via the Wu formula. -/
def wuModKill (n i j : Nat) : Bool :=
  f2Sum (i + 1) (fun t => wuCoeff i j t && bsoGenModKill n (i - t) && bsoGenModKill n (j + t))

/-- The ideal `I_n = (w_2, ..., w_{2n-1})` in `H*(BSO(2n); F_2)` is `A_2`-invariant
under the Wu formula if every `Sq^i(w_j)` (`2 ≤ j < 2n`, `0 ≤ i ≤ j`) lies in `I_n`. -/
def IsWuInvariantKillIdeal (n : Nat) : Prop :=
  ∀ j i, 2 ≤ j → j < 2 * n → i ≤ j → wuModKill n i j = false

theorem main :
    (∀ d : Nat, 1 ≤ d → (Nonempty (UnstableSteenrodPoly d) ↔ ∃ r : Nat, d = 2 ^ r)) ∧
    (∀ n : Nat, 1 ≤ n → (IsWuInvariantKillIdeal n ↔ ∃ r : Nat, 1 ≤ r ∧ 2 * n = 2 ^ r)) ∧
    (wuModKill 3 2 4 = true ∧ ¬ Nonempty (UnstableSteenrodPoly 6)) := by
  sorry

end OMA.S_mo_342815
