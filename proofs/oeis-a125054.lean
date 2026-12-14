import OMAStatements.S_oeis_a125054
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Bidiagonal factorization of the two A125054 moment operators. -/

namespace A125054

abbrev Vector := Nat → Nat

def lowerWeight (n : Nat) : Nat := 2*n*(2*n+1)
def upperWeight (n : Nat) : Nat := (2*n+1)*(2*n+2)

def lower (v : Vector) : Vector
  | 0 => v 0
  | n+1 => v (n+1) + lowerWeight (n+1) * v n

def upper (v : Vector) (n : Nat) : Nat := upperWeight n * v n + v (n+1)

def original (v : Vector) (n : Nat) : Nat := v n + lower (upper v) n
def transformed (v : Vector) (n : Nat) : Nat := v n + upper (lower v) n

def add (v w : Vector) : Vector := fun n => v n + w n
def twice (v : Vector) : Vector := fun n => 2 * v n
def origin : Vector := fun n => if n = 0 then 1 else 0

def iterate (step : Vector → Vector) : Nat → Vector → Vector
  | 0, v => v
  | n + 1, v => step (iterate step n v)

theorem upper_add (v w : Vector) :
    upper (add v w) = add (upper v) (upper w) := by
  funext n
  simp only [upper, add, Nat.mul_add]
  omega

theorem upper_original (v : Vector) :
    upper (original v) = transformed (upper v) := by
  exact upper_add v (lower (upper v))

theorem upper_iterate_original (n : Nat) (v : Vector) :
    upper (iterate original n v) = iterate transformed n (upper v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, upper_original, ih]

theorem upper_origin : upper origin = twice origin := by
  funext n
  cases n with
  | zero => decide
  | succ n => simp [upper, origin, twice]

theorem upper_twice (v : Vector) : upper (twice v) = twice (upper v) := by
  funext n
  simp only [upper, twice, Nat.mul_add, Nat.mul_left_comm (upperWeight n) 2]

theorem lower_twice (v : Vector) : lower (twice v) = twice (lower v) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [lower, twice, Nat.mul_add, Nat.mul_left_comm (lowerWeight (n+1)) 2]

theorem transformed_twice (v : Vector) :
    transformed (twice v) = twice (transformed v) := by
  funext n
  simp [transformed, upper_twice, lower_twice, twice, Nat.mul_add]

theorem iterate_transformed_twice (n : Nat) (v : Vector) :
    iterate transformed n (twice v) = twice (iterate transformed n v) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, transformed_twice]

def moment (step : Vector → Vector) (n : Nat) : Nat := iterate step n origin 0

theorem first_difference (n : Nat) :
    moment original (n+1) = moment original n + 2 * moment transformed n := by
  change iterate original n origin 0 + upper (iterate original n origin) 0 = _
  rw [upper_iterate_original, upper_origin, iterate_transformed_twice]
  rfl

theorem transformed_row (v : Vector) (n : Nat) :
    transformed v (n+1) =
      (1 + upperWeight (n+1) + lowerWeight (n+2)) * v (n+1) +
        v (n+2) + (upperWeight (n+1) * lowerWeight (n+1)) * v n := by
  simp only [transformed, upper, lower, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc, show n+1+1 = n+2 by omega]
  omega

theorem transformed_zero (v : Vector) : transformed v 0 = 9 * v 0 + v 1 := by
  simp [transformed, lower, upper, lowerWeight, upperWeight]
  omega

/-- The zero-indexed numerators of the proposed fraction. -/
def fractionWeight (j : Nat) : Nat := (2 * (j / 2) + 3) ^ 2 - (j % 2)

theorem fractionWeight_even (n : Nat) :
    fractionWeight (2*n) = (2*n+3)^2 := by
  unfold fractionWeight
  rw [show (2*n)/2 = n by omega, show (2*n)%2 = 0 by omega, Nat.sub_zero]

theorem fractionWeight_odd (n : Nat) :
    fractionWeight (2*n+1) = (2*n+2)*(2*n+4) := by
  unfold fractionWeight
  rw [show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
  have h : (2*n+3)^2 = (2*n+2)*(2*n+4)+1 := by
    grind
  omega

theorem transformed_row_contract (v : Vector) (n : Nat) :
    transformed v (n+1) =
      (fractionWeight (2*n+1) + fractionWeight (2*(n+1))) * v (n+1) +
        v (n+2) + (fractionWeight (2*n) * fractionWeight (2*n+1)) * v n := by
  rw [transformed_row, fractionWeight_even, fractionWeight_even, fractionWeight_odd]
  unfold upperWeight lowerWeight
  grind

/-- Weighted up/down walks. A step down from height n+1 costs numerator n. -/
def dyckStep (v : Vector) : Vector
  | 0 => v 1
  | n+1 => fractionWeight n * v n + v (n+2)

def evenHeights (v : Vector) : Vector := fun n => v (2*n)

theorem contract_two_steps (v : Vector) :
    evenHeights (dyckStep (dyckStep v)) = transformed (evenHeights v) := by
  funext n
  cases n with
  | zero =>
    rw [transformed_zero]
    rfl
  | succ n =>
    rw [transformed_row_contract]
    unfold evenHeights
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [dyckStep, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    rw [show 2*n+1+1 = 2*n+2 by omega, show 2*n+2*2 = 2*n+2+2 by omega,
      Nat.mul_left_comm (fractionWeight (2*n)) (fractionWeight (2*n+1))]
    omega

theorem contract_iterate (n : Nat) (v : Vector) :
    evenHeights (iterate dyckStep (2*n) v) = iterate transformed n (evenHeights v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    change evenHeights (dyckStep (dyckStep (iterate dyckStep (2*n) v))) = _
    rw [contract_two_steps, ih]
    rfl

theorem even_origin : evenHeights origin = origin := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [evenHeights, origin]

theorem contracted_moments (n : Nat) : moment dyckStep (2*n) = moment transformed n := by
  exact congrFun (by rw [contract_iterate, even_origin] :
    evenHeights (iterate dyckStep (2*n) origin) = iterate transformed n origin) 0

/-- Coefficients of D applied to (1+y²) times a polynomial, with
D = (1+y²) d/dy. The vector stores the coefficients after removing
the common factor (1+y²). -/
def derivativeStep (v : Vector) : Vector
  | 0 => v 1
  | n+1 => (n+2) * (v n + v (n+2))

def tangentOperator (v : Vector) : Vector := lower (upper v)

def evenScale : Nat → Nat
  | 0 => 1
  | n+1 => upperWeight n * evenScale n

def scaledEven (v : Vector) : Vector := fun n => evenScale n * v (2*n)

theorem derivative_square_scaled (v : Vector) :
    scaledEven (derivativeStep (derivativeStep v)) =
      tangentOperator (scaledEven v) := by
  funext n
  cases n with
  | zero =>
    simp [scaledEven, derivativeStep, tangentOperator, lower, upper, evenScale, upperWeight,
      Nat.mul_add]
  | succ n =>
    unfold scaledEven tangentOperator
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    simp only [derivativeStep, lower, upper, evenScale,
      show 2*n+1+2 = (2*n+2)+1 by omega]
    unfold lowerWeight upperWeight
    grind

theorem derivative_iterate_scaled (n : Nat) (v : Vector) :
    scaledEven (iterate derivativeStep (2*n) v) =
      iterate tangentOperator n (scaledEven v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    change scaledEven (derivativeStep (derivativeStep (iterate derivativeStep (2*n) v))) = _
    rw [derivative_square_scaled, ih]
    rfl

theorem scaledEven_origin : scaledEven origin = origin := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp [scaledEven, origin]

theorem tangent_moments (n : Nat) : moment derivativeStep (2*n) = moment tangentOperator n := by
  have h := congrFun (derivative_iterate_scaled n origin) 0
  simpa [moment, scaledEven, evenScale, scaledEven_origin] using h

end A125054

/-! The binomial transform adds the identity to the tangent moment operator. -/

namespace A125054

open Finset

def tangentLinear : Module.End ℕ Vector where
  toFun := tangentOperator
  map_add' v w := by
    funext n
    cases n <;> simp [tangentOperator, lower, upper, Pi.add_apply] <;> ring
  map_smul' k v := by
    funext n
    cases n <;> simp [tangentOperator, lower, upper, Pi.smul_apply, smul_eq_mul] <;> ring

theorem iterate_end_pow (e : Module.End ℕ Vector) (n : Nat) (v : Vector) :
    iterate e n v = (e^n) v := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate, ih, pow_succ', Module.End.mul_apply]

theorem original_binomial (n : Nat) :
    moment original n = ∑ k ∈ range (n+1), n.choose k * moment tangentOperator k := by
  have h : original = ⇑(tangentLinear + 1) := by
    funext v i
    change v i + tangentOperator v i = tangentOperator v i + v i
    omega
  rw [moment, h]
  rw [iterate_end_pow, (Commute.one_right tangentLinear).add_pow]
  simp only [one_pow, mul_one, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [Module.End.mul_apply, Module.End.natCast_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    ← iterate_end_pow]
  rfl

theorem original_binomial_derivative (n : Nat) :
    moment original n = ∑ k ∈ range (n+1), n.choose k * moment derivativeStep (2*k) := by
  rw [original_binomial]
  simp only [tangent_moments]

end A125054

/-! Interpret the continued-fraction truncations by a finite-height resolvent. -/

namespace A125054

open PowerSeries

abbrev Series := PowerSeries ℚ

noncomputable def denominator : Nat → Nat → Series
  | 0, _ => 1
  | d+1, j => 1 - C (fractionWeight j : ℚ) * X * (denominator d (j+1))⁻¹

theorem denominator_const (d j : Nat) : constantCoeff (denominator d j) = 1 := by
  cases d <;> simp [denominator, map_sub, map_mul, constantCoeff_X]

theorem denominator_cancel (d j : Nat) :
    denominator d j * (denominator d j)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [denominator_const])

noncomputable def heightTail (d h : Nat) : Series := denominator (d-h) h

theorem heightTail_step {d h : Nat} (below : h < d) :
    heightTail d h =
      1 - C (fractionWeight h : ℚ) * X * (heightTail d (h+1))⁻¹ := by
  unfold heightTail
  rw [show d-h = (d-(h+1))+1 by omega]
  rfl

theorem heightTail_end (d : Nat) : heightTail d d = 1 := by
  simp [heightTail, denominator]

/-- Return series from height h, counting excess pairs above the net descent. -/
noncomputable def returnSeries (d : Nat) : Nat → Series
  | 0 => (heightTail d 0)⁻¹
  | h+1 =>
    if h < d then
      C (fractionWeight h : ℚ) * (heightTail d (h+1))⁻¹ * returnSeries d h
    else 0

theorem return_mul_tail {d h : Nat} (below : h < d) :
    heightTail d (h+1) * returnSeries d (h+1) =
      C (fractionWeight h : ℚ) * returnSeries d h := by
  rw [returnSeries, if_pos below]
  calc
    _ = (heightTail d (h+1) * (heightTail d (h+1))⁻¹) *
          (C (fractionWeight h : ℚ) * returnSeries d h) := by ring
    _ = _ := by rw [heightTail, denominator_cancel, one_mul]

theorem return_zero_equation (d : Nat) :
    returnSeries d 0 = 1 + X * returnSeries d 1 := by
  cases d with
  | zero => simp [returnSeries, heightTail, denominator]
  | succ d =>
    have below : 0 < d+1 := by omega
    have e : heightTail (d+1) 0 * returnSeries (d+1) 0 = 1 := by
      rw [returnSeries, heightTail, denominator_cancel]
    rw [heightTail_step below, sub_mul, one_mul] at e
    rw [sub_eq_iff_eq_add] at e
    rw [e]
    conv_rhs => rw [returnSeries, if_pos below]
    ring

theorem return_succ_equation {d h : Nat} (below : h < d) :
    returnSeries d (h+1) =
      C (fractionWeight h : ℚ) * returnSeries d h + X * returnSeries d (h+2) := by
  have e := return_mul_tail below
  by_cases inner : h+1 < d
  · rw [heightTail_step inner, sub_mul, one_mul, sub_eq_iff_eq_add] at e
    rw [e]
    conv_rhs => rw [returnSeries, if_pos inner]
    ring
  · have last : h+1 = d := by omega
    rw [last, heightTail_end, one_mul] at e
    have endZero : returnSeries d (d+1) = 0 := by simp [returnSeries]
    rw [show h+2 = d+1 by omega, endZero, mul_zero, add_zero, last, e]

theorem short_walk_zero (length h : Nat) (short : length < h) :
    iterate dyckStep length origin h = 0 := by
  induction length generalizing h with
  | zero => simp [iterate, origin, show h ≠ 0 by omega]
  | succ length ih =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [iterate, dyckStep, ih h (by omega), ih (h+2) (by omega),
        mul_zero, add_zero]

theorem coeff_returnSeries_aux (d length : Nat) :
    ∀ n h, length = 2*n+h → n+h ≤ d →
      coeff n (returnSeries d h) = (iterate dyckStep length origin h : ℚ) := by
  induction length using Nat.strong_induction_on with
  | h length ih =>
    intro n h eq bounded
    cases h with
    | zero =>
      rw [return_zero_equation, map_add]
      cases n with
      | zero =>
        subst length
        simp [coeff_zero_X_mul, iterate, origin]
      | succ n =>
        have prev := ih (2*n+1) (by omega) n 1 rfl (by omega)
        rw [coeff_one, coeff_succ_X_mul, prev,
          show length = (2*n+1)+1 by omega]
        simp [iterate, dyckStep]
    | succ h =>
      rw [return_succ_equation (by omega : h < d), map_add, coeff_C_mul]
      cases n with
      | zero =>
        have prev := ih h (by omega) 0 h (by omega) (by omega)
        rw [coeff_zero_X_mul, prev, show length = h+1 by omega]
        simp [iterate, dyckStep, short_walk_zero h (h+2) (by omega)]
      | succ n =>
        have left := ih (2*(n+1)+h) (by omega) (n+1) h rfl (by omega)
        have right := ih (2*(n+1)+h) (by omega) n (h+2) (by omega) (by omega)
        rw [coeff_succ_X_mul, left, right, show length = (2*(n+1)+h)+1 by omega]
        simp [iterate, dyckStep]

theorem coeff_returnSeries (d n h : Nat) (bounded : n+h ≤ d) :
    coeff n (returnSeries d h) = (iterate dyckStep (2*n+h) origin h : ℚ) :=
  coeff_returnSeries_aux d (2*n+h) n h rfl bounded

theorem coeff_truncation (d n : Nat) (bounded : n ≤ d) :
    coeff n ((denominator d 0)⁻¹) = (moment dyckStep (2*n) : ℚ) := by
  simpa [returnSeries, heightTail, moment] using coeff_returnSeries d n 0 (by omega)

noncomputable def conjecturedSeries (d : Nat) : Series :=
  (1 - X)⁻¹ * (1 + C (2 : ℚ) * X * (denominator d 0)⁻¹)

theorem conjecturedSeries_equation (d : Nat) :
    conjecturedSeries d =
      1 + X * conjecturedSeries d + X * (C (2 : ℚ) * (denominator d 0)⁻¹) := by
  have cancel : (1 - X : Series) * (1 - X)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [map_sub, constantCoeff_X])
  have e : (1-X) * conjecturedSeries d = 1 + C (2 : ℚ) * X * (denominator d 0)⁻¹ := by
    rw [conjecturedSeries, ← mul_assoc, cancel, one_mul]
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at e
  calc
    _ = _ := e
    _ = _ := by ring

theorem coeff_conjecturedSeries (d n : Nat) (bounded : n ≤ d+1) :
    coeff n (conjecturedSeries d) = (moment original n : ℚ) := by
  induction n with
  | zero =>
    rw [conjecturedSeries_equation, map_add, map_add]
    simp [coeff_zero_X_mul]
    rfl
  | succ n ih =>
    rw [conjecturedSeries_equation, map_add, map_add, coeff_one,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul,
      ih (by omega), coeff_truncation d n (by omega), contracted_moments,
      first_difference]
    simp

theorem eventually_coeff_conjecturedSeries (n : Nat) :
    ∃ N : Nat, ∀ d ≥ N, coeff n (conjecturedSeries d) = (moment original n : ℚ) := by
  refine ⟨n-1, fun d bound => coeff_conjecturedSeries d n ?_⟩
  omega

end A125054

namespace A125054

/-- The recurrence in the proposed A125054 statement. -/
def entringer : Nat → Nat → Nat
  | 0, _ => 1
  | _n + 1, 0 => 0
  | n + 1, k + 1 => entringer (n + 1) k + entringer n (n - k)

def difference (f : Nat → ℤ) (k : Nat) : ℤ := f (k+1) - f k

def differences : Nat → (Nat → ℤ) → Nat → ℤ
  | 0, f => f
  | r+1, f => difference (differences r f)

def row (n : Nat) (k : Nat) : ℤ := entringer n k

theorem difference_row (n k : Nat) :
    difference (row (n+1)) k = row n (n-k) := by
  simp [difference, row, entringer]

theorem difference_twice_row (n k : Nat) (hk : k ≤ n) :
    difference (difference (row (n+2))) k = -row n k := by
  change difference (row (n+2)) (k+1) - difference (row (n+2)) k = _
  rw [difference_row, difference_row,
    show n+1-k = (n+1-(k+1))+1 by omega]
  simp [row, entringer, show n-(n-k) = k by omega]

theorem differences_congr_on (r k : Nat) (f g : Nat → ℤ)
    (h : ∀ j, k ≤ j → j ≤ k+r → f j = g j) :
    differences r f k = differences r g k := by
  induction r generalizing k with
  | zero => exact h k (by omega) (by omega)
  | succ r ih =>
    simp only [differences, difference]
    rw [ih (k+1) (fun j lo hi => h j (by omega) (by omega)),
      ih k (fun j lo hi => h j lo (by omega))]

theorem differences_neg (r : Nat) (f : Nat → ℤ) (k : Nat) :
    differences r (fun j => -f j) k = -differences r f k := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    simp only [differences, difference, ih]
    ring

theorem differences_add (r s : Nat) (f : Nat → ℤ) :
    differences (r+s) f = differences r (differences s f) := by
  induction r with
  | zero => simp [differences]
  | succ r ih =>
    rw [Nat.succ_add, differences, differences, ih]

theorem differences_even (j n k : Nat) (hk : k ≤ n) :
    differences (2*j) (row (n+2*j)) k = (-1 : ℤ)^j * row n k := by
  induction j generalizing n k with
  | zero => simp [differences]
  | succ j ih =>
    have e : 2*(j+1) = 2*j+2 := by omega
    rw [e, ← Nat.add_assoc, differences_add]
    calc
      _ = differences (2*j) (fun i => -row (n+2*j) i) k := by
        apply differences_congr_on
        intro i _ hi
        exact difference_twice_row (n+2*j) i (by omega)
      _ = _ := by rw [differences_neg, ih n k hk, pow_succ]; ring

theorem differences_odd (j n k : Nat) (hk : k ≤ n) :
    differences (2*j+1) (row (n+2*j+1)) k = (-1 : ℤ)^j * row n (n-k) := by
  rw [show 2*j+1 = 1+2*j by omega, differences_add]
  change difference (differences (2*j) (row (n+2*j+1))) k = _
  unfold difference
  rw [show n+2*j+1 = n+1+2*j by omega,
    differences_even j (n+1) (k+1) (by omega), differences_even j (n+1) k (by omega),
    ← mul_sub]
  exact congrArg ((-1 : ℤ)^j * ·) (difference_row n k)

open Finset in
theorem newton_sum (n k : Nat) (f : Nat → ℤ) :
    (∑ j ∈ range (n+1), (n.choose j : ℤ) * differences j f k) = f (k+n) := by
  induction n generalizing k with
  | zero => simp [differences]
  | succ n ih =>
    have split (j : Nat) :
        ((n+1).choose (j+1) : ℤ) * differences (j+1) f k =
          (n.choose j : ℤ) * differences (j+1) f k +
            (n.choose (j+1) : ℤ) * differences (j+1) f k := by
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    have shifted :
        (∑ j ∈ range (n+1), (n.choose (j+1) : ℤ) * differences (j+1) f k) + f k =
          ∑ j ∈ range (n+1), (n.choose j : ℤ) * differences j f k := by
      rw [sum_range_succ, sum_range_succ']
      simp [differences]
    rw [sum_range_succ', sum_congr rfl (fun j _ => split j), sum_add_distrib]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, show differences 0 f k = f k by rfl]
    rw [add_assoc, shifted]
    simp only [differences, difference, mul_sub, sum_sub_distrib, ih]
    rw [show k+1+n = k+(n+1) by omega]
    ring

def endpoint (n : Nat) : ℤ := row n n

/-- The sign in the Newton coefficient is constant over each pair of degrees. -/
def endpointTerm (n j : Nat) : ℤ :=
  (-1 : ℤ)^(j/2) * (if j % 2 = 1 then endpoint (n-j) else if j = n then 1 else 0)

theorem endpointTerm_eq (n j : Nat) (hj : j ≤ n) :
    differences j (row n) 0 = endpointTerm n j := by
  have parity : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases parity with even | odd
  · have e := differences_even (j/2) (n-j) 0 (Nat.zero_le _)
    rw [show 2*(j/2) = j by omega, show n-j+j = n by omega] at e
    rw [e, endpointTerm, even, if_neg (by decide : (0 : Nat) ≠ 1)]
    congr 1
    by_cases last : j = n
    · simp [last, row, entringer]
    · have pos : n-j = (n-j-1)+1 := by omega
      rw [if_neg last, pos]
      simp [row, entringer]
  · have e := differences_odd (j/2) (n-j) 0 (Nat.zero_le _)
    rw [show 2*(j/2)+1 = j by omega,
      show n-j+2*(j/2)+1 = n by omega, Nat.sub_zero] at e
    simpa [endpointTerm, odd, endpoint] using e

open Finset in
theorem endpoint_recurrence (n : Nat) :
    endpoint n = ∑ j ∈ range (n+1), (n.choose j : ℤ) * endpointTerm n j := by
  have e := newton_sum n 0 (row n)
  rw [Nat.zero_add] at e
  rw [endpoint, ← e]
  apply sum_congr rfl
  intro j hj
  rw [endpointTerm_eq n j (by simpa using hj)]

end A125054

namespace A125054

open Filter Finset Real
open scoped Topology

noncomputable def secant (x : ℝ) : ℝ := (cos x)⁻¹

noncomputable def secantAddTangent : ℝ → ℝ := secant + tan

theorem secant_smooth (n : Nat) : ContDiffAt ℝ n secant 0 :=
  contDiff_cos.contDiffAt.inv (by simp)

theorem tangent_smooth (n : Nat) : ContDiffAt ℝ n tan 0 :=
  contDiffAt_tan.mpr (by simp)

theorem cos_nonzero_near_zero : ∀ᶠ x : ℝ in 𝓝 0, cos x ≠ 0 :=
  continuous_cos.continuousAt.eventually_ne (by simp)

theorem secantAddTangent_identity :
    cos + sin * secantAddTangent =ᶠ[𝓝 (0 : ℝ)] secantAddTangent := by
  filter_upwards [cos_nonzero_near_zero] with x hx
  have h := sin_sq_add_cos_sq x
  change cos x + sin x * (secant x + tan x) = secant x + tan x
  rw [secant, tan_eq_sin_div_cos]
  field_simp
  nlinarith

noncomputable def trigEndpoint (n : Nat) : ℝ := iteratedDeriv n secantAddTangent 0

theorem sin_derivative_zero (j : Nat) :
    iteratedDeriv j sin 0 = if j % 2 = 1 then (-1 : ℝ)^(j/2) else 0 := by
  by_cases odd : j % 2 = 1
  · rw [if_pos odd]
    conv_lhs => rw [show j = 2*(j/2)+1 by omega]
    simp
  · rw [if_neg odd]
    conv_lhs => rw [show j = 2*(j/2) by omega]
    simp [iteratedDeriv_even_sin]

theorem cos_derivative_zero (n : Nat) :
    iteratedDeriv n cos 0 = if n % 2 = 1 then 0 else (-1 : ℝ)^(n/2) := by
  by_cases odd : n % 2 = 1
  · rw [if_pos odd]
    conv_lhs => rw [show n = 2*(n/2)+1 by omega]
    simp
  · rw [if_neg odd]
    conv_lhs => rw [show n = 2*(n/2) by omega]
    simp [iteratedDeriv_even_cos]

theorem trigEndpoint_recurrence (n : Nat) :
    trigEndpoint n = iteratedDeriv n cos 0 +
      ∑ j ∈ range (n+1), (n.choose j : ℝ) * iteratedDeriv j sin 0 * trigEndpoint (n-j) := by
  have hs : ContDiffAt ℝ n secantAddTangent 0 := (secant_smooth n).add (tangent_smooth n)
  rw [trigEndpoint, ← secantAddTangent_identity.iteratedDeriv_eq n,
    iteratedDeriv_add contDiff_cos.contDiffAt (show ContDiffAt ℝ n (sin * secantAddTangent) 0 from contDiff_sin.contDiffAt.mul hs),
    iteratedDeriv_mul contDiff_sin.contDiffAt hs]
  rfl

theorem trigEndpoint_eq_endpoint (n : Nat) : trigEndpoint n = (endpoint n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [trigEndpoint_recurrence, endpoint_recurrence n, Int.cast_sum]
    have single :
        (∑ j ∈ range (n+1), if j = n then iteratedDeriv n cos 0 else 0) =
          iteratedDeriv n cos 0 := by
      rw [sum_eq_single n]
      · simp
      · intro j _ h
        simp [h]
      · simp
    rw [← single, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by simpa using hj
    rw [sin_derivative_zero, cos_derivative_zero]
    by_cases odd : j % 2 = 1
    · rw [if_pos odd, ih (n-j) (by omega)]
      by_cases last : j = n
      · subst j
        simp [endpointTerm, odd]
      · simp [endpointTerm, odd, last, mul_assoc]
    · rw [if_neg odd]
      by_cases last : j = n
      · subst j
        simp [endpointTerm, odd]
      · simp [endpointTerm, odd, last]

theorem secant_odd_derivative_zero (k : Nat) : iteratedDeriv (2*k+1) secant 0 = 0 := by
  have even : (fun x => secant (-x)) = secant := by
    funext x
    simp [secant]
  have h := iteratedDeriv_comp_neg (2*k+1) secant (0 : ℝ)
  rw [even, neg_zero, pow_succ, pow_mul] at h
  simp at h
  linarith

theorem tangent_odd_derivative_eq_endpoint (k : Nat) :
    iteratedDeriv (2*k+1) tan 0 = (endpoint (2*k+1) : ℝ) := by
  simpa [trigEndpoint, secantAddTangent,
    iteratedDeriv_add (secant_smooth _) (tangent_smooth _), secant_odd_derivative_zero]
    using trigEndpoint_eq_endpoint (2*k+1)

open Polynomial

noncomputable def tangentPolynomial : Nat → ℝ[X]
  | 0 => 1
  | n+1 => derivative ((1+X^2) * tangentPolynomial n)

theorem tangentPolynomial_coeff (n j : Nat) :
    (tangentPolynomial n).coeff j = (iterate derivativeStep n origin j : ℝ) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [tangentPolynomial, iterate, origin, Polynomial.coeff_one]
  | succ n ih =>
    rw [tangentPolynomial, coeff_derivative, add_mul, one_mul, coeff_add, coeff_X_pow_mul']
    cases j with
    | zero =>
      simp [iterate, derivativeStep, ih]
    | succ j =>
      rw [if_pos (by omega : 2 ≤ j+1+1), show j+1+1-2 = j by omega, ih, ih]
      simp [iterate, derivativeStep]
      ring

noncomputable def tangentExpression (n : Nat) (x : ℝ) : ℝ :=
  ((1+X^2) * tangentPolynomial n).eval (tan x)

theorem tangent_hasDerivAt {x : ℝ} (hx : cos x ≠ 0) :
    HasDerivAt tan (1 + tan x ^ 2) x := by
  convert hasDerivAt_tan hx using 1
  rw [tan_eq_sin_div_cos]
  have h := sin_sq_add_cos_sq x
  field_simp
  linarith

theorem tangentExpression_deriv (n : Nat) :
    deriv (tangentExpression n) =ᶠ[𝓝 (0 : ℝ)] tangentExpression (n+1) := by
  filter_upwards [cos_nonzero_near_zero] with x hx
  have h := ((1+X^2) * tangentPolynomial n).hasDerivAt (tan x)
  have d := h.comp x (tangent_hasDerivAt hx)
  exact d.deriv.trans (by simp [tangentExpression, tangentPolynomial, mul_comm])

theorem tangentExpression_iterated (n : Nat) :
    iteratedDeriv (n+1) tan =ᶠ[𝓝 (0 : ℝ)] tangentExpression n := by
  induction n with
  | zero =>
    filter_upwards [cos_nonzero_near_zero] with x hx
    simpa [tangentExpression, tangentPolynomial] using (tangent_hasDerivAt hx).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv.trans (tangentExpression_deriv n)

theorem tangent_derivative_moment (n : Nat) :
    iteratedDeriv (n+1) tan 0 = (moment derivativeStep n : ℝ) := by
  rw [(tangentExpression_iterated n).eq_of_nhds, tangentExpression]
  simp [← coeff_zero_eq_eval_zero, tangentPolynomial_coeff, moment]

theorem endpoint_eq_derivative_moment (k : Nat) :
    entringer (2*k+1) (2*k+1) = moment derivativeStep (2*k) := by
  have h := (tangent_odd_derivative_eq_endpoint k).symm.trans (tangent_derivative_moment (2*k))
  simp only [endpoint, row, Int.cast_natCast] at h
  exact_mod_cast h

end A125054

namespace A125054

open OMA.S_oeis_a125054

theorem statement_entringer (n k : Nat) :
    OMA.S_oeis_a125054.entringer n k = A125054.entringer n k := by
  induction n generalizing k with
  | zero => simp [OMA.S_oeis_a125054.entringer, A125054.entringer]
  | succ n ih =>
    induction k with
    | zero => simp [OMA.S_oeis_a125054.entringer, A125054.entringer]
    | succ k hk => simp [OMA.S_oeis_a125054.entringer, A125054.entringer, ih, hk]

theorem statement_denominator (d j : Nat) : T d j = denominator d j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => simp [T, denominator, c, fractionWeight, ih]

theorem statement_series (d : Nat) : G d = conjecturedSeries d := by
  rw [G, statement_denominator, conjecturedSeries]

theorem statement_sequence (n : Nat) : a n = moment original n := by
  rw [a, original_binomial_derivative]
  simp only [tangent, statement_entringer, endpoint_eq_derivative_moment]

end A125054

theorem OMA.solution : type_of% @OMA.S_oeis_a125054.main := by
  intro n
  obtain ⟨N, h⟩ := A125054.eventually_coeff_conjecturedSeries n
  refine ⟨N, fun d hd => ?_⟩
  rw [A125054.statement_series, A125054.statement_sequence]
  exact h d hd

