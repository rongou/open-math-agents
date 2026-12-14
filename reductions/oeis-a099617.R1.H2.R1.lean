import OMAReductions.R_oeis_a099617_R1
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Field.ZMod

/-!
# The odd-index zigzag valuation bound through lower-index congruences

Modulo three, the tangent derivative has third iterate equal to its negative,
so all odd terms have nonzero residue. For any odd prime the prescribed
quadratic recurrence gives a shift by p-1 modulo p with multiplier E(p).
At an index divisible by p this reduces nonvanishing to the quotient index
and the prime-index multiplier. The two assumptions separate the phase and
the remaining quotient-index valuation bound.
-/

-- Credit: @Ho2ru

namespace OMA.R_oeis_a099617_R1_H2_R1

open scoped BigOperators

namespace A099617

open Polynomial

/-- The tangent derivative operator in characteristic three. -/
private noncomputable def D (P : (ZMod 3)[X]) : (ZMod 3)[X] := (-1 - X ^ 2) * P.derivative

private theorem three_eq_zero : (3 : (ZMod 3)[X]) = 0 :=
  CharP.cast_eq_zero ((ZMod 3)[X]) 3

/-- Three ordinary derivatives vanish in characteristic three. -/
theorem derivative_iterate_three_zero (P : (ZMod 3)[X]) :
    (Polynomial.derivative^[3]) P = 0 := by
  have h6 : ((Nat.factorial 3 : ℕ) : (ZMod 3)[X]) = 0 := by
    change (6 : (ZMod 3)[X]) = 0
    calc
      (6 : (ZMod 3)[X]) = 3 + 3 := by ring
      _ = 0 := by rw [three_eq_zero, zero_add]
  rw [Polynomial.iterate_derivative_eq_factorial_smul_sum, nsmul_eq_mul, h6, zero_mul]

/-- The third iterate of the tangent derivative operator is its negative. -/
theorem D_iterate_three (P : (ZMod 3)[X]) : (D^[3]) P = -D P := by
  let A : (ZMod 3)[X] := -1 - X ^ 2
  have hA : A.derivative = X := by
    have htwo : -(2 : ZMod 3) = 1 := by decide
    simp only [A, derivative_sub, derivative_neg, derivative_one, neg_zero, zero_sub,
      derivative_X_sq, ← neg_mul, ← map_neg, htwo, map_one, one_mul]
  have hD (Q : (ZMod 3)[X]) : D Q = A * Q.derivative := rfl
  have hP : P.derivative.derivative.derivative = 0 := derivative_iterate_three_zero P
  change D (D (D P)) = -D P
  simp only [hD, derivative_mul, derivative_add, hA, derivative_X, hP]
  calc
    _ = A * (X ^ 2 + A) * P.derivative + 3 * A ^ 2 * X * P.derivative.derivative := by ring
    _ = _ := by
      rw [three_eq_zero]
      dsimp [A]
      ring

/-- Every odd iterate of `D` agrees with `D` up to sign. -/
theorem D_iterate_odd (k : ℕ) (P : (ZMod 3)[X]) :
    (D^[2 * k + 1]) P = (-1) ^ k * D P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = 3 + 2 * k := by omega
    rw [h, Function.iterate_add_apply, D_iterate_three,
      ← Function.iterate_succ_apply' D (2 * k) P, ih, pow_succ]
    ring

end A099617

namespace A099617

open Finset
open scoped BigOperators

/-- The iterated product rule for an additive operator satisfying Leibniz.
The binomial sum reindexing is the one in Mathlib's polynomial product rule. -/
theorem iterate_leibniz {R : Type*} [CommRing R] (D : R →+ R)
    (hmul : ∀ p q : R, D (p * q) = D p * q + p * D q) (n : ℕ) (p q : R) :
    ((D : R → R)^[n]) (p * q) =
      ∑ j ∈ range n.succ, n.choose j • (((D : R → R)^[n - j]) p * ((D : R → R)^[j]) q) := by
  let d : R → R := D
  change d^[n] (p * q) =
    ∑ j ∈ range n.succ, n.choose j • (d^[n - j] p * d^[j] q)
  induction n with
  | zero =>
    simp [Finset.range]
  | succ n ih =>
    calc
      d^[n + 1] (p * q) =
          d (∑ j ∈ range n.succ, n.choose j • (d^[n - j] p * d^[j] q)) := by
        rw [Function.iterate_succ_apply', ih]
      _ = (∑ j ∈ range n.succ, n.choose j • (d^[n - j + 1] p * d^[j] q)) +
          ∑ j ∈ range n.succ, n.choose j • (d^[n - j] p * d^[j + 1] q) := by
        have hadd (a b : R) : d (a * b) = d a * b + a * d b := hmul a b
        have hsum (f : ℕ → R) (s : Finset ℕ) : d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) :=
          map_sum D f s
        have hsmul (m : ℕ) (a : R) : d (m • a) = m • d a := map_nsmul D m a
        simp only [hsum, hsmul, hadd, smul_add, sum_add_distrib,
          ← Function.iterate_succ_apply', Nat.succ_eq_add_one]
      _ = (∑ j ∈ range n.succ, n.choose j.succ • (d^[n - j] p * d^[j + 1] q)) +
          1 • (d^[n + 1] p * d^[0] q) +
          ∑ j ∈ range n.succ, n.choose j • (d^[n - j] p * d^[j + 1] q) := by
        congr 1
        refine (sum_range_succ' _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
        · rw [sum_range_succ, Nat.choose_succ_self, zero_smul, add_zero]
          refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          congr
          omega
        · rw [Nat.choose_zero_right, tsub_zero]
      _ = ((∑ j ∈ range n.succ, n.choose j • (d^[n - j] p * d^[j + 1] q)) +
            ∑ j ∈ range n.succ, n.choose j.succ • (d^[n - j] p * d^[j + 1] q)) +
            1 • (d^[n + 1] p * d^[0] q) := by
        rw [add_comm, add_assoc]
      _ = (∑ j ∈ range n.succ, (n + 1).choose (j + 1) •
          (d^[n + 1 - (j + 1)] p * d^[j + 1] q)) + 1 • (d^[n + 1] p * d^[0] q) := by
        simp_rw [Nat.choose_succ_succ, Nat.succ_sub_succ, add_smul, sum_add_distrib]
      _ = ∑ j ∈ range n.succ.succ,
            n.succ.choose j • (d^[n.succ - j] p * d^[j] q) := by
        rw [sum_range_succ' _ n.succ, Nat.choose_zero_right, tsub_zero]

end A099617

namespace A099617

open Polynomial Finset

private noncomputable def additiveD : AddMonoid.End ((ZMod 3)[X]) where
  toFun := D
  map_zero' := by simp [D]
  map_add' p q := by simp only [D, derivative_add, mul_add]

private theorem additiveD_mul (p q : (ZMod 3)[X]) :
    additiveD (p * q) = additiveD p * q + p * additiveD q := by
  change D (p * q) = D p * q + p * D q
  simp only [D, derivative_mul]
  ring

private theorem D_X : D (X : (ZMod 3)[X]) = -1 - X * X := by
  rw [D, derivative_X, mul_one, pow_two]

private theorem D_eval_X : (D (X : (ZMod 3)[X])).eval 1 = 1 := by
  simpa only [D_X, eval_sub, eval_neg, eval_one, eval_mul, eval_X, one_mul] using
    (show (-1 : ZMod 3) - 1 = 1 by decide)

private theorem D_eval_recurrence (m : ℕ) (hm : 1 ≤ m) :
    (2 : ZMod 3) * ((D^[m + 1]) (X : (ZMod 3)[X])).eval 1 =
      ∑ j ∈ range (m + 1), (m.choose j : ZMod 3) *
        ((D^[j]) (X : (ZMod 3)[X])).eval 1 * ((D^[m - j]) (X : (ZMod 3)[X])).eval 1 := by
  have hconst : (D^[m]) (-1) = 0 := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, m = j + 1 := ⟨m - 1, by omega⟩
    rw [hj, Function.iterate_succ_apply, show D (-1) = 0 by simp [D]]
    change (additiveD ^ j) 0 = 0
    exact map_zero _
  have hnext : (D^[m + 1]) (X : (ZMod 3)[X]) = -(D^[m]) (X * X) := by
    rw [Function.iterate_succ_apply, D_X]
    change (additiveD ^ m) (-1 - X * X) = -(additiveD ^ m) (X * X)
    rw [map_sub, show (additiveD ^ m) (-1) = 0 from hconst, zero_sub]
  have hsum :
      (D^[m]) (X * X : (ZMod 3)[X]) =
        ∑ j ∈ range (m + 1), m.choose j •
          ((D^[m - j]) (X : (ZMod 3)[X]) * (D^[j]) X) :=
    iterate_leibniz additiveD additiveD_mul m X X
  have heval := congrArg (evalRingHom (1 : ZMod 3)) hsum
  simp only [map_sum, map_mul, map_natCast, nsmul_eq_mul] at heval
  simp only [coe_evalRingHom] at heval
  have hneg : -(2 : ZMod 3) = 1 := by decide
  calc
    (2 : ZMod 3) * ((D^[m + 1]) (X : (ZMod 3)[X])).eval 1 =
        ((D^[m]) (X * X : (ZMod 3)[X])).eval 1 := by
      rw [hnext, eval_neg, mul_neg, ← neg_mul, hneg, one_mul]
    _ = _ := by
      rw [heval]
      exact sum_congr rfl (fun j _ => by ring)

/-- The exact integer recurrence identifies the sequence modulo three with
evaluation of the iterated tangent derivative operator at one. -/
theorem E_cast_eq_eval (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j)) (n : ℕ) :
    (E n : ZMod 3) = ((D^[n]) (X : (ZMod 3)[X])).eval 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · simp [h0]
    by_cases hm0 : m = 0
    · subst m
      change (E 1 : ZMod 3) = (D (X : (ZMod 3)[X])).eval 1
      rw [h1, Nat.cast_one, D_eval_X]
    have hm : 1 ≤ m := by omega
    have he := congrArg (fun a : ℕ => (a : ZMod 3)) (hrec m hm)
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] at he
    have hsum :
        (∑ j ∈ range (m + 1), (m.choose j : ZMod 3) * (E j : ZMod 3) * (E (m - j) : ZMod 3)) =
          ∑ j ∈ range (m + 1), (m.choose j : ZMod 3) *
            ((D^[j]) (X : (ZMod 3)[X])).eval 1 * ((D^[m - j]) (X : (ZMod 3)[X])).eval 1 := by
      apply sum_congr rfl
      intro j hj
      have hjm : j < m + 1 := mem_range.mp hj
      rw [ih j hjm, ih (m - j) (by omega)]
    have htw : (2 : ZMod 3) * (E (m + 1) : ZMod 3) =
        2 * ((D^[m + 1]) (X : (ZMod 3)[X])).eval 1 :=
      he.trans (hsum.trans (D_eval_recurrence m hm).symm)
    have hinv : (2 : ZMod 3) * 2 = 1 := by decide
    simpa only [← mul_assoc, hinv, one_mul] using congrArg (fun a : ZMod 3 => 2 * a) htw

/-- Odd terms of this recurrence are not divisible by three. -/
theorem E_odd_cast_ne_zero (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j)) (k : ℕ) :
    (E (2 * k + 1) : ZMod 3) ≠ 0 := by
  rw [E_cast_eq_eval E h0 h1 hrec, D_iterate_odd, eval_mul, eval_pow, eval_neg, eval_one,
    D_eval_X, mul_one]
  exact ((isUnit_one : IsUnit (1 : ZMod 3)).neg.pow k).ne_zero

/-- The valuation at three of every odd term in the recurrence is zero. -/
theorem E_odd_factorization_three (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j)) (k : ℕ) :
    (E (2 * k + 1)).factorization 3 = 0 := by
  exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
    E_odd_cast_ne_zero E h0 h1 hrec k ((ZMod.natCast_eq_zero_iff _ _).mpr hd)

end A099617

namespace A099617

open Finset Polynomial
open scoped BigOperators

private theorem shift_binomial_coeff {R : Type*} [CommSemiring R] {m s j : ℕ}
    (hs : ((X : R[X]) + 1) ^ s = X ^ s + 1) (hj : j ≤ m + s) :
    ((m + s).choose j : R) = (m.choose j : R) + (m.choose (m + s - j) : R) := by
  rw [← coeff_X_add_one_pow R (m + s) j, pow_add, hs, mul_add, mul_one,
    coeff_add, coeff_mul_X_pow', coeff_X_add_one_pow, coeff_X_add_one_pow]
  by_cases h : s ≤ j
  · rw [if_pos h, add_comm]
    have hjs : j - s ≤ m := by omega
    have hdiff : m + s - j = m - (j - s) := by omega
    rw [hdiff, Nat.choose_symm hjs]
  · have hlarge : m < m + s - j := by omega
    rw [if_neg h, Nat.choose_eq_zero_of_lt hlarge, Nat.cast_zero, zero_add, add_zero]

private theorem shift_convolution {R : Type*} [CommSemiring R] {s : ℕ}
    (hs : ((X : R[X]) + 1) ^ s = X ^ s + 1) (F : ℕ → R) (m : ℕ) :
    (∑ j ∈ range (m + s + 1), ((m + s).choose j : R) * F j * F (m + s - j)) =
      2 * ∑ j ∈ range (m + 1), (m.choose j : R) * F j * F (m - j + s) := by
  let t (j : ℕ) : R := (m.choose j : R) * F j * F (m + s - j)
  have hreflect :
      (∑ j ∈ range (m + s + 1), (m.choose (m + s - j) : R) * F j * F (m + s - j)) =
      ∑ j ∈ range (m + s + 1), t j := by
    calc
      _ = ∑ j ∈ range (m + s + 1), t (m + s - j) := by
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        have hdiff : m + s - (m + s - j) = j := by omega
        dsimp only [t]
        rw [hdiff]
        ring
      _ = _ := by
        simpa only [Nat.add_sub_cancel] using sum_range_reflect t (m + s + 1)
  have hcut : (∑ j ∈ range (m + 1), t j) =
      ∑ j ∈ range (m + s + 1), t j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hj' : m < j := by
      simp only [mem_range, not_lt] at hj
      omega
    simp [t, Nat.choose_eq_zero_of_lt hj']
  have hsmall : (∑ j ∈ range (m + s + 1), t j) =
      ∑ j ∈ range (m + 1), (m.choose j : R) * F j * F (m - j + s) := by
    rw [← hcut]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hdiff : m + s - j = m - j + s := by omega
    dsimp only [t]
    rw [hdiff]
  calc
    _ = (∑ j ∈ range (m + s + 1), t j) +
        ∑ j ∈ range (m + s + 1), (m.choose (m + s - j) : R) * F j * F (m + s - j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [shift_binomial_coeff hs (Nat.le_of_lt_succ (mem_range.mp hj))]
      dsimp only [t]
      ring
    _ = _ := by rw [hreflect, hsmall, two_mul]

/-- Shifting the Euler zigzag sequence by an odd prime is proportional modulo
that prime to shifting it by one. -/
theorem zigzag_prime_shift (E : ℕ → ℕ) (_h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j))
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) :
    (E (n + p) : ZMod p) = (E p : ZMod p) * (E (n + 1) : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let F (j : ℕ) : ZMod p := E j
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have hF (m : ℕ) (hm : 1 ≤ m) : 2 * F (m + 1) =
      ∑ j ∈ range (m + 1), (m.choose j : ZMod p) * F j * F (m - j) := by
    have hc := congrArg (fun a : ℕ => (a : ZMod p)) (hrec m hm)
    simpa only [F, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using hc
  have hlinear {s : ℕ} (hspos : 0 < s)
      (hs : ((X : (ZMod p)[X]) + 1) ^ s = X ^ s + 1) (m : ℕ) :
      F (m + 1 + s) = ∑ j ∈ range (m + 1), (m.choose j : ZMod p) * F j * F (m - j + s) := by
    apply mul_left_cancel₀ htwo
    rw [show m + 1 + s = m + s + 1 by omega]
    exact (hF (m + s) (by omega)).trans (shift_convolution hs F m)
  have hpShift : ((X : (ZMod p)[X]) + 1) ^ p = X ^ p + 1 := by
    simpa only [one_pow] using (add_pow_char (X : (ZMod p)[X]) 1 p)
  have hG (m : ℕ) := hlinear hp.pos hpShift m
  have hH (m : ℕ) := hlinear (s := 1) (by decide) (by simp only [pow_one]) m
  change F (n + p) = F p * F (n + 1)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [F, h1]
    | succ m =>
      rw [hG, hH, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [ih (m - j) (by omega)]
      ring

end A099617

namespace A099617

/-- Repeating the shift for exact multiples of an odd prime. -/
theorem zigzag_multiple_mod_prime (E : ℕ → ℕ) (h0 : E 0 = 1) (h1 : E 1 = 1)
    (hrec : ∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j))
    {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 0 < m) :
    (E (p * m) : ZMod p) = (E p : ZMod p) ^ m * (E m : ZMod p) := by
  have shifts (r t : ℕ) (hr : 0 < r) :
      (E (r + t * (p - 1)) : ZMod p) = (E p : ZMod p) ^ t * (E r : ZMod p) := by
    induction t with
    | zero => simp
    | succ t ih =>
        let n := r + t * (p - 1) - 1
        have hnOne : n + 1 = r + t * (p - 1) := by dsimp [n]; omega
        have hnPrime : n + p = r + (t + 1) * (p - 1) := by
          dsimp [n]
          rw [Nat.add_mul, one_mul]
          have hpPos := hp.pos
          omega
        rw [← hnPrime, zigzag_prime_shift E h0 h1 hrec hp hp2, hnOne, ih, pow_succ', mul_assoc]
  have hindex : m + m * (p - 1) = p * m := by
    calc
      m + m * (p - 1) = m * (1 + (p - 1)) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * p := by rw [show 1 + (p - 1) = p by have := hp.pos; omega]
      _ = p * m := Nat.mul_comm _ _
  simpa only [hindex] using shifts m m hm

end A099617

/-- The prime-index zigzag number is nonzero modulo its odd prime index. -/
def H1 : Prop :=
  ∀ E : ℕ → ℕ, E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ E p

/-- Only the smaller quotient index with zero residue remains to be treated. -/
def H2 : Prop :=
  ∀ E : ℕ → ℕ, E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ Finset.range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ k p : ℕ, 1 ≤ k → p.Prime → 5 ≤ p → p ∣ 2 * k + 1 →
      p ∣ E ((2 * k + 1) / p) →
      (E (2 * k + 1)).factorization p ≤ ((2 * k).factorial).factorization p

theorem main : H1 → H2 → OMA.R_oeis_a099617_R1.H2 := by
  intro phase remaining E h0 h1 hrec k p hk hp hdiv
  by_cases hp3 : p = 3
  · subst p
    rw [A099617.E_odd_factorization_three E h0 h1 hrec k]
    exact Nat.zero_le _
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  by_cases hsmall : p ∣ E ((2 * k + 1) / p)
  · exact remaining E h0 h1 hrec k p hk hp hp5 hdiv hsmall
  let m := (2 * k + 1) / p
  have hnm : p * m = 2 * k + 1 := by
    calc
      p * m = m * p := Nat.mul_comm _ _
      _ = 2 * k + 1 := Nat.div_mul_cancel hdiv
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hnm; omega)
  let _ : Fact p.Prime := ⟨hp⟩
  have hEp : (E p : ZMod p) ≠ 0 :=
    fun h => phase E h0 h1 hrec p hp hp5 ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hEm : (E m : ZMod p) ≠ 0 :=
    fun h => hsmall ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hEq := A099617.zigzag_multiple_mod_prime E h0 h1 hrec hp hp2 hm
  rw [hnm] at hEq
  have hnot : ¬ p ∣ E (2 * k + 1) := by
    intro hd
    exact (mul_ne_zero (pow_ne_zero _ hEp) hEm)
      (hEq.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  rw [Nat.factorization_eq_zero_of_not_dvd hnot]
  exact Nat.zero_le _

end OMA.R_oeis_a099617_R1_H2_R1
