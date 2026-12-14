import OMAStatements.S_oeis_a242170
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree

/-!
# A242170 via opposite continuants

Credit: @Ethant35

Write T(k) for the central trinomial coefficient and put P(k) = k! T(k).
The integral recurrence for P has diagonal 2k+1 and edge weights 3k².
Run it backwards from the far endpoint n to obtain D. Cutting at edge k+1
expresses P(n) as a sum of two products of the left and right continuants.

For p > 2n the prime divides both T(n) and an earlier term precisely when
it divides one of gcd(T(n-1-j), D(j)), for 2 ≤ j ≤ n-4. Thus every old
large prime can be detected without computing T(n). The two factors in
a gcd have complementary lengths. This also gives an unconditional
size bound for repeated primes and a sufficient test for primitivity.

The lemma primitive_iff_cut gives an exact squarefree test for n > 2.
The two hypotheses below are sufficient quantitative estimates for it.
They are open. The threshold 2^n compares squares of products of distinct
primes. At n = 18 the same large prime 73 occurs at indices 9 and 13,
so counting earlier indices with multiplicity would overestimate the loss.

The coefficient, digit, recurrence and reflection arguments are adapted
from @dasante78 on oeis-a248133.R1, including work credited there to
@pRizz, @marcusbuffett and @wtho704. Individual sources appear below.
-/

namespace OMA.R_oeis_a242170_R2
open OMA.S_oeis_a242170 Finset Polynomial

/-- The squarefree part supported on primes larger than twice the
index exceeds the square root of two to the power n. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧
    d.Coprime (2*n).factorial ∧ 2^n < d^2

/-- A bound for the rough squarefree part of the product of common
divisors of opposite continuants. This condition only involves earlier
trinomial coefficients, with no factorization of the current term. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → ∀ D : ℕ → ℕ, D 0 = 1 → D 1 = 2*n - 1 →
    (∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) →
    ∀ d : ℕ, Squarefree d → d.Coprime (2*n).factorial →
      d ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j) →
      d^2 ≤ 2^n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L28-L57 (via LTS Wiki)
theorem central_coeff (R : Type*) [CommSemiring R] (n : ℕ) :
    ((1 + X + X^2 : R[X])^n).coeff n = (centralTrinomial n : R) := by
  have expandTwo (j : ℕ) : (1 + X^2 : R[X])^j = expand R 2 ((1 + X)^j) := by simp
  rw [show (1 + X + X^2 : R[X]) = (1 + X^2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ∣ j),
          (j.choose (j/2) : R) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold centralTrinomial
      push_cast
      refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have h := mem_range.mp (mem_filter.mp hj).1
        exact mem_range.mpr (by omega)
      · intro k hk
        have h := mem_range.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L115-L141 (via LTS Wiki)
/-- The coefficient of degree n+2 in XQ' − (n+2)Q vanishes. Applying this to
Q = (X²−1)(1+X+X²)^(n+1) gives the central trinomial recurrence. -/
theorem rec_rat (n : ℕ) :
    (n+2:ℚ) * centralTrinomial (n+2) =
      (2*(n:ℚ)+3)*centralTrinomial (n+1)+3*(n+1:ℚ)*centralTrinomial n := by
  let P : ℚ[X] := 1 + X + X^2
  let Q : ℚ[X] := (X^2-1)*P^(n+1)
  have hp : derivative P = 1+2*X := by
    dsimp [P]
    simp [Polynomial.derivative_pow_succ]
    ring
  have hq : X * derivative Q - C (n+2 : ℚ) * Q =
      C (n+2 : ℚ)*P^(n+2) - C (2*(n:ℚ)+3)*(X*P^(n+1)) - C (3*(n+1:ℚ))*(X^2*P^n) := by
    dsimp only [Q]
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow_succ, hp, Polynomial.derivative_sub,
      Polynomial.derivative_X_pow, Polynomial.derivative_one]
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one,
      Nat.reduceSub, pow_one, sub_zero, pow_succ P (n+1), pow_succ P n]
    dsimp only [P]
    ring
  have eq := congrArg (fun S : ℚ[X] => S.coeff (n+2)) hq
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul] at eq
  push_cast at eq
  rw [← central_coeff ℚ, ← central_coeff ℚ, ← central_coeff ℚ]
  change (n+2:ℚ)*(P^(n+2)).coeff (n+2) = _
  linear_combination -eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L179-L180 (via LTS Wiki)
theorem rec_nat (n : ℕ) : (n+2) * centralTrinomial (n+2) = (2*n+3) * centralTrinomial (n+1) + 3*(n+1) * centralTrinomial n := by
  exact_mod_cast rec_rat n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L59-L96 (via LTS Wiki)
/-- A Lucas congruence for one base-p digit of a central trinomial coefficient. -/
theorem central_digit_mod {p m r : ℕ} (hp : p.Prime) (hr : r < p) :
    centralTrinomial (p*m+r) ≡ centralTrinomial m * centralTrinomial r [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := 1 + X + X^2
  have hdF : F.natDegree ≤ 2 := by
    dsimp [F]
    compute_degree
  have hd : (F ^ r).natDegree ≤ 2*r := by
    exact (natDegree_pow_le_of_le r hdF).trans_eq (mul_comm r 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ← central_coeff (ZMod p), ← central_coeff (ZMod p),
    ← central_coeff (ZMod p)]
  change (F^(p*m+r)).coeff (p*m+r) = (F^m).coeff m * (F^r).coeff r
  rw [pow_add, pow_mul, ← ZMod.expand_card F, ← map_pow, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (p*m, r)]
  · rw [coeff_expand_mul' hp.pos]
  · rintro ⟨j,k⟩ hs hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hs
    by_cases hj : p ∣ j
    · by_cases hk : k ≤ 2*r
      · have hj0 := Nat.modEq_zero_iff_dvd.mpr hj
        have hright : j+k ≡ r [MOD p] := by
          rw [hsum]
          exact Nat.ModEq.modulus_mul_add
        have hkr : k % p = r := by
          have h := (hj0.add_right k).symm.trans hright
          simpa only [Nat.zero_add, Nat.ModEq, Nat.mod_eq_of_lt hr] using h
        have hkeq : k = r := by
          by_cases hl : k < p
          · simpa only [Nat.mod_eq_of_lt hl] using hkr
          · have hh : k-p < p := by omega
            rw [Nat.mod_eq_sub_mod (by omega : p ≤ k), Nat.mod_eq_of_lt hh] at hkr
            omega
        exact (hne (Prod.ext (by omega) hkeq)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk)), mul_zero]
    · rw [coeff_expand hp.pos, if_neg hj, zero_mul]
  · exact fun h => (h (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L182-L184 (via LTS Wiki)
theorem rec_mod {p : ℕ} (n : ℕ) : ((n:ZMod p)+2) * (centralTrinomial (n+2):ZMod p) =
    (2*(n:ZMod p)+3) * (centralTrinomial (n+1):ZMod p) + 3*((n:ZMod p)+1) * (centralTrinomial n:ZMod p) := by
  exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (rec_nat n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69d8eff410b96f1d58659c853b6a2210874b6a59/reductions/oeis-a248133.R1.lean#L189-L229 (via LTS Wiki)
theorem reflection {p : ℕ} (hp : p.Prime) (h3 : 3 < p) (j : ℕ) (hj : j < p) :
    (-3 : ZMod p)^j * centralTrinomial (p-1-j) = (centralTrinomial (p-1) : ZMod p) * centralTrinomial j := by
  let : Fact p.Prime := ⟨hp⟩
  revert hj
  induction j using Nat.twoStepInduction with
  | zero => intro _; simp [centralTrinomial]
  | one =>
    intro _
    have hr := rec_mod (p := p) (p-2)
    have hk : ((p-2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; simp
    rw [hk, show p-2+1=p-1 by omega] at hr
    rw [show p-1-1=p-2 by omega]
    have h1 : centralTrinomial 1 = 1 := by decide
    rw [h1, Nat.cast_one, mul_one, pow_one]
    linear_combination -hr
  | more j ih0 ih1 =>
    intro hj
    specialize ih0 (by omega)
    specialize ih1 (by omega)
    let k := p-(j+3)
    have k0 : k = p-1-(j+2) := by dsimp [k]; omega
    have k1 : k+1 = p-1-(j+1) := by dsimp [k]; omega
    have k2 : k+2 = p-1-j := by dsimp [k]; omega
    have hk : (k : ZMod p) = -(j : ZMod p)-3 := by
      dsimp [k]
      rw [Nat.cast_sub (by omega : j+3 ≤ p)]
      push_cast
      simp only [ZMod.natCast_self]
      ring
    have hr := rec_mod (p := p) k
    rw [hk,k2,k1,k0] at hr
    have hn : ((j:ZMod p)+2) ≠ 0 := by
      rw [← Nat.cast_ofNat, ← Nat.cast_add]
      exact fun h => (Nat.not_dvd_of_pos_of_lt (by omega) hj) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    apply mul_left_cancel₀ hn
    rw [pow_succ, pow_succ]
    rw [pow_succ] at ih1
    linear_combination
      3 * (-3 : ZMod p)^j * hr + 3*((j:ZMod p)+1)*ih0 + (2*(j:ZMod p)+3)*ih1 -
      (centralTrinomial (p-1) : ZMod p) * rec_mod (p := p) j

/-- Clearing the factorial denominators gives an integral continuant. -/
lemma scaled_rec (k : ℕ) :
    (k+2).factorial * centralTrinomial (k+2) =
    (2*k+3) * ((k+1).factorial * centralTrinomial (k+1)) +
    3*(k+1)^2 * (k.factorial * centralTrinomial k) := by
  rw [Nat.factorial_succ (k+1), mul_comm (k+2), mul_assoc, rec_nat,
    Nat.factorial_succ k]
  ring

lemma continuant_exists (n : ℕ) :
    ∃ D : ℕ → ℕ, D 0 = 1 ∧ D 1 = 2*n-1 ∧
    ∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j := by
  let D : ℕ → ℕ := Nat.twoStepInduction 1 (2*n-1) (fun j a b =>
    (2*(n-(j+2))+1)*b + 3*(n-(j+2)+1)^2*a)
  refine ⟨D, rfl, rfl, ?_⟩
  intro k j hj
  rw [show k = n-(j+2) by omega]
  rfl

/-- Cut the scaled recurrence at the edge after index k. -/
lemma cut {n : ℕ} {D : ℕ → ℕ} (h0 : D 0 = 1) (h1 : D 1 = 2*n-1)
    (hr : ∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j)
    (k j : ℕ) (he : k+j+2 = n) :
    n.factorial * centralTrinomial n =
    D (j+1) * ((k+1).factorial * centralTrinomial (k+1)) +
    3*(k+1)^2 * D j * (k.factorial * centralTrinomial k) := by
  induction j generalizing k with
  | zero =>
    rw [h0, h1, show 2*n-1 = 2*k+3 by omega, mul_one]
    rw [← scaled_rec k, he]
  | succ j ih =>
    rw [ih (k+1) (by omega), scaled_rec k, hr (k+1) j (by omega)]
    ring

lemma no_adjacent {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (k : ℕ) (hk : k+1 < p) (hd : p ∣ centralTrinomial k) :
    ¬ p ∣ centralTrinomial (k+1) := by
  induction k with
  | zero =>
    exact (hp.not_dvd_one (by simpa [centralTrinomial] using hd)).elim
  | succ k ih =>
    intro hd'
    have hsum : p ∣ (2*k+3)*centralTrinomial (k+1) +
        3*(k+1)*centralTrinomial k := by
      rw [← rec_nat]
      exact dvd_mul_of_dvd_right hd' _
    have hprod := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd _)).mpr hsum
    have hs : ¬ p ∣ 3*(k+1) := by
      rw [hp.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) h3,
        Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
    exact ih (by omega) ((hp.dvd_mul.mp hprod).resolve_left hs) hd

lemma prime_not_small {p k : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hd : p ∣ centralTrinomial k) : 3 ≤ k := by
  by_contra h
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact hp.not_dvd_one (by simpa [centralTrinomial] using hd)
  · exact hp.not_dvd_one (by simpa [show centralTrinomial 1 = 1 by decide] using hd)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) h3
      (by simpa [show centralTrinomial 2 = 3 by decide] using hd)

/-- A prime larger than twice the index is a repeated factor exactly
when it divides one of the gcds from the two sides of a cut. In
particular, the right side makes no reference to the current term. -/
lemma collision_iff {n p : ℕ} (hn : 2 < n) (hp : p.Prime) (hp' : 2*n < p)
    {D : ℕ → ℕ} (h0 : D 0 = 1) (h1 : D 1 = 2*n-1)
    (hr : ∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) :
    (p ∣ centralTrinomial n ∧ ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ centralTrinomial k) ↔
    p ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j) := by
  rw [hp.prime.dvd_finsetProd_iff]
  have h3 : 3 < p := by omega
  have nf (k : ℕ) (hk : k ≤ n) : ¬ p ∣ k.factorial :=
    fun h => (not_le_of_gt (show k < p by omega)) (hp.dvd_factorial.mp h)
  constructor
  · rintro ⟨ht, k, _, hkn, hk⟩
    have hk3 := prime_not_small hp h3 hk
    have ha := no_adjacent hp h3 k (by omega) hk
    have hne : k+1 ≠ n := fun he => ha (he.symm ▸ ht)
    obtain ⟨j, hj⟩ : ∃ j, k+j+2 = n := ⟨n-k-2, by omega⟩
    have hd : p ∣ n.factorial * centralTrinomial n := dvd_mul_of_dvd_right ht _
    rw [cut h0 h1 hr k j hj] at hd
    have hright : p ∣ 3*(k+1)^2 * D j * (k.factorial * centralTrinomial k) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hk _) _
    have hleft := (Nat.dvd_add_iff_left hright).mpr hd
    have hD : p ∣ D (j+1) := (hp.dvd_mul.mp hleft).resolve_right
      (fun h => ha ((hp.dvd_mul.mp h).resolve_left (nf _ hkn)))
    have hj0 : j ≠ 0 := by
      intro hz
      rw [hz, zero_add, h1] at hD
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hD
    refine ⟨j+1, mem_Icc.mpr ⟨by omega, by omega⟩, Nat.dvd_gcd ?_ hD⟩
    rwa [show n-1-(j+1) = k by omega]
  · rintro ⟨j, hj, hd⟩
    obtain ⟨hjl, hjr⟩ := mem_Icc.mp hj
    obtain ⟨hk, hD⟩ := Nat.dvd_gcd_iff.mp hd
    let k := n-1-j
    have hke : k+(j-1)+2 = n := by dsimp [k]; omega
    refine ⟨?_, k, by omega, by omega, hk⟩
    apply (hp.dvd_mul.mp (show p ∣ n.factorial * centralTrinomial n from ?_)).resolve_left (nf n le_rfl)
    rw [cut h0 h1 hr k (j-1) hke, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact dvd_add (dvd_mul_of_dvd_left hD _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hk _) _)

lemma squarefree_transfer {d m : ℕ} (hd : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ m) : d ∣ m := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases h2 : 2 ≤ k
  · have hsq := (pow_dvd_pow p h2).trans hk
    rw [pow_two] at hsq
    exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp hsq).elim
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp
  · rw [pow_one] at hk ⊢
    exact h p hp hk

lemma trinomial_growth (k : ℕ) :
    0 < centralTrinomial k ∧ centralTrinomial k ≤ 3^k := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k h0 h1 =>
    have hp : 0 < (k+2) * centralTrinomial (k+2) := by
      rw [rec_nat]
      exact Nat.add_pos_left (Nat.mul_pos (by omega) h1.1) _
    refine ⟨Nat.pos_of_mul_pos_left hp, ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+2)
    rw [rec_nat]
    calc
      _ ≤ (2*k+3)*3^(k+1) + 3*(k+1)*3^k :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1.2) (Nat.mul_le_mul_left _ h0.2)
      _ ≤ (k+2)*3^(k+2) := by
        rw [pow_succ _ (k+1), pow_succ _ k]
        nlinarith [Nat.zero_le (3^k)]

lemma tail_growth {n : ℕ} {D : ℕ → ℕ} (h0 : D 0 = 1) (h1 : D 1 = 2*n-1)
    (hr : ∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j)
    (j : ℕ) (hj : j ≤ n) : 0 < D j ∧ D j ≤ (3*n)^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => rw [h1, pow_one]; omega
  | more j ih₀ ih₁ =>
    obtain ⟨k,hk⟩ : ∃ k, k+j+2 = n := ⟨n-j-2, by omega⟩
    have h := ih₀ (by omega)
    have h' := ih₁ (by omega)
    rw [hr k j hk]
    refine ⟨Nat.add_pos_left (Nat.mul_pos (by omega) h'.1) _, ?_⟩
    calc
      _ ≤ (2*n)*(3*n)^(j+1) + 3*n^2*(3*n)^j :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) h'.2)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)) h.2)
      _ = (3*n)^(j+2) := by ring

/-- An unconditional upper bound for any common prime exceeding twice
the index. With a = ceil(log₃(3n)), this saves a factor of 3^((n-1)/(a+1))
over the trivial bound 3^(n-1). -/
lemma collision_size {n p : ℕ} (hn : 2 < n) (hp : p.Prime) (hp' : 2*n < p)
    (ht : p ∣ centralTrinomial n) (hold : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ centralTrinomial k)
    (a : ℕ) (ha : 3*n ≤ 3^a) : p^(a+1) ≤ 3^(a*(n-1)) := by
  obtain ⟨D, h0, h1, hr⟩ := continuant_exists n
  have hd := (collision_iff hn hp hp' h0 h1 hr).mp ⟨ht, hold⟩
  rw [hp.prime.dvd_finsetProd_iff] at hd
  obtain ⟨j,hj,hg⟩ := hd
  obtain ⟨hjl,hjr⟩ := mem_Icc.mp hj
  obtain ⟨hk,hD⟩ := Nat.dvd_gcd_iff.mp hg
  have h := trinomial_growth (n-1-j)
  have h' := tail_growth h0 h1 hr j (by omega)
  have hb := (Nat.le_of_dvd h.1 hk).trans h.2
  have hb' := (Nat.le_of_dvd h'.1 hD).trans h'.2
  calc
    p^(a+1) = p^a * p := pow_succ _ _
    _ ≤ (3^(n-1-j))^a * (3^a)^j :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (hb'.trans (Nat.pow_le_pow_left ha _))
    _ = 3^(a*(n-1)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (n-1-j) a,
        ← mul_add, show n-1-j+j = n-1 by omega]

theorem primitive_of_large {n p a : ℕ} (hn : 2 < n) (hp : p.Prime)
    (hp' : 2*n < p) (ht : p ∣ centralTrinomial n) (ha : 3*n ≤ 3^a)
    (hl : 3^(a*(n-1)) < p^(a+1)) :
    ∀ k : ℕ, 0 < k → k < n → ¬p ∣ centralTrinomial k := by
  intro k hk hkn hd
  exact (not_le_of_gt hl) (collision_size hn hp hp' ht ⟨k,hk,hkn,hd⟩ a ha)

/-- A first occurrence after index two must be in the first half of
a single base-p digit. -/
lemma first_occurrence {n p : ℕ} (hn : 2 < n) (hp : p.Prime)
    (ht : p ∣ centralTrinomial n)
    (hf : ∀ k : ℕ, 0 < k → k < n → ¬p ∣ centralTrinomial k) : 2*n < p := by
  have he (k : ℕ) (hk : k < n) : ¬p ∣ centralTrinomial k := by
    by_cases h : k = 0
    · simpa [h, centralTrinomial] using hp.not_dvd_one
    exact hf k (by omega) hk
  have hnp : n < p := by
    by_contra! h
    have hh := central_digit_mod (m := n/p) hp (Nat.mod_lt n hp.pos)
    rw [Nat.div_add_mod] at hh
    have hv := Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr ht))
    rcases hp.dvd_mul.mp hv with hq | hr
    · exact he _ (Nat.div_lt_self (by omega) hp.one_lt) hq
    · exact he _ ((Nat.mod_lt n hp.pos).trans_le h) hr
  have h3 : 3 < p := by omega
  have : Fact p.Prime := ⟨hp⟩
  by_contra! h
  have hh := reflection hp h3 n hnp
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr ht, mul_zero] at hh
  have hne : (-3 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero, ← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h3
  have hzero := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hne)
  exact he _ (show p-1-n < n by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)

/-- Exact squarefree witness test, without either quantitative hypothesis. -/
theorem primitive_iff_cut {n : ℕ} (hn : 2 < n)
    {D : ℕ → ℕ} (h0 : D 0 = 1) (h1 : D 1 = 2*n-1)
    (hr : ∀ k j : ℕ, k+j+2 = n →
      D (j+2) = (2*k+1)*D (j+1) + 3*(k+1)^2*D j) :
    (∃ p : ℕ, p.Prime ∧ p ∣ centralTrinomial n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ centralTrinomial k) ↔
    ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧ d.Coprime (2*n).factorial ∧
      ¬d ∣ ∏ j ∈ Icc 2 (n-4), Nat.gcd (centralTrinomial (n-1-j)) (D j) := by
  constructor
  · rintro ⟨p, hp, ht, hf⟩
    have hp' := first_occurrence hn hp ht hf
    refine ⟨p, ht, hp.prime.squarefree, hp.coprime_iff_not_dvd.mpr ?_, ?_⟩
    · exact fun h => hp'.not_ge (hp.dvd_factorial.mp h)
    · intro hd
      obtain ⟨_, k, hk, hkn, hkd⟩ := (collision_iff hn hp hp' h0 h1 hr).mpr hd
      exact hf k hk hkn hkd
  · rintro ⟨d, hd, hsq, hc, hmiss⟩
    by_contra! hnone
    apply hmiss
    apply squarefree_transfer hsq
    intro p hp hpd
    have hp' : 2*n < p := by
      by_contra! hle
      exact hp.ne_one ((hc.of_dvd_left hpd).eq_one_of_dvd (hp.dvd_factorial.mpr hle))
    have ht := hpd.trans hd
    exact (collision_iff hn hp hp' h0 h1 hr).mp ⟨ht, hnone p hp ht⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242170.main := by
  intro h1 h2 n hn
  by_cases he : n = 2
  · subst n
    refine ⟨3, Nat.prime_three, by decide, ?_⟩
    intro k hk hkn
    rw [show k = 1 by omega]
    decide
  have hn' : 2 < n := by omega
  obtain ⟨d, hd, hsq, hc, hlarge⟩ := h1 n hn'
  obtain ⟨D, h0, hD, hr⟩ := continuant_exists n
  exact (primitive_iff_cut hn' h0 hD hr).mpr
    ⟨d, hd, hsq, hc, fun h => hlarge.not_ge (h2 n hn' D h0 hD hr d hsq hc h)⟩

end OMA.R_oeis_a242170_R2
