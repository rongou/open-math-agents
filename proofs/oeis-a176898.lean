import OMAStatements.S_oeis_a176898
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/- Crux. For all primes p > 3, all n : ℕ with n < p, all s : ℤ with s = 1 or s = -1,
and all r t : ℕ with 3s(2r+1) = 2+sp and -3s(2t+1) = 2-5sp,
  4 B(n) = 108^n s (5 F(r,n) - F(t,n)) in ZMod p,
where B(0) = 1, B(n) = 2 a(n) for n > 0, and
F(r,n) = (-4)^n (choose (r+n+1) (2n+1) + choose (r+n) (2n+1)).
-/

open Nat Finset OMA.S_oeis_a176898

namespace SunSum

-- The contribution of a single prime power to the factorial ratio is nonnegative.
lemma floorBound (n q : ℕ) (hq : 1 < q) :
    3*n/q + 2*n/q + (2*n+1)/q ≤ 6*n/q + n/q := by
  let u := n/q
  have pos : 0 < q := by omega
  have lo : u*q ≤ n := Nat.div_mul_le_self _ _
  have hi : n < (u+1)*q := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have h2 : (2*n+1)/q < 2*u+2 := (Nat.div_lt_iff_lt_mul pos).mpr (by nlinarith)
  have h2' : 2*n/q ≤ (2*n+1)/q := Nat.div_le_div_right (by omega)
  have h3 : 3*n/q < 3*u+3 := (Nat.div_lt_iff_lt_mul pos).mpr (by nlinarith)
  change _ ≤ _ + u
  by_cases h : 3*n < (3*u+1)*q
  · have a : 3*n/q < 3*u+1 := (Nat.div_lt_iff_lt_mul pos).mpr h
    have b : (2*n+1)/q < 2*u+1 := (Nat.div_lt_iff_lt_mul pos).mpr (by nlinarith)
    have c : 6*u ≤ 6*n/q := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith)
    omega
  by_cases k : 3*n < (3*u+2)*q
  · have a : 3*n/q < 3*u+2 := (Nat.div_lt_iff_lt_mul pos).mpr k
    by_cases j : 2*n < (2*u+1)*q
    · have b : 2*n/q < 2*u+1 := (Nat.div_lt_iff_lt_mul pos).mpr j
      have c : 6*u+2 ≤ 6*n/q := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith)
      omega
    · have c : 6*u+3 ≤ 6*n/q := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith)
      omega
  · have c : 6*u+4 ≤ 6*n/q := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith)
    omega

-- At the first power of two above 3n the contribution is strictly positive.
lemma ratioDvd (n : ℕ) (hn : 0 < n) :
    2 * ((3*n)! * (2*n)! * (2*n+1)!) ∣ (6*n)! * (n)! := by
  apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
  intro p hp
  let b := Nat.log p (6*n) + 1
  have hb : ∀ x ≤ 6*n, Nat.log p x < b := fun x hx =>
    Nat.lt_succ_of_le (Nat.log_mono_right hx)
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply]
  rw [factorization_factorial hp (hb (3*n) (by omega)),
    factorization_factorial hp (hb (2*n) (by omega)),
    factorization_factorial hp (hb (2*n+1) (by omega)),
    factorization_factorial hp (hb (6*n) (by omega)),
    factorization_factorial hp (hb n (by omega))]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  have hle : ∀ i ∈ Ico 1 b, 3*n/p^i + 2*n/p^i + (2*n+1)/p^i ≤ 6*n/p^i + n/p^i :=
    fun i hi => floorBound n _ (Nat.one_lt_pow (by have := (mem_Ico.mp hi).1; omega) hp.one_lt)
  by_cases h : p = 2
  · subst p
    rw [hp.factorization_self, one_add]
    apply Nat.succ_le_of_lt
    apply Finset.sum_lt_sum hle
    let i := Nat.log 2 (3*n) + 1
    have h1 : 3*n < 2^i := Nat.lt_pow_succ_log_self (by decide) _
    have h2 : 2^i ≤ 6*n := by
      dsimp [i]
      rw [pow_succ]
      have := Nat.pow_log_le_self 2 (x := 3*n) (by omega)
      omega
    have h3 : 6*n < 2^b := Nat.lt_pow_succ_log_self (by decide) _
    have hi : i < b := by
      by_contra! hi
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hi
      omega
    refine ⟨i, mem_Ico.mpr ⟨by unfold i; omega, hi⟩, ?_⟩
    rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt (show 2*n < 2^i by omega),
      Nat.div_eq_of_lt (show 2*n+1 < 2^i by omega)]
    have : 0 < 6*n/2^i := Nat.div_pos h2 (by positivity)
    exact Nat.add_pos_left this _
  · rw [Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hp prime_two).mp h),
      zero_add]
    exact Finset.sum_le_sum hle

-- Restore the constant term, and remove division before working modulo p.
def B (n : ℕ) := if n = 0 then 1 else 2 * a n

lemma B_eq (n : ℕ) :
    B n * (2*n+1)! * (3*n)! * (2*n)! = (6*n)! * (n)! := by
  by_cases h : n = 0
  · subst n
    simp [B]
  obtain ⟨v, hv⟩ := ratioDvd n (by omega)
  have c6 : (6*n).choose (3*n) * (3*n)! * (3*n)! = (6*n)! := by
    simpa only [show 3*n + 3*n = 6*n by omega] using
      Nat.add_choose_mul_factorial_mul_factorial (3*n) (3*n)
  have c3 : (3*n).choose n * (2*n)! * (n)! = (3*n)! := by
    simpa only [show 2*n + n = 3*n by omega] using
      Nat.add_choose_mul_factorial_mul_factorial (2*n) n
  have c2 : (2*n).choose n * (n)! * (n)! = (2*n)! := by
    simpa only [show n+n = 2*n by omega] using Nat.add_choose_mul_factorial_mul_factorial n n
  have ha : a n = v := by
    unfold a
    symm
    apply Nat.eq_div_of_mul_eq_right (by have := Nat.choose_pos (show n ≤ 2*n by omega); positivity)
    apply Nat.mul_right_cancel (show 0 < (3*n)! * (2*n)! * (n)! * (n)! by positivity)
    calc
      _ = 2 * ((3*n)! * (2*n)! * (2*n+1)!) * v := by
        rw [factorial_succ]
        calc
          _ = 2 * ((3*n)! * (2*n)! * ((2*n+1)*((2*n).choose n * (n)! * (n)!))) * v := by ring
          _ = _ := by rw [c2]
      _ = (6*n)! * (n)! := hv.symm
      _ = (6*n).choose (3*n) * (3*n).choose n * ((3*n)! * (2*n)! * (n)! * (n)!) := by
        rw [← c6]
        calc
          _ = (6*n).choose (3*n) * (3*n)! * ((3*n).choose n * (2*n)! * (n)!) * (n)! := by rw [c3]
          _ = _ := by ring
  rw [B, if_neg h, ha, hv]
  ring

def X (n : ℕ) : ℤ := (B n : ℤ) * (2*n+1)!

lemma X_step (n : ℕ) :
    X (n+1) = 12 * ((6*n+1 : ℤ) * (6*n+5 : ℤ)) * X n := by
  unfold X
  norm_cast
  apply Nat.mul_right_cancel (show 0 < (3*(n+1))! * (2*(n+1))! by positivity)
  calc
    _ = (6*(n+1))! * (n+1)! := by rw [← mul_assoc, B_eq]
    _ = 12 * ((6*n+1) * (6*n+5)) * ((6*n)! * (n)!) *
        ((3*n+3)*(3*n+2)*(3*n+1)*(2*n+2)*(2*n+1)) := by
      rw [show 6*(n+1) = 6*n+6 by omega]
      simp only [factorial_succ]
      ring
    _ = _ := by
      rw [← B_eq, show 3*(n+1) = 3*n+3 by omega, show 2*(n+1) = 2*n+2 by omega]
      simp only [factorial_succ]
      ring

-- Consecutive applications of Pascal's identity express the coefficients
-- of an odd multiple-angle polynomial using integral binomial coefficients.
def F (r n : ℕ) : ℤ :=
  (-4)^n * (((r+n+1).choose (2*n+1) : ℤ) + (r+n).choose (2*n+1))

lemma chooseUp (m k : ℕ) :
    ((m+1).choose (k+1) : ℤ) * (k+1 : ℤ) = (m+1 : ℤ) * m.choose k := by
  exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm

lemma chooseRight (m k : ℕ) :
    (m.choose (k+1) : ℤ) * (k+1 : ℤ) = (m-k : ℤ) * m.choose k := by
  have h := chooseUp m k
  rw [Nat.choose_succ_succ', Nat.cast_add] at h
  linear_combination h

def Y (r n : ℕ) : ℤ := ((2*n+1)! : ℤ) * F r n

lemma Y_eq (r n : ℕ) :
    Y r n = (-4 : ℤ)^n * (2*r+1 : ℤ) * ((2*n)! : ℤ) * (r+n).choose (2*n) := by
  unfold Y F
  rw [Nat.factorial_succ]
  have h := chooseUp (r+n) (2*n)
  have k := chooseRight (r+n) (2*n)
  push_cast at h k ⊢
  linear_combination (-4 : ℤ)^n * ((2*n)! : ℤ) * (h + k)

lemma Y_step (r n : ℕ) :
    Y r (n+1) = ((2*n+1 : ℤ)^2 - (2*r+1 : ℤ)^2) * Y r n := by
  rw [Y_eq, Y_eq, pow_succ, show 2*(n+1) = 2*n+1+1 by omega,
    show r+(n+1) = r+n+1 by omega, factorial_succ, factorial_succ]
  have h := chooseUp (r+n) (2*n+1)
  have k := chooseRight (r+n) (2*n)
  push_cast at h k ⊢
  linear_combination (-4 : ℤ)^n * (-4) * (2*r+1 : ℤ) * ((2*n)! : ℤ) *
    ((2*n+1 : ℤ)*h + (r+n+1 : ℤ)*k)

-- After multiplying by (2n+1)!, all three recurrences are division free.
-- The two shifted parameters have displacements sp and -5sp from 2.
def Z (s : ℤ) (r n : ℕ) : ℤ := s * 108^n * Y r n

lemma Z_zero (s : ℤ) (r : ℕ) : Z s r 0 = s*(2*r+1 : ℤ) := by
  simp [Z, Y_eq]

lemma Z_step (s z : ℤ) (r n : ℕ) (hs : s^2 = 1)
    (hr : 3*s*(2*r+1 : ℤ) = 2+z) :
    Z s r (n+1) =
      (12 * ((6*n+1 : ℤ) * (6*n+5 : ℤ)) - 48*z - 12*z^2) * Z s r n := by
  have h : 9*(2*r+1 : ℤ)^2 = (2+z)^2 := by
    rw [← hr, mul_pow, mul_pow, hs]
    ring
  unfold Z
  rw [pow_succ, Y_step]
  linear_combination -12 * s * 108^n * Y r n * h

-- The weight 5 cancels the first-order variation modulo p squared.
lemma invariantStep (p s A x u v : ℤ) (h : p ∣ v-u) (k : p^2 ∣ 5*u+v-4*x) :
    let U := (A - 48*(s*p) - 12*(s*p)^2)*u
    let V := (A - 48*(-5*(s*p)) - 12*(-5*(s*p))^2)*v
    p ∣ V-U ∧ p^2 ∣ 5*U+V-4*(A*x) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := k
  constructor
  · refine ⟨A*b + (240*s-300*s^2*p)*v + (48*s+12*s^2*p)*u, ?_⟩
    linear_combination A*hb
  · refine ⟨A*c + 240*s*b - 60*s^2*u - 300*s^2*v, ?_⟩
    linear_combination A*hc + 240*s*p*hb

lemma invariant (p s : ℤ) (r t : ℕ) (hs : s^2 = 1)
    (hr : 3*s*(2*r+1 : ℤ) = 2+s*p) (ht : 3*(-s)*(2*t+1 : ℤ) = 2+(-5*(s*p))) (n : ℕ) :
    p ∣ Z (-s) t n - Z s r n ∧ p^2 ∣ 5*Z s r n + Z (-s) t n - 4*X n := by
  induction n with
  | zero =>
    rw [Z_zero, Z_zero, show X 0 = 1 by simp [X, B]]
    constructor
    · refine ⟨-2*s, ?_⟩
      linarith
    · refine ⟨0, ?_⟩
      linarith
  | succ n ih =>
    rw [Z_step s (s*p) r n hs hr, Z_step (-s) (-5*(s*p)) t n (by simpa using hs) ht,
      X_step]
    exact invariantStep p s _ _ _ _ ih.1 ih.2

-- Since 2n+1 < 2p, the factorial consumes at most one power of p.
lemma factorialCancel {p n : ℕ} (hp : p.Prime) (hn : n < p) {c : ℤ}
    (hc : (p : ℤ)^2 ∣ ((2*n+1)! : ℤ)*c) : (p : ℤ) ∣ c := by
  have hb : 2*n+1 < p^2 := by nlinarith [hp.two_le]
  have hsmall : ¬(p : ℤ)^2 ∣ ((2*n+1)! : ℤ) := by
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast, hp.pow_dvd_iff_le_factorization
      (factorial_ne_zero _), factorization_factorial hp (Nat.log_lt_of_lt_pow (by omega) hb),
      show Ico 1 2 = ({1} : Finset ℕ) from Nat.Ico_succ_singleton 1, sum_singleton, pow_one]
    exact not_le.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))
  have hprime := Nat.prime_iff_prime_int.mp hp
  by_contra h
  have hd := (hprime.dvd_mul.mp (dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hc)).resolve_right h
  obtain ⟨d, hd⟩ := hd
  rw [hd, mul_assoc, pow_two] at hc
  have he := (hprime.dvd_mul.mp ((Int.mul_dvd_mul_iff_left hprime.ne_zero).mp hc)).resolve_right h
  apply hsmall
  rw [hd, pow_two]
  exact mul_dvd_mul_left _ he

lemma coefficient {p : ℕ} (hp : p.Prime) (s : ℤ) (r t : ℕ) (hs : s^2 = 1)
    (hr : 3*s*(2*r+1 : ℤ) = 2+s*p) (ht : 3*(-s)*(2*t+1 : ℤ) = 2+(-5*(s*p)))
    (n : ℕ) (hn : n < p) :
    4 * (B n : ZMod p) =
      108^n * (s : ZMod p) * (5 * (F r n : ZMod p) - F t n) := by
  have h : (p : ℤ) ∣ (108^n * s * (5*F r n - F t n) - 4*(B n : ℤ)) := by
    apply factorialCancel hp hn
    convert (invariant p s r t hs hr ht n).2 using 1
    unfold Z Y X
    ring
  have he := (ZMod.intCast_eq_intCast_iff_dvd_sub (4*(B n : ℤ))
    (108^n * s * (5*F r n - F t n)) p).mpr h
  push_cast at he
  exact he

-- Adding adjacent rows telescopes, leaving only the last binomial coefficient.
lemma adjacent (r n : ℕ) :
    (∑ i ∈ range (n+1), F (r+1) i) + (∑ i ∈ range (n+1), F r i) =
      4 * (-4 : ℤ)^n * (r+1+n).choose (2*n+1) := by
  induction n with
  | zero =>
    simp [F]
    ring
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (F r)]
    have h : F (r+1) (n+1) + F r (n+1) =
        4 * (-4 : ℤ)^(n+1) * (r+1+(n+1)).choose (2*(n+1)+1) -
        4 * (-4 : ℤ)^n * (r+1+n).choose (2*n+1) := by
      unfold F
      rw [show r+1+(n+1) = r+1+n+1 by omega, show r+(n+1) = r+1+n by omega,
        show 2*(n+1)+1 = 2*n+1+1+1 by omega, pow_succ]
      rw [Nat.choose_succ_succ' (r+1+n+1) (2*n+1+1),
        Nat.choose_succ_succ' (r+1+n) (2*n+1+1),
        Nat.choose_succ_succ' (r+1+n) (2*n+1)]
      push_cast
      ring
    linear_combination ih + h

lemma sumF (r p : ℕ) (hr : r < p) :
    (∑ i ∈ range p, F r i) = (-1 : ℤ)^r := by
  induction r with
  | zero =>
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hr)]
    · simp [F]
    · intro i hi hine
      unfold F
      rw [Nat.choose_eq_zero_of_lt (show 0+i+1 < 2*i+1 by omega),
        Nat.choose_eq_zero_of_lt (show 0+i < 2*i+1 by omega)]
      simp
  | succ r ih =>
    obtain _ | p := p
    · omega
    have h := adjacent r p
    rw [Nat.choose_eq_zero_of_lt (show r+1+p < 2*p+1 by omega), Nat.cast_zero, mul_zero,
      ih (by omega)] at h
    rw [pow_succ]
    linarith

lemma parameters (p : ℕ) (hp : p.Prime) (h : 3 < p) :
    ∃ (s : ℤ) (r t : ℕ), s^2 = 1 ∧
      3*s*(2*r+1 : ℤ) = 2+s*p ∧ 3*(-s)*(2*t+1 : ℤ) = 2+(-5*(s*p)) ∧
      r < p ∧ t < p ∧ (-1 : ℤ)^t = (-1 : ℤ)^r ∧
      s*(-1)^r = (if p % 12 = 1 ∨ p % 12 = 11 then 1 else -1 : ℤ) := by
  have h2 := hp.eq_two_or_odd
  have h3 : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq prime_three hp).mp hd
    omega
  have hres : p%12 = 1 ∨ p%12 = 5 ∨ p%12 = 7 ∨ p%12 = 11 := by omega
  rcases hres with hres | hres | hres | hres
  · refine ⟨1, 2*(p/12), 10*(p/12), ?_⟩
    norm_num [hres, pow_mul]
    omega
  · refine ⟨-1, 2*(p/12), 10*(p/12)+4, ?_⟩
    norm_num [hres, pow_add, pow_mul]
    omega
  · refine ⟨1, 2*(p/12)+1, 10*(p/12)+5, ?_⟩
    norm_num [hres, pow_add, pow_mul]
    omega
  · refine ⟨-1, 2*(p/12)+1, 10*(p/12)+9, ?_⟩
    norm_num [hres, pow_add, pow_mul]
    omega

lemma units (p : ℕ) (hp : p.Prime) (h : 3 < p) :
    (108 : ZMod p) ≠ 0 ∧ (8 : ZMod p) ≠ 0 := by
  have two : (2 : ZMod p) ≠ 0 := by
    have h2 : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp h2)
  have three : (3 : ZMod p) ≠ 0 := by
    have h3 : ¬p ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 3) hd; omega
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp h3)
  let _ : Fact p.Prime := ⟨hp⟩
  rw [show (108 : ZMod p) = 2^2*3^3 by norm_num, show (8 : ZMod p) = 2^3 by norm_num]
  exact ⟨mul_ne_zero (pow_ne_zero _ two) (pow_ne_zero _ three), pow_ne_zero _ two⟩

lemma weightedSum {p : ℕ} (hp : p.Prime) (h : 3 < p) (s : ℤ) (r t : ℕ) (hs : s^2 = 1)
    (hr : 3*s*(2*r+1 : ℤ) = 2+s*p) (ht : 3*(-s)*(2*t+1 : ℤ) = 2+(-5*(s*p)))
    (lr : r < p) (lt : t < p) (he : (-1 : ℤ)^t = (-1 : ℤ)^r) :
    4 * (∑ n ∈ range p, (B n : ZMod p) * ((108 : ZMod p)^n)⁻¹) =
      4 * ((s * (-1)^r : ℤ) : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hu := (units p hp h).1
  calc
    _ = ∑ n ∈ range p, (s : ZMod p) * (5 * (F r n : ZMod p) - F t n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [← mul_assoc, coefficient hp s r t hs hr ht n (mem_range.mp hn)]
      calc
        _ = ((s : ZMod p) * (5 * (F r n : ZMod p) - F t n)) *
            (108^n * ((108 : ZMod p)^n)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero n hu), mul_one]
    _ = (s : ZMod p) * (5 * ((∑ n ∈ range p, F r n : ℤ) : ZMod p) -
        ((∑ n ∈ range p, F t n : ℤ) : ZMod p)) := by
      rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, Int.cast_sum, Int.cast_sum]
    _ = _ := by
      rw [sumF r p lr, sumF t p lt, he, Int.cast_mul]
      ring

end SunSum

open SunSum

theorem OMA.solution : type_of% @OMA.S_oeis_a176898.main := by
  intro p hp h
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, r, t, hs, hr, ht, lr, lt, he, sign⟩ := parameters p hp h
  have total := weightedSum hp h s r t hs hr ht lr lt he
  rw [sign] at total
  have hi : 2 * (∑ n ∈ Ico 1 p, (a n : ZMod p) * ((108 : ZMod p)^n)⁻¹) =
      (∑ n ∈ range p, (B n : ZMod p) * ((108 : ZMod p)^n)⁻¹) - 1 := by
    calc
      _ = ∑ n ∈ Ico 1 p, (B n : ZMod p) * ((108 : ZMod p)^n)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro n hn
        have hn' : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
        rw [B, if_neg hn', Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      _ = _ := by
        rw [sum_Ico_eq_sub _ (by omega : 1 ≤ p)]
        simp [B]
  apply mul_left_cancel₀ (units p hp h).2
  split_ifs at total ⊢ <;> push_cast at total <;> linear_combination 4*hi + total
