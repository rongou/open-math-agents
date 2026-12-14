import OMAReductions.R_oeis_a066023_R2

namespace OMA.R_oeis_a066023_R2_H2_R1

/-!
The first subproblem is a local prime-power rigidity statement.

For a prime power dividing both seventh-power sums, either the
prime power is absorbed by the exceptional factor 7 * (n + 1),
or the second root is a power of the first root modulo that
prime power.

The second subproblem retains only the cases in which every
prime-power divisor satisfies a considerably smaller bound.
The bound is obtained by treating the seven possible powers
separately, using inverse powers for the last two cases.
-/

/-- Distinct congruent natural numbers are separated by at least
the modulus. -/
private theorem congruence_gap {q a b : ℕ}
    (hab : a < b)
    (h : (a : ZMod q) = (b : ZMod q)) :
    q + a ≤ b := by
  have hd : q ∣ b - a := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hab.le,
      h, sub_self]
  have hle := Nat.le_of_dvd (by omega : 0 < b - a) hd
  omega

/-- The seventh-power congruence expressed as a root of unity. -/
private theorem seventh_root {n q : ℕ}
    (hd : q ∣ n ^ 7 + 1) :
    (-(n : ZMod q)) ^ 7 = 1 := by
  have h : ((n ^ 7 + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  linear_combination -h

/-- A universal seventh root cannot give a large modulus in the
open interval from n to n cubed.

The fifth power gives two independent bounds: comparison with
n to the fifth power, and multiplication by n squared.
The sixth power is handled by multiplication by n. -/
private theorem universal_root_bound {n m q i : ℕ}
    (hn : 50 < n)
    (hnm : n < m)
    (hm : m < n ^ 3)
    (hd : q ∣ n ^ 7 + 1)
    (hi : i < 7)
    (hr : -(m : ZMod q) = (-(n : ZMod q)) ^ i) :
    q ≤ n ^ 4 + m ∨
      (q + m ≤ n ^ 5 ∧ q ≤ m * n ^ 2 + 1) := by
  have hnpos : 0 < n := by omega
  have h12 : n < n ^ 2 := by
    nlinarith
  have h23 : n ^ 2 < n ^ 3 := by
    calc
      n ^ 2 = n * n := by ring
      _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_right h12 hnpos
      _ = n ^ 3 := by ring
  have h34 : n ^ 3 < n ^ 4 := by
    calc
      n ^ 3 = n ^ 2 * n := by ring
      _ < n ^ 3 * n := Nat.mul_lt_mul_of_pos_right h23 hnpos
      _ = n ^ 4 := by ring
  have h45 : n ^ 4 < n ^ 5 := by
    calc
      n ^ 4 = n ^ 3 * n := by ring
      _ < n ^ 4 * n := Nat.mul_lt_mul_of_pos_right h34 hnpos
      _ = n ^ 5 := by ring
  have hseven := seventh_root hd
  interval_cases i
  · left
    have heq : ((0 : ℕ) : ZMod q) = ((m + 1 : ℕ) : ZMod q) := by
      push_cast
      linear_combination hr
    have hgap := congruence_gap (by omega : 0 < m + 1) heq
    omega
  · left
    have heq : (n : ZMod q) = (m : ZMod q) := by
      linear_combination hr
    have hgap := congruence_gap hnm heq
    omega
  · left
    have heq :
        ((0 : ℕ) : ZMod q) = ((m + n ^ 2 : ℕ) : ZMod q) := by
      push_cast
      linear_combination hr
    have hgap := congruence_gap (by omega : 0 < m + n ^ 2) heq
    omega
  · left
    have heq : (m : ZMod q) = ((n ^ 3 : ℕ) : ZMod q) := by
      push_cast
      linear_combination -hr
    have hgap := congruence_gap hm heq
    omega
  · left
    have heq :
        ((0 : ℕ) : ZMod q) = ((m + n ^ 4 : ℕ) : ZMod q) := by
      push_cast
      linear_combination hr
    have hgap := congruence_gap (by omega : 0 < m + n ^ 4) heq
    omega
  · right
    constructor
    · have heq : (m : ZMod q) = ((n ^ 5 : ℕ) : ZMod q) := by
        push_cast
        linear_combination -hr
      exact congruence_gap (by omega : m < n ^ 5) heq
    · have heq :
          ((0 : ℕ) : ZMod q) =
            ((m * n ^ 2 + 1 : ℕ) : ZMod q) := by
        push_cast
        linear_combination (n : ZMod q) ^ 2 * hr + hseven
      have hgap :=
        congruence_gap (by omega : 0 < m * n ^ 2 + 1) heq
      omega
  · left
    have heq :
        ((1 : ℕ) : ZMod q) = ((m * n : ℕ) : ZMod q) := by
      push_cast
      linear_combination (n : ZMod q) * hr - hseven
    have hmn : 1 < m * n := by
      nlinarith
    have hupper : m * n < n ^ 4 := by
      calc
        m * n < n ^ 3 * n := Nat.mul_lt_mul_of_pos_right hm hnpos
        _ = n ^ 4 := by ring
    have hgap := congruence_gap hmn heq
    omega

/-- The exceptional prime powers are already below the first
of the two bounds. -/
private theorem exceptional_bound {n m q : ℕ}
    (hn : 50 < n)
    (hd : q ∣ 7 * (n + 1)) :
    q ≤ n ^ 4 + m := by
  have hq := Nat.le_of_dvd (by positivity : 0 < 7 * (n + 1)) hd
  have hsmall : 7 * (n + 1) ≤ n ^ 2 := by
    nlinarith
  have hlarge : n ^ 2 ≤ n ^ 4 := by
    have hbase : 1 ≤ n ^ 2 := by
      nlinarith
    calc
      n ^ 2 = n ^ 2 * 1 := by ring
      _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ hbase
      _ = n ^ 4 := by ring
  omega


def H1 : Prop :=
  ∀ p e n m : ℕ, Nat.Prime p →
    p ^ e ∣ n ^ 7 + 1 →
    p ^ e ∣ m ^ 7 + 1 →
    p ^ e ∣ 7 * (n + 1) ∨
      ∃ i : ℕ, i < 7 ∧
        -(m : ZMod (p ^ e)) = (-(n : ZMod (p ^ e))) ^ i

def H2 : Prop :=
  ∀ n : ℕ, 50 < n →
    ∀ m : ℕ, n < m → m < n ^ 3 →
      (∀ p e : ℕ, Nat.Prime p → p ^ e ∣ n ^ 7 + 1 →
        p ^ e ≤ n ^ 4 + m ∨
          (p ^ e + m ≤ n ^ 5 ∧ p ^ e ≤ m * n ^ 2 + 1)) →
      ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1)


theorem main : H1 → H2 → OMA.R_oeis_a066023_R2.H2 := by
  intro hlocal hsmall n hn m hnm hm hdiv
  apply hsmall n hn m hnm hm
  · intro p e hp hd
    have hd' : p ^ e ∣ m ^ 7 + 1 := dvd_trans hd hdiv
    rcases hlocal p e n m hp hd hd' with hex | ⟨i, hi, hr⟩
    · exact Or.inl (exceptional_bound hn hex)
    · exact universal_root_bound hn hnm hm hd hi hr
  · exact hdiv

end OMA.R_oeis_a066023_R2_H2_R1
