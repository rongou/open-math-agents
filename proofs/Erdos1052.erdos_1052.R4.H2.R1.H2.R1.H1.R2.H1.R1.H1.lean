-- Credit: @MBimrose
import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H1_R1

/-!
Step Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1.R2.H1.R1.H1: hypothesis H1 of
reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1.R2.H1.R1.
Credit: original proof written for this repository (2026-12-13).  No proof text, tactic
block or lemma list was taken from any other file; the only imported facts are Mathlib's
Euler-totient estimates and the merged cyclotomic evaluation bound
`Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval`.
H1 := ∀ q n p : ℕ, 3 ≤ q → 2 ≤ n → p.Prime → p ∣ n →
        p < ((cyclotomic n ℤ).eval (q : ℤ)).natAbs

Plan.  Two elementary facts, both proved below, combine with the merged bound
`Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval`, which gives
`(q - 1) ^ φ(n) < |Φ_n(q)|` for `1 < n` and `q ≠ 1`.

  * `totient_ge_of_dvd` : a prime `p ∣ n` already forces `p - 1 ≤ φ(n)`.  This is why the
    cyclotomic value does not merely exceed `q - 1` but every prime dividing the index: the
    Euler supermultiplicativity `φ(p) φ(n / p) ≤ φ(n)` together with `φ(p) = p - 1` and
    `φ(n / p) ≥ 1`.
  * `succ_le_two_pow`  : `k + 1 ≤ 2 ^ k`, so any prime is at most `2 ^ (p - 1)`.

Then, with `q ≥ 3`, so that `2 ≤ q - 1`,
  p ≤ 2 ^ (p - 1) ≤ 2 ^ φ(n) ≤ (q - 1) ^ φ(n) < |Φ_n(q)| .
-/

open Polynomial

namespace CyclotomicPrimeLt

/-- `k + 1 ≤ 2 ^ k`: the exponential dominates the successor map. -/
private lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      norm_num
    · have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      rw [pow_succ]
      omega

/-- A prime dividing `n` forces `p - 1 ≤ φ(n)`: Euler supermultiplicativity at the split
`n = p * (n / p)` together with `φ p = p - 1` and `φ (n / p) ≥ 1`. -/
private lemma totient_ge_of_dvd {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n) :
    p - 1 ≤ n.totient := by
  have hp_pos : 0 < p := hp.pos
  have hle : p ≤ n := Nat.le_of_dvd hn hpn
  have hdiv_pos : 0 < n / p := Nat.div_pos hle hp_pos
  have htot_one : 1 ≤ (n / p).totient := Nat.totient_pos.mpr hdiv_pos
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
  have hsuper := Nat.totient_super_multiplicative p (n / p)
  rw [hmul] at hsuper
  have hptot : p.totient = p - 1 := Nat.totient_prime hp
  calc p - 1 = p.totient * 1 := by rw [hptot, mul_one]
    _ ≤ p.totient * (n / p).totient := Nat.mul_le_mul_left _ htot_one
    _ ≤ n.totient := hsuper

/-- The announced statement: every prime dividing the index of a cyclotomic polynomial is
smaller than the cyclotomic value at any `q ≥ 3`. -/
theorem prime_dvd_index_lt_natAbs_cyclotomic_eval {q n p : ℕ} (hq : 3 ≤ q) (hn : 2 ≤ n)
    (hp : p.Prime) (hpn : p ∣ n) :
    p < ((cyclotomic n ℤ).eval (q : ℤ)).natAbs := by
  have hφ : p - 1 ≤ n.totient := totient_ge_of_dvd hp (by omega) hpn
  have hbound :=
    Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n := n) (q := q) (by omega) (by omega)
  have hq2 : 2 ≤ q - 1 := by omega
  have hp_le : p ≤ 2 ^ (p - 1) := by
    have := succ_le_two_pow (p - 1)
    omega
  have hmono₁ : 2 ^ (p - 1) ≤ 2 ^ n.totient := Nat.pow_le_pow_right (by norm_num : 0 < 2) hφ
  have hmono₂ : 2 ^ n.totient ≤ (q - 1) ^ n.totient := Nat.pow_le_pow_left hq2 _
  exact lt_of_le_of_lt (hp_le.trans (hmono₁.trans hmono₂)) hbound

end CyclotomicPrimeLt

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2_H1_R1.H1 :=
  fun q n p hq hn hp hpn =>
    CyclotomicPrimeLt.prime_dvd_index_lt_natAbs_cyclotomic_eval hq hn hp hpn
