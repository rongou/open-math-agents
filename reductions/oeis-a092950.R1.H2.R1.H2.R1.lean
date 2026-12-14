import OMAReductions.R_oeis_a092950_R1_H2_R1
import Mathlib

/-! Kernel-checked odd-prime sieve and coverage through 2^20. -/

namespace OMA.A092950PrimeBitmap

/-- Balanced bitwise union over `[a, a + 2^k)`. -/
private def combine (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => f a
  | k+1 => combine f a k ||| combine f (a+2^k) k

private theorem combine_bit (f : ℕ → ℕ) (a k j : ℕ) :
    (combine f a k).testBit j = true ↔
      ∃ i, a ≤ i ∧ i < a+2^k ∧ (f i).testBit j = true := by
  induction k generalizing a with
  | zero =>
    simp only [combine, pow_zero]
    constructor
    · exact fun h => ⟨a, le_rfl, by omega, h⟩
    · rintro ⟨i, h₁, h₂, h⟩
      rwa [show a = i by omega]
  | succ k ih =>
    rw [combine, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨i, h₁, h₂, h⟩ | ⟨i, h₁, h₂, h⟩) <;> exact ⟨i, by omega, by omega, h⟩
    · rintro ⟨i, h₁, h₂, h⟩
      by_cases hi : i < a+2^k
      · exact Or.inl ⟨i, h₁, hi, h⟩
      · exact Or.inr ⟨i, by omega, by omega, h⟩

/-- Mark the first `2^k` nonnegative multiples of `d`. -/
private def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let m := multiples d k
    m ||| (m <<< (d*2^k))

private theorem multiples_bit (d k t : ℕ) (ht : t < 2^k) :
    (multiples d k).testBit (d*t) = true := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by simpa using (Nat.lt_one_iff.mp (by simpa using ht) : t = 0)
    subst t
    simp [multiples]
  | succ k ih =>
    change ((multiples d k ||| (multiples d k <<< (d*2^k))).testBit (d*t)) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true]
    by_cases h : t < 2^k
    · exact Or.inl (ih t h)
    · have hle : 2^k ≤ t := by omega
      have hh : t-2^k < 2^k := by rw [pow_succ] at ht; omega
      exact Or.inr ⟨decide_eq_true (Nat.mul_le_mul_left d hle),
        by rw [← Nat.mul_sub_left_distrib]; exact ih _ hh⟩

private def width : ℕ := 1130000

/-- Bit `r` marks `2*r+1` as unavailable: either it is one, or an odd
multiple of `2*i+1` at least as large as that divisor's square. -/
private def marks (i : ℕ) : ℕ :=
  if i = 0 then 1
  else
    let d := 2*i+1
    let lo := d^2/2
    if lo < width then multiples d (Nat.log 2 (width/d)+1) <<< lo else 0

private def marked : ℕ := combine marks 0 10

private theorem composite_marked {r : ℕ} (hr : r < width) (hp : ¬ (2*r+1).Prime) :
    marked.testBit r = true := by
  by_cases hz : r = 0
  · subst r
    exact (combine_bit marks 0 10 0).mpr ⟨0, le_rfl, by decide, by decide⟩
  let d := (2*r+1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdd : d ∣ 2*r+1 := Nat.minFac_dvd _
  have hdOdd : Odd d := (show Odd (2*r+1) from ⟨r, by omega⟩).of_dvd_nat hdd
  obtain ⟨i, hi⟩ := hdOdd
  have hi' : d = 2*i+1 := by omega
  have hdi : i ≠ 0 := by have := hd.two_le; omega
  have hdpos : 0 < d := hd.pos
  have hsq : d^2 ≤ 2*r+1 := Nat.minFac_sq_le_self (by omega) hp
  have hid : i < 2^10 := by
    norm_num
    by_contra! h
    have hh : 2049 ≤ d := by omega
    have hh := Nat.pow_le_pow_left hh 2
    have hwidth : width = 1130000 := rfl
    norm_num at hh
    omega
  obtain ⟨q,hq⟩ := hdd
  have hdq : d ≤ q := by
    by_contra! h
    have hb := Nat.mul_lt_mul_of_pos_left h hdpos
    rw [← hq, ← pow_two] at hb
    omega
  have hqo : Odd q := (show Odd (2*r+1) from ⟨r, by omega⟩).of_dvd_nat
    ⟨d, by rw [hq, mul_comm]⟩
  obtain ⟨j,hj⟩ := hqo
  let t := j-i
  have hq' : q = d+2*t := by dsimp only [t]; omega
  have he : 2*r+1 = d^2 + 2*(d*t) := by rw [hq,hq']; ring
  have hOddSq : Odd (d^2) := (show Odd d from ⟨i,hi⟩).pow
  have hmod := Nat.odd_iff.mp hOddSq
  have index : r = d^2/2+d*t := by omega
  have hlo : d^2/2 < width := by omega
  have hmul : d*t ≤ width := by omega
  have ht : t < 2^(Nat.log 2 (width/d)+1) :=
    ((Nat.le_div_iff_mul_le hdpos).mpr (by rwa [mul_comm])).trans_lt
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  apply (combine_bit marks 0 10 r).mpr
  refine ⟨i, by omega, by simpa using hid, ?_⟩
  unfold marks
  rw [if_neg hdi]
  change ((if (2*i+1)^2/2 < width then
      multiples (2*i+1) (Nat.log 2 (width/(2*i+1))+1) <<< ((2*i+1)^2/2)
      else 0).testBit r = true)
  rw [← hi', if_pos hlo, Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by
    rw [show r-d^2/2 = d*t by omega]
    exact multiples_bit d _ _ ht⟩

private def primeBits : ℕ := marked ^^^ (2^width-1)

private theorem not_both_bits {m w r : ℕ} (hr : r < w)
    (h : (m ^^^ (2^w-1)).testBit r = true) (hc : m.testBit r = true) : False := by
  simp only [Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at h
  simp [hc, hr] at h

private theorem prime_of_bit {r : ℕ} (hr : r < width) (h : primeBits.testBit r = true) :
    (2*r+1).Prime := by
  by_contra hn
  exact not_both_bits (m := marked) (w := width) hr h (composite_marked hr hn)

/-- Translating the odd-prime bitmap by `2*l*(l+1)` tests the candidate
`2*n+(2*l+1)^2` for starting values `n`. -/
private def shifts (m : ℕ) : ℕ :=
  combine (fun l => if l < 200 then m >>> (2*l*(l+1)) else 0) 0 8

private def wanted : ℕ := (2^1048577-1) ^^^ (2^451-1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem coverage : shifts primeBits &&& wanted = wanted := by
  decide +kernel

theorem finite_prime {n : ℕ} (hn : 450 < n) (hu : n ≤ 1048576) :
    ∃ l < 200, (2*n+(2*l+1)^2).Prime := by
  have hw : wanted.testBit n = true := by
    rw [wanted, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show n < 1048577 by omega, show ¬ n < 451 by omega]
  have hb := congrArg (fun x => Nat.testBit x n) coverage
  rw [Nat.testBit_and, hw, Bool.and_true] at hb
  obtain ⟨l, _, _, h⟩ := (combine_bit _ 0 8 n).mp hb
  by_cases hl : l < 200
  · rw [if_pos hl, Nat.testBit_shiftRight] at h
    have hmul : l*(l+1) ≤ 199*200 :=
      Nat.mul_le_mul (by omega) (by omega)
    have hbd : 2*l*(l+1)+n < width := by
      have w : width = 1130000 := rfl
      rw [mul_assoc]
      omega
    have hp := prime_of_bit hbd h
    refine ⟨l, hl, ?_⟩
    convert hp using 1; ring
  · simp [hl] at h

end OMA.A092950PrimeBitmap

-- Credit: @damred
namespace OMA.R_oeis_a092950_R1_H2_R1_H2_R1

open OMA.S_oeis_a092950

/-- The remaining even starting values above the certified cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 1048576 < n → Even n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

/-- The remaining odd starting values above the certified cutoff. -/
def H2 : Prop :=
  ∀ n : ℕ, 1048576 < n → Odd n →
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j)

/-- All 1,048,126 starting values in the finite band have a prime at an
odd time index of the form `4*l+1`, with `l < 200`. -/
theorem finite_segment (n : ℕ) (hn : 450 < n) (hu : n ≤ 1048576) :
    ∃ j : ℕ, j ≤ 2*(n-1) ∧ Nat.Prime (seqVal n j) := by
  obtain ⟨l, hl, hp⟩ := OMA.A092950PrimeBitmap.finite_prime hn hu
  refine ⟨4*l+1, by omega, ?_⟩
  have eq : seqVal n (4*l+1) = 2*n+(2*l+1)^2 := by
    unfold seqVal
    simp only [show (4*l+1)/2 = 2*l by omega, show ¬ (4*l+1)%2 = 0 by omega, if_false]
    ring
  exact eq ▸ hp

theorem main : H1 → H2 → OMA.R_oeis_a092950_R1_H2_R1.H2 := by
  intro hev hod n hn _
  by_cases hu : n ≤ 1048576
  · exact finite_segment n hn hu
  · rcases Nat.even_or_odd n with h | h
    · exact hev n (by omega) h
    · exact hod n (by omega) h

end OMA.R_oeis_a092950_R1_H2_R1_H2_R1
