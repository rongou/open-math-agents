import OMAReductions.R_oeis_a204844_R1_H2_R1

-- Step oeis-a204844.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a204844.R1.H2.R1
-- Credit: @timlantin
-- Written with Claude Code (AI-assisted).
-- Finite check. Every number p with 999331 < p < 10 ^ 6 (prime or not) has a digit rotation r
-- with a divisor d, 1 < d ≤ 100, d < r. The six digits are written out explicitly, and
-- `decide +kernel` checks all 668 numbers. Primality of p is never used.

namespace OMA.A204844H2R1H1

/-- The little-endian decimal digits of a six-digit number. -/
def digs (p : ℕ) : List ℕ :=
  [p % 10, p / 10 % 10, p / 10 / 10 % 10, p / 10 / 10 / 10 % 10,
    p / 10 / 10 / 10 / 10 % 10, p / 10 / 10 / 10 / 10 / 10 % 10]

lemma digits_eq (p : ℕ) (h1 : 100000 ≤ p) (h2 : p < 1000000) :
    Nat.digits 10 p = digs p := by
  have h0 : p / 10 / 10 / 10 / 10 / 10 / 10 = 0 := by omega
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
    Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
    Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega), h0,
    Nat.digits_zero]
  rfl

/-- Some rotation of `l` has a divisor `d` with `2 ≤ d ≤ 100` and `d` below the rotation. -/
def good (l : List ℕ) : Bool :=
  (List.range 6).any fun i =>
    let r := Nat.ofDigits 10 (l.rotate i)
    (List.range' 2 99).any fun d => decide (d < r) && r % d == 0

def checkAll : Bool := (List.range 668).all fun k => good (digs (999332 + k))

theorem checkAll_ok : checkAll = true := by decide +kernel

end OMA.A204844H2R1H1

open OMA.A204844H2R1H1 in
theorem OMA.solution : OMA.R_oeis_a204844_R1_H2_R1.H1 := by
  intro p hlo hhi _
  have hall := List.all_eq_true.mp checkAll_ok (p - 999332)
    (List.mem_range.mpr (by omega))
  rw [show 999332 + (p - 999332) = p by omega] at hall
  have hd := digits_eq p (by omega) hhi
  simp only [good, List.any_eq_true, List.mem_range, List.mem_range', Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hall
  obtain ⟨i, hi, d, ⟨k, hk, rfl⟩, hlt, hmod⟩ := hall
  refine ⟨i, by rw [hd]; simpa [digs] using hi, ?_⟩
  rw [hd]
  exact ⟨2 + 1 * k, by omega, by omega, hlt, Nat.dvd_of_mod_eq_zero hmod⟩
