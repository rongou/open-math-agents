import OMAStatements.S_oeis_a266491

/-! For the multiplier sequence 1,1,2,2, its translate by two is its
complement to three. Every positive difference row of that multiplier is
therefore antiperiodic, and two differences multiply by -2 and shift by one.
Use the discrete product rule to recover the rows of n times the multiplier.
Credit: @caa1982. -/

namespace A266491Proof
open OMA.S_oeis_a266491

def s (n : ℕ) : ℤ := if n % 4 < 2 then 1 else 2

def d : ℕ → ℕ → ℤ
  | 0, n => s n
  | i + 1, n => d i (n + 1) - d i n

lemma t (n : ℕ) : s (n + 2) + s n = 3 := by
  unfold s
  split_ifs <;> omega

lemma a (i n : ℕ) : d (i + 1) (n + 2) = -d (i + 1) n := by
  induction i generalizing n with
  | zero =>
    simp only [d]
    linarith only [t n, t (n + 1)]
  | succ i ih =>
    change d (i + 1) (n + 1 + 2) - d (i + 1) (n + 2) =
      -(d (i + 1) (n + 1) - d (i + 1) n)
    rw [ih, ih]
    ring

lemma u (i n : ℕ) : d (i + 3) n = -2 * d (i + 1) (n + 1) := by
  show d (i + 1) (n + 2) - d (i + 1) (n + 1) - (d (i + 1) (n + 1) - d (i + 1) n) = _
  rw [a]
  ring

lemma P (b j n : ℕ) : d (2 * j + (b + 1)) n = (-2 : ℤ) ^ j * d (b + 1) (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + (b + 1) = (2 * j + b) + 3 by ring, u,
      show 2 * j + b + 1 = 2 * j + (b + 1) by ring, ih, pow_succ,
      show n + 1 + j = n + (j + 1) by ring]
    ring

lemma q (i n : ℕ) :
    row (i + 1) n = (n : ℤ) * d (i + 1) n + ((i : ℤ) + 1) * d i (n + 1) := by
  induction i generalizing n with
  | zero =>
    change ((n : ℤ) + 1) * s (n + 1) - (n : ℤ) * s n =
      (n : ℤ) * (s (n + 1) - s n) + (0 + 1) * s (n + 1)
    ring
  | succ i ih =>
    show row (i + 1) (n + 1) - row (i + 1) n = _
    rw [ih, ih]
    simp only [d]
    push_cast
    ring

lemma R (b j n : ℕ) :
    row (2 * j + b + 2) n = (-2 : ℤ) ^ j * ((n : ℤ) * d (b + 2) (n + j) +
      (↑(2 * j + b + 2) : ℤ) * d (b + 1) (n + 1 + j)) := by
  rw [show 2 * j + b + 2 = (2 * j + b + 1) + 1 by ring, q,
    show (2 * j + b + 1) + 1 = 2 * j + (b + 1 + 1) by ring, P (b + 1),
    show 2 * j + b + 1 = 2 * j + (b + 1) by ring, P b]
  push_cast
  ring

lemma sp (j : ℕ) : (-2 : ℤ) ^ j = 2 ^ j * (-1) ^ j := by simp [← mul_pow]

lemma ap {b : ℕ} (hb : b < 2) (n : ℕ) :
    (d (b + 1) n).natAbs = if b = 0 then (if n % 2 = 0 then 0 else 1) else 1 := by
  interval_cases b <;> simp only [d, s] <;> split_ifs <;> norm_num <;> omega

lemma x (j b : ℕ) (a : ℤ) : (((-1 : ℤ) ^ j) * ((b : ℤ) * a)).natAbs = b * a.natAbs := by
  simp [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

lemma f {i : ℕ} (h : 2 ≤ i) : ∃ j b, b < 2 ∧ i = 2 * j + b + 2 :=
  ⟨i / 2 - 1, i % 2, by omega, by omega⟩

lemma g (i n : ℕ) : scale i ∣ row i n ∧
    (row i 0 / scale i).natAbs = if i % 4 = 0 then 0 else i := by
  by_cases h : 2 ≤ i
  · obtain ⟨j, b, hb, rfl⟩ := f h
    refine ⟨?_, ?_⟩
    · rw [R, scale, show (2 * j + b + 2) / 2 - 1 = j by omega, sp, mul_assoc]
      exact dvd_mul_right _ _
    · rw [R, scale, show (2 * j + b + 2) / 2 - 1 = j by omega, sp, mul_assoc,
        Int.mul_ediv_cancel_left _ (by positivity)]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [x, ap hb]
      split_ifs <;> omega
  · interval_cases i <;> norm_num [row, scale, base]

lemma divides_row (i n : ℕ) : scale i ∣ row i n := (g i n).1

lemma first_column (i : ℕ) :
    (row i 0 / scale i).natAbs = if i % 4 = 0 then 0 else i := (g i 0).2

end A266491Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a266491.main :=
  ⟨A266491Proof.divides_row, A266491Proof.first_column⟩
