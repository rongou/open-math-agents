import OMAStatements.S_oeis_a035337

-- Problem: A035337: Third column of Wythoff array.
-- Upstream: formal-conjectures statements/oeis-a035337.lean:0 (declaration OMA.S_oeis_a035337.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write A = floor(n phi). Since phi^2 = phi + 1, floor(n phi^2) = A + n and
floor(A phi^2) = floor(A phi) + A. The k fact is floor(A phi) = A + n - 1: from
n phi - 1 < A < n phi (strict because phi is irrational) and phi (phi - 1) = 1 we get
n - 1 < A (phi - 1) < n. Both sides of Layman's b then equal 3 A + 2 n - 2. -/

open Real OMA.S_oeis_a035337

theorem k (n : ℕ) (c : 1 ≤ n) :
    ⌊((⌊(n : ℝ) * goldenRatio⌋ : ℤ) : ℝ) * goldenRatio⌋ = ⌊(n : ℝ) * goldenRatio⌋ + (n : ℤ) - 1 := by
  set A : ℤ := ⌊(n : ℝ) * goldenRatio⌋ with d
  have e : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have f : (1 : ℝ) < goldenRatio := one_lt_goldenRatio
  have g : (A : ℝ) ≤ (n : ℝ) * goldenRatio := Int.floor_le _
  have i : (n : ℝ) * goldenRatio < (A : ℝ) + 1 := Int.lt_floor_add_one _
  have l : Irrational ((n : ℝ) * goldenRatio) :=
    goldenRatio_irrational.natCast_mul (by omega)
  have m : (n : ℝ) * goldenRatio ≠ (A : ℝ) := l.ne_int A
  have j : (A : ℝ) < (n : ℝ) * goldenRatio := lt_of_le_of_ne g (Ne.symm m)
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · nlinarith
  · nlinarith

theorem b (n : ℕ) (c : 1 ≤ n) : a n = 3 * AA n - (n : ℤ) + 1 := by
  have e : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have o := k n c
  unfold a col1 col2 AA
  have p : (n : ℝ) * goldenRatio ^ 2 = (n : ℝ) * goldenRatio + (n : ℝ) := by grind
  have q : ((⌊(n : ℝ) * goldenRatio⌋ : ℤ) : ℝ) * goldenRatio ^ 2 =
      ((⌊(n : ℝ) * goldenRatio⌋ : ℤ) : ℝ) * goldenRatio + ((⌊(n : ℝ) * goldenRatio⌋ : ℤ) : ℝ) := by
    rw [e]
    ring
  rw [p, q, Int.floor_add_natCast, Int.floor_add_intCast, o]
  ring


theorem OMA.solution : type_of% @OMA.S_oeis_a035337.main :=
  b

