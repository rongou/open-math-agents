import OMAStatements.S_mo_503909

/-!
For every `k`, the number `n = 2 * 10 ^ (k + 1)` works:

* `n = 2 * 10 ^ (k + 1)`, and `10 ^ (k + 1)` has digits `0` and `1` only;
* `n + 1 = 3 * (66…67)`, where `66…67 = 7 + 10 * s k` with `s k = 66…6` (`k` digits), whose digits
  are `6` and `7`;
* `n + 2 = 2 * (10 ^ (k + 1) + 1)`, and `10 ^ (k + 1) + 1` has digits `0` and `1` only.
-/

namespace MO503909

open OMA.S_mo_503909

/-- `s k = 66…6` with `k` digits. -/
def s : ℕ → ℕ
  | 0 => 0
  | k + 1 => 6 + 10 * s k

theorem three_mul_s (k : ℕ) : 3 * s k + 2 = 2 * 10 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show 3 * (6 + 10 * s k) + 2 = 2 * 10 ^ (k + 1)
    rw [pow_succ]
    omega

theorem digits_s (k : ℕ) : ∀ d ∈ Nat.digits 10 (s k), d = 6 := by
  induction k with
  | zero =>
    intro d hd
    simp [s] at hd
  | succ k ih =>
    intro d hd
    have h : Nat.digits 10 (s (k + 1)) = 6 :: Nat.digits 10 (s k) :=
      Nat.digits_add 10 (by norm_num) 6 (s k) (by norm_num) (Or.inl (by norm_num))
    rw [h, List.mem_cons] at hd
    rcases hd with rfl | hd
    · rfl
    · exact ih d hd

theorem digits_pow (k : ℕ) : ∀ d ∈ Nat.digits 10 (10 ^ k), d = 0 ∨ d = 1 := by
  intro d hd
  have h : Nat.digits 10 (10 ^ k * 1) = List.replicate k 0 ++ Nat.digits 10 1 :=
    Nat.digits_base_pow_mul (by norm_num) (by norm_num)
  rw [mul_one] at h
  rw [h, List.mem_append] at hd
  rcases hd with hd | hd
  · exact Or.inl (List.eq_of_mem_replicate hd)
  · right
    simpa using hd

theorem digits_pow_add_one (k : ℕ) :
    ∀ d ∈ Nat.digits 10 (10 ^ (k + 1) + 1), d = 0 ∨ d = 1 := by
  intro d hd
  have e : 10 ^ (k + 1) + 1 = 1 + 10 * 10 ^ k := by rw [pow_succ]; ring
  have h : Nat.digits 10 (1 + 10 * 10 ^ k) = 1 :: Nat.digits 10 (10 ^ k) :=
    Nat.digits_add 10 (by norm_num) 1 (10 ^ k) (by norm_num) (Or.inl (by norm_num))
  rw [e, h, List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact Or.inr rfl
  · exact digits_pow k d hd

theorem digits_seven (k : ℕ) : ∀ d ∈ Nat.digits 10 (7 + 10 * s k), d = 6 ∨ d = 7 := by
  intro d hd
  have h : Nat.digits 10 (7 + 10 * s k) = 7 :: Nat.digits 10 (s k) :=
    Nat.digits_add 10 (by norm_num) 7 (s k) (by norm_num) (Or.inl (by norm_num))
  rw [h, List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact Or.inr rfl
  · exact Or.inl (digits_s k d hd)

theorem digits_two : Nat.digits 10 2 = [2] := by norm_num

theorem digits_three : Nat.digits 10 3 = [3] := by norm_num

theorem cute_first (k : ℕ) : Cute (2 * 10 ^ (k + 1)) := by
  refine ⟨2, 10 ^ (k + 1), by norm_num, Nat.one_lt_pow (by omega) (by norm_num), rfl, ?_⟩
  intro d hd hd'
  rw [digits_two, List.mem_singleton] at hd
  rcases digits_pow (k + 1) d hd' with h | h <;> omega

theorem cute_second (k : ℕ) : Cute (2 * 10 ^ (k + 1) + 1) := by
  have h3 := three_mul_s k
  refine ⟨3, 7 + 10 * s k, by norm_num, by omega, ?_, ?_⟩
  · rw [pow_succ]
    omega
  · intro d hd hd'
    rw [digits_three, List.mem_singleton] at hd
    rcases digits_seven k d hd' with h | h <;> omega

theorem cute_third (k : ℕ) : Cute (2 * 10 ^ (k + 1) + 2) := by
  have hpos : 0 < 10 ^ (k + 1) := by positivity
  refine ⟨2, 10 ^ (k + 1) + 1, by norm_num, by omega, by ring, ?_⟩
  intro d hd hd'
  rw [digits_two, List.mem_singleton] at hd
  rcases digits_pow_add_one k d hd' with h | h <;> omega

end MO503909

theorem OMA.solution : type_of% @OMA.S_mo_503909.main := by
  intro N
  refine ⟨2 * 10 ^ (N + 1), ?_, MO503909.cute_first N, MO503909.cute_second N,
    MO503909.cute_third N⟩
  have h : N + 1 < 10 ^ (N + 1) := Nat.lt_pow_self (by norm_num)
  omega
