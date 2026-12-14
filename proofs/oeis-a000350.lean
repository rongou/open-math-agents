import OMAStatements.S_oeis_a000350
import Mathlib

open Nat List Function
namespace OMA.Helpers

/-- The shift by 3 * 2^k differs from the identity by a multiple of 2^(k+1).
Doubling the shift squares the corresponding linear map on consecutive Fibonacci numbers. -/
private lemma shift_coefficients (k : ℕ) : ∃ a b : ℕ, ∀ n : ℕ,
    fib (n + 3 * 2^k) = fib n + 2^(k+1) * (a * fib n + b * fib (n+1)) := by
  induction k with
  | zero =>
    refine ⟨0, 1, fun n => ?_⟩
    simp only [pow_zero, mul_one, zero_mul, one_mul, zero_add, pow_one]
    rw [show n + 3 = (n+1)+2 by omega, fib_add_two, fib_add_two]
    ring
  | succ k ih =>
    obtain ⟨a, b, shift⟩ := ih
    refine ⟨a + 2^k * (a^2 + b^2), b + 2^k * (2*a*b + b^2), fun n => ?_⟩
    rw [show n + 3*2^(k+1) = (n + 3*2^k) + 3*2^k by ring,
      shift (n + 3*2^k), shift n, show n + 3*2^k + 1 = (n+1) + 3*2^k by omega,
      shift (n+1), fib_add_two]
    ring

private lemma fib_remainder (k n : ℕ) :
    fib (n % (3 * 2^k)) ≡ fib n [MOD 2^(k+1)] := by
  obtain ⟨a, b, h⟩ := shift_coefficients k
  have period : Periodic (fun i => fib i % 2^(k+1)) (3 * 2^k) := by
    intro i
    simp only [h i, add_mul_mod_self_left]
  exact period.map_mod_nat n

/-- Within the residue class of an integer fixed point, its residue is the unique
fixed point modulo each successive power of two. -/
theorem lift_fixed (n r : ℕ) (h3 : n ≡ r [MOD 3]) (hr : fib r = r) (k : ℕ)
    (hn : fib n ≡ n [MOD 2^k]) : n ≡ r [MOD 2^k] := by
  induction k with
  | zero => simpa using (modEq_one : n ≡ r [MOD 1])
  | succ k ih =>
    have hk := ih (hn.of_dvd (pow_dvd_pow 2 (le_succ k)))
    have same := (modEq_and_modEq_iff_modEq_mul
      ((show Coprime 3 2 by decide).pow_right k)).mp ⟨h3, hk⟩
    calc
      n ≡ fib n [MOD 2^(k+1)] := hn.symm
      _ ≡ fib (n % (3 * 2^k)) [MOD 2^(k+1)] := (fib_remainder k n).symm
      _ = fib (r % (3 * 2^k)) := congrArg fib same
      _ ≡ fib r [MOD 2^(k+1)] := fib_remainder k r
      _ = r := hr

end OMA.Helpers

open OMA.S_oeis_a000350 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000350.main := by
  intro m hm
  constructor
  · rintro ⟨front, hfront⟩
    have hd : digits 2 (fib m) = digits 2 m ++ front.reverse := by
      have := congrArg reverse hfront
      simpa using this
    have hval : fib m = m + 2 ^ (digits 2 m).length * ofDigits 2 front.reverse := by
      have := congrArg (ofDigits 2) hd
      rw [ofDigits_digits, ofDigits_append, ofDigits_digits] at this
      exact this
    have hlt : m < 2 ^ (digits 2 m).length := lt_base_pow_length_digits (by norm_num)
    let B := 2 ^ (digits 2 m).length
    change m < B at hlt
    have fixed : fib m ≡ m [MOD B] := by
      change fib m % B = m % B
      rw [hval]
      exact add_mul_mod_self_left _ _ _
    have classify (r : ℕ) (hr : fib r = r) (h3 : m ≡ r [MOD 3]) (hbound : r < B) : m = r := by
      have h := OMA.Helpers.lift_fixed m r h3 hr _ fixed
      change m % B = r % B at h
      simpa only [mod_eq_of_lt hlt, mod_eq_of_lt hbound] using h
    by_cases hsmall : m < 6
    · have table : ∀ i : Fin 6, 0 < i.val →
          fib i.val ≡ i.val [MOD 2^(digits 2 i.val).length] →
          i.val = 1 ∨ i.val = 5 := by decide +kernel
      exact table ⟨m, hsmall⟩ hm fixed
    have hmod := mod_lt m (by decide : 0 < 3)
    interval_cases h : m % 3
    · have := classify 0 rfl (by exact h) (by omega)
      omega
    · exact Or.inl (classify 1 rfl (by exact h) (by omega))
    · exact Or.inr (classify 5 (by decide) (by exact h) (by omega))
  · rintro (rfl | rfl) <;> exact ⟨[], by decide +kernel⟩
