import OMAStatements.S_mo_460644
import Mathlib

open OMA.S_mo_460644

theorem zw_cons (c : ℕ) (L : List ℕ) :
    (List.zipWith (· * ·) (c :: L) L).sum = c * L.headD 0 + (List.zipWith (· * ·) L L.tail).sum := by
  cases L <;> simp [List.zipWith]

theorem OMA.solution : type_of% @OMA.S_mo_460644.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [WS, a]
  have h0 : Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n :=
    Nat.digits_base_mul (by decide) hn
  have h1 : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    simpa [Nat.add_comm] using Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl one_ne_zero)
  have hd : (Nat.digits 2 n).headD 0 = n % 2 := by
    rw [Nat.digits_def' (by norm_num) hn]; rfl
  refine ⟨?_, ?_⟩
  · simp [WS, a, h0, zw_cons]
  · simp only [WS, a, h1, List.tail_cons, zw_cons, one_mul, hd, pow_add]
    rw [← neg_one_pow_eq_pow_mod_two]
