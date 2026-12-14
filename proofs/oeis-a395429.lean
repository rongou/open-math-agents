import OMAStatements.S_oeis_a395429
import Mathlib

open OMA.S_oeis_a395429

private theorem digit_bounds (x : ℕ) :
    leading x * 10 ^ Nat.log 10 x ≤ x ∧
      x < (leading x + 1) * 10 ^ Nat.log 10 x := by
  unfold leading
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)⟩

private theorem digit_lt_ten (x : ℕ) : leading x < 10 := by
  unfold leading
  apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
  simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) x

/-- The normalized values of two positive integers with the same leading digit differ by a factor less than two. -/
private theorem same_digit_bound {x y : ℕ} (hy : 0 < y)
    (h : leading x = leading y) : x * 10 ^ Nat.log 10 y < 2 * y * 10 ^ Nat.log 10 x := by
  let A := 10 ^ Nat.log 10 x
  let B := 10 ^ Nat.log 10 y
  have hd : 1 ≤ leading y :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using Nat.pow_log_le_self 10 hy.ne')
  have hy₀ : (leading y + 1) * B ≤ 2 * y := by
    have := Nat.mul_le_mul_right B (show leading y + 1 ≤ 2 * leading y by omega)
    have := (digit_bounds y).1
    dsimp [B] at *
    nlinarith
  have hx₀ : x < (leading y + 1) * A := by simpa only [A, h] using (digit_bounds x).2
  have := Nat.mul_lt_mul_of_pos_right hx₀ (show 0 < B by dsimp [B]; positivity)
  have := Nat.mul_le_mul_right A hy₀
  change x * B < 2 * y * A
  nlinarith

/-- Multiplying by a number whose first digit is 3 forces a different first digit. -/
private theorem third_digit_changes {b c : ℕ} (hb : 0 < b) (hc : leading c = 3) :
    leading (b * c) ≠ leading b := by
  intro h
  let A := 10 ^ Nat.log 10 (b * c)
  let B := 10 ^ Nat.log 10 b
  let C := 10 ^ Nat.log 10 c
  have hl : 3 * C ≤ c := by simpa only [C, hc] using (digit_bounds c).1
  have hu : c < 4 * C := by simpa only [C, hc] using (digit_bounds c).2
  have hcp := (show 0 < 3 * C by positivity).trans_le hl
  have hlo : c * B < 2 * A := (Nat.mul_lt_mul_left hb).1 (by
    simpa only [A, B, mul_assoc, mul_comm, mul_left_comm] using same_digit_bound hb h)
  have hhi : A < 2 * (c * B) := (Nat.mul_lt_mul_left hb).1 (by
    simpa only [A, B, mul_assoc, mul_comm, mul_left_comm] using
      same_digit_bound (Nat.mul_pos hb hcp) h.symm)
  have hB : 0 < B := by positivity
  have := Nat.mul_le_mul_right B hl
  have := Nat.mul_lt_mul_of_pos_right hu hB
  let e := Nat.log 10 b + Nat.log 10 c
  have he : 10 ^ e = B * C := by simp [e, B, C, pow_add]
  have hs : Nat.log 10 A = e := Nat.log_eq_of_pow_le_of_lt_pow
    (by rw [he]; nlinarith) (by rw [pow_succ, he]; nlinarith)
  have heq : A = B * C := by
    rw [← he, ← hs]
    simp [A, Nat.log_pow (by decide : 1 < 10)]
  nlinarith
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395429.main) := by
  rintro ⟨_, C, hC⟩
  let digits (i : Fin (10 ^ C + 1)) (k : Fin C) : Fin 10 :=
    ⟨leading ((k.val + 1) ^ i.val), digit_lt_ten _⟩
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt digits (by simp)
  have impossible {u v : Fin (10 ^ C + 1)} (h : u.val < v.val) :
      digits u ≠ digits v := by
    intro hs
    obtain ⟨k, hk₁, hk₂, hk₃⟩ := hC (v.val - u.val) (by omega) 3 (by omega) (by omega)
    let p : Fin C := ⟨k - 1, by omega⟩
    have hn := congrArg (fun w : Fin C → Fin 10 => (w p).val) hs
    dsimp [digits, p] at hn
    rw [show k - 1 + 1 = k by omega, show v.val = u.val + (v.val - u.val) by omega,
      pow_add] at hn
    exact third_digit_changes (pow_pos (by omega : 0 < k) _) hk₃ hn.symm
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact impossible h heq
  · exact impossible h heq.symm

