import OMAStatements.S_oeis_a259775
import Mathlib.Tactic

open OMA.S_oeis_a259775

def cl (r j : ℕ) : ℚ := (2*(j : ℚ)+r+2)*((j+r+1).factorial : ℚ) /
    (((r+2).factorial : ℚ)*(j.factorial : ℚ))

lemma cf (r j : ℕ) : partialSums r j = cl r j := by
  induction r generalizing j with
  | zero =>
    simp [partialSums, cl, Nat.factorial_succ]
    field_simp
  | succ r ih =>
    induction j with
    | zero =>
      simp [partialSums, ih, cl, Nat.factorial_succ]
      field_simp
      ring
    | succ j hj =>
      rw [show partialSums (r+1) (j+1) = partialSums (r+1) j + partialSums r (j+1) from
        Finset.sum_range_succ _ _, hj, ih]
      simp only [cl, Nat.succ_add, Nat.add_succ, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_succ, Nat.cast_add]
      field_simp
      ring

def od (k : ℕ) : ℚ := (3*(k : ℚ)+3)*((2*k+2).factorial : ℚ) /
    (((k+3).factorial : ℚ)*(k.factorial : ℚ))

def ev (k : ℕ) : ℚ := (3*(k : ℚ)+5)*((2*k+3).factorial : ℚ) /
    (((k+3).factorial : ℚ)*((k+1).factorial : ℚ))

lemma op (k : ℕ) : path (2*k) = od k := by
  rw [path, show 2*k/2 = k by omega, show (2*k+1)/2 = k by omega, cf, cl, od,
    show k+(k+1)+1 = 2*k+2 by omega]
  push_cast
  ring

lemma ep (k : ℕ) : path (2*k+1) = ev k := by
  rw [path, show (2*k+1)/2 = k by omega, show (2*k+1+1)/2 = k+1 by omega, cf, cl, ev,
    show (k+1)+(k+1)+1 = 2*k+3 by omega]
  push_cast
  ring

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259775.main := by
  intro t
  dsimp only
  obtain ⟨k, rfl | rfl⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2, by omega⟩
  rw [show 2*k+3 = 2*(k+1)+1 by omega, ep,
      show 2*k+2 = 2*(k+1) by omega, op, ep, op]
  pick_goal 2
  rw [show 2*k+1+3 = 2*(k+2) by omega, op,
      show 2*k+1+2 = 2*(k+1)+1 by omega, ep,
      show 2*k+1+1 = 2*(k+1) by omega, op, ep]
  all_goals
    simp only [od, ev, Nat.mul_add, Nat.mul_one, Nat.reduceMul, Nat.add_assoc,
      Nat.reduceAdd, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    field_simp
    ring
