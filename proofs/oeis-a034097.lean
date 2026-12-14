import OMAStatements.S_oeis_a034097
import Mathlib.Tactic.Ring

private theorem a (k c j : ℕ) :
    10 * k + c ≤ (100 * j).sqrt ↔ 100 * k^2 + 20 * k * c + c^2 ≤ 100 * j := by
  rw [Nat.le_sqrt', show (10 * k + c)^2 = 100 * k^2 + 20 * k * c + c^2 by ring]

theorem OMA.solution : type_of% @OMA.S_oeis_a034097.main := by
  intro n h
  let k := n.sqrt
  let p := k^2 + k / 5 + 1
  let l := k^2 + 2 * k / 5
  have b := a k
  have c (c j : ℕ) : (100 * j).sqrt < 10 * k + c ↔
      100 * j < 100 * k^2 + 20 * k * c + c^2 := by
    rw [← Nat.not_le, b, Nat.not_le]
  have d : k^2 ≤ n := Nat.sqrt_le' n
  have e : n < (k + 1)^2 := Nat.lt_succ_sqrt' n
  rw [show (k + 1)^2 = k^2 + 2 * k + 1 by ring] at e
  have f := (b 0 n).2 (by omega)
  have g := (c 10 n).2 (by omega)
  have h : (100 * n).sqrt = 10 * k + 1 := by omega
  have i := (b 1 n).1 (by omega)
  have j := (c 2 n).1 (by omega)
  refine ⟨p, l, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro j m n
    have := (b 1 j).2 (by omega)
    have := (c 2 j).2 (by omega)
    omega
  · have := (b 0 (p - 1)).2 (by omega)
    have := (c 1 (p - 1)).2 (by omega)
    omega
  · have := (b 2 (l + 1)).2 (by omega)
    have := (c 11 (l + 1)).2 (by omega)
    omega
  · have o : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases o with o | o | o | o | o <;> omega

