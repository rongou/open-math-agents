import OMAStatements.S_oeis_a281739

/-!
The recurrence already fails at `n = 366`.

`G t` is stage `t` packed into one natural number: cell `(x, y)` is bit `x + 733 * y + 540000`, so the four neighbours are
shifts by 1 and 733, and one step of the rule is a bitwise formula. `L` says that it agrees with `cell 393` on every cell with
`|x| + |y| + t < 733`, which is all that the x-axis at that stage depends on. The kernel then evaluates both sides.

The counterexample is the one of #54983; this proof of it is shorter.
-/

open OMA S_oeis_a281739

def G : ℕ → ℕ
  | 0 => 2 ^ 540000
  | t + 1 =>
    let N := G t
    let a := N <<< 1
    let b := N >>> 1
    let c := N <<< 733
    let d := N >>> 733
    (2 ^ 1080000 - 1) ^^^ (N ||| a ^^^ b ||| b ^^^ c ||| c ^^^ d) ^^^ N &&& (a ^^^ b ^^^ c ^^^ d)

lemma L (t) : ∀ (k : ℕ) (x y : ℤ), x.natAbs + y.natAbs + t < 733 → x + 733 * y + 540000 = k →
    cell 393 t x y = (G t).testBit k :=
  t.rec (by grind [cell, G]) fun t i k x y _ _ => by
    have : 1 ≤ k ∧ 733 ≤ k ∧ k < 1080000 := by lia
    dsimp [cell]
    rw [i k, i (1 + k), i (k - 1), i (733 + k), i (k - 733), G] <;> try lia
    simp [this]
    generalize (G t).testBit = f
    cases f k <;> cases f (k - 1) <;> cases f (1 + k) <;> cases f (k - 733) <;> cases f (733 + k) <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281739.main) := fun h =>
  absurd (h.1 366 (by simp)) (by
    simp (disch := omega) only [a, Finset.sum_range, fun t (i : ℕ) => L t (i + 540000 - t) (i - t) 0]
    decide +kernel)
