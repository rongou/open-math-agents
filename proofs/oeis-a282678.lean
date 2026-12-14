import OMAStatements.S_oeis_a282678

/-!
The claim already fails at `n = 39`.

`G r t` is stage `t` packed into one natural number: cell `(x, y)` is bit `x + 99 * y + 9999`, so the four neighbours are
shifts by 1 and 99, and one step of the rule is a bitwise formula. `L` says that it agrees with `state r` on every cell with
`|x| + |y| + t < 79`, which is all that the x-axis at that stage depends on. The kernel then evaluates both sides.

The counterexample is the one of #90397; this proof of it is shorter.
-/

open OMA S_oeis_a282678

def G (r : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 9999
  | t + 1 =>
    let N := G r t
    let a := N <<< 1
    let b := N >>> 1
    let c := N <<< 99
    let d := N >>> 99
    (2 ^ 19999 - 1) ^^^ ((499 - r) / 2 * N ||| a ||| b ||| c ||| d) ^^^ (a &&& b ||| c &&& d ||| (a ||| b) &&& (c ||| d)) ^^^
      N &&& a &&& b &&& c &&& d

lemma L (r) (h : r = 499 ∨ r = 497) (t) : ∀ (k : ℕ) (x y : ℤ), x.natAbs + y.natAbs + t < 79 → x + 99 * y + 9999 = k →
    state r t x y = (G r t).testBit k :=
  t.rec (by grind [state, G]) fun t i k x y _ _ => by
    have : 1 ≤ k ∧ 99 ≤ k ∧ k < 19999 := by lia
    rw [state, step, i k, i (k - 1), i (1 + k), i (k - 99), i (99 + k), G] <;> try lia
    rcases h with rfl | rfl <;> simp [this] <;> generalize (G _ t).testBit = f <;>
    cases f k <;> cases f (k - 1) <;> cases f (1 + k) <;> cases f (k - 99) <;> cases f (99 + k) <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282678.main) := fun h =>
  absurd (h 39 (by simp)) (by
    simp (disch := omega) only [a, A282674, xaxisLeft10, Finset.sum_range, fun r h (i : ℕ) => L r h 39 (i + 9960) (i - (39 : ℕ)) 0]
    decide +kernel)
