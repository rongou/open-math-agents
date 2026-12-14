import OMAStatements.S_oeis_a282295

/-!
The claim already fails at `n = 26`.

`G r t` is stage `t` packed into one natural number: cell `(x, y)` is bit `x + 53 * y + 4999`, so the four neighbours are
shifts by 1 and 53, and one step of the rule is a bitwise formula. `L` says that it agrees with `state r` on every cell with
`|x| + |y| + t < 53`, which is all that the x-axis at that stage depends on. The kernel then evaluates both sides.

The counterexample is the one of #27077; this proof of it is shorter.
-/

open OMA S_oeis_a282295

def G (r : ℕ) : ℕ → ℕ
  | 0 => 2 ^ 4999
  | t + 1 =>
    let N := G r t
    let a := N <<< 1
    let b := N >>> 1
    let c := N <<< 53
    let d := N >>> 53
    let q := (451 - r) / 258
    (2 ^ 9999 - 1) ^^^ (q * N ||| a ||| b ||| c ||| d) ^^^ (a &&& b &&& (c ||| d) ||| (a ||| b) &&& c &&& d) ^^^
      (N ||| q * a) &&& a &&& b &&& c &&& d

lemma L (r) (h : r = 451 ∨ r = 193) (t) : ∀ (k : ℕ) (x y : ℤ), x.natAbs + y.natAbs + t < 53 → x + 53 * y + 4999 = k →
    state r t x y = (G r t).testBit k :=
  t.rec (by grind [state, G]) fun t i k x y _ _ => by
    have : 1 ≤ k ∧ 53 ≤ k ∧ k < 9999 := by lia
    rw [state, i k, i (k - 1), i (1 + k), i (k - 53), i (53 + k), G] <;> try lia
    rcases h with rfl | rfl <;> simp [this] <;> generalize (G _ t).testBit = f <;>
    cases f k <;> cases f (k - 1) <;> cases f (1 + k) <;> cases f (k - 53) <;> cases f (53 + k) <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282295.main) := fun h =>
  absurd (h 26 (by simp)) (by
    simp (disch := omega) only [a, A279720, digits, Finset.sum_range, fun r h (i : ℕ) => L r h 26 (i + 4973) (i - (26 : ℕ)) 0]
    decide +kernel)
