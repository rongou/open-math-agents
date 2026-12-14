import OMAStatements.S_oeis_a282482

/-!
The recurrence already fails at `n = 10`.

`G t` is stage `t` packed into one natural number: cell `(x, y)` is bit `x + 20 * y + 500`, so the four neighbours are
shifts by 1 and 20, and one step of the rule is a bitwise formula. `L` says that it agrees with `state` on every cell with
`|x| + |y| + t < 21`, which is all that the x-axis at that stage depends on. The kernel then evaluates both sides.

The counterexample is the one of #27157; this proof of it is shorter.
-/

open OMA S_oeis_a282482

def G : ℕ → ℕ
  | 0 => 2 ^ 500
  | t + 1 =>
    let N := G t
    let a := N <<< 1
    let b := N >>> 1
    let c := N <<< 20
    let d := N >>> 20
    let o := a ||| b ||| c ||| d
    (N ||| o) ^^^ N &&& (o ^^^ a ^^^ b ^^^ c ^^^ d)

lemma L (t) : ∀ (k : ℕ) (x y : ℤ), x.natAbs + y.natAbs + t < 21 → x + 20 * y + 500 = k →
    state t x y = (G t).testBit k :=
  t.rec (by grind [state, G]) fun t i k x y _ _ => by
    have : 1 ≤ k ∧ 20 ≤ k := by lia
    rw [state, step, i k, i (k - 1), i (1 + k), i (k - 20), i (20 + k), G] <;> try lia
    simp [this]
    generalize (G t).testBit = f
    cases f k <;> cases f (k - 1) <;> cases f (1 + k) <;> cases f (k - 20) <;> cases f (20 + k) <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282482.main) := fun h =>
  absurd (h.1 10 (by simp)) (by
    simp (disch := omega) only [a, Finset.sum_range, fun t (i : ℕ) => L t (i + 500 - t) (i - t) 0]
    decide +kernel)
