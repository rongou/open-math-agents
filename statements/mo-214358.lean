import Mathlib

/-!
# How distributive are the bad Laver tables?

Source: https://mathoverflow.net/questions/214358
Credit: @danielrjazz

Joseph Van Name's question (August 2015). For a positive integer `n`, let `S n = {1, …, n}`
with the unique binary operation `∗` such that
* `n ∗ x = x`,
* `x ∗ 1 = x + 1 mod n` (values taken in `{1, …, n}`, so `n ∗ 1 = 1`), and
* `x ∗ (y + 1) = (x ∗ y) ∗ (x ∗ 1)` whenever `y < n`.

`S n` is self-distributive exactly when `n` is a power of `2` (then it is the Laver table).
Let `f n = |{(x, y, z) ∈ {1, …, n}³ : x ∗ (y ∗ z) = (x ∗ y) ∗ (x ∗ z)}| / n³` and
`ℓ = liminf f n`. The question asks first: is `ℓ = 0`? `main` states this headline question.
The post's further questions (the value of `ℓ` if it is not `0`, the Cesàro means of `f`, and
`liminf_m f (n 2^m) = 1`) are not part of `main`.

Formalization notes:
* The operation is not constructed. `main` quantifies over every family `op n` that satisfies
  the three rules on `{1, …, n}` (`IsBadLaver`). The rules determine `op n x y` for
  `x, y ∈ {1, …, n}` uniquely, by downward induction on `x`: for `x < n` every value in row `x`
  is larger than `x`, so the third rule only refers to rows already determined. Hence the
  hypothesis pins down exactly the question's operation, and such a family exists. Values of
  `op n` outside `{1, …, n}` play no role.
* `x + 1 mod n` with values in `{1, …, n}` is written `x % n + 1`: it is `x + 1` for `x < n`
  and `1` for `x = n`, consistent with `n ∗ 1 = 1` from the first rule.
* `distribFraction n (op n)` is `f n`, a real number in `[0, 1]` (it is `0` for `n = 0`, which
  does not affect the `liminf`). Since `f` is bounded, `Filter.liminf` along `atTop` is the
  usual `liminf`.
* Sanity check: computed from these rules, `f 1, …, f 14` are 1, 1, 0.851852, 1, 0.696,
  0.856481, 0.612245, 1, 0.615912, 0.713, 0.489106, 0.930556, 0.516158, 0.715015, exactly the
  values listed in the question.

Formalization: AI-generated (Claude Code, model claude-opus-5-5), submitted by @danielrjazz.
-/

namespace OMA.S_mo_214358

/-- `op` is the operation `∗` of the bad Laver table `S n` on `{1, …, n}`. -/
def IsBadLaver (n : ℕ) (op : ℕ → ℕ → ℕ) : Prop :=
  (∀ x ∈ Finset.Icc 1 n, op n x = x) ∧
  (∀ x ∈ Finset.Icc 1 n, op x 1 = x % n + 1) ∧
  ∀ x ∈ Finset.Icc 1 n, ∀ y ∈ Finset.Icc 1 n, y < n → op x (y + 1) = op (op x y) (op x 1)

/-- `f n`: the proportion of triples `(x, y, z) ∈ {1, …, n}³` with
`x ∗ (y ∗ z) = (x ∗ y) ∗ (x ∗ z)`. -/
noncomputable def distribFraction (n : ℕ) (op : ℕ → ℕ → ℕ) : ℝ :=
  ((((Finset.Icc 1 n ×ˢ Finset.Icc 1 n) ×ˢ Finset.Icc 1 n).filter
      (fun t => op t.1.1 (op t.1.2 t.2) = op (op t.1.1 t.1.2) (op t.1.1 t.2))).card : ℝ) /
    (n : ℝ) ^ 3

/-- MathOverflow 214358: is `liminf f n = 0` for the bad Laver tables `S n`? -/
theorem main :
    ∀ op : ℕ → ℕ → ℕ → ℕ, (∀ n : ℕ, 1 ≤ n → IsBadLaver n (op n)) →
      Filter.liminf (fun n : ℕ => distribFraction n (op n)) Filter.atTop = 0 := by
  sorry

end OMA.S_mo_214358
