import OMAStatements.S_mo_514243

/-!
# mo-514243, reduction R3

Credit: @bigdegenenergy (reduction); problem by @petepp2 (MathOverflow 514243).

Split according to the coefficient `b` of the line `a r + b k = c`:

* H1 (provable special case, `b = 0`): the line is parallel to the rows, so one side holds rows
  `2..m` and the other holds the remaining rows (one side may be empty). Row `r` sums to `2^r - 2`, and the last
  row `n + 1` sums to `2^(n+1) - 2`. That is more than all earlier rows combined, which give
  `2^(n+1) - 2n - 2`. So the side holding the last row always has the larger sum.
* H2 (open remainder, `b ≠ 0`): every other line direction.

Combination: case split on `b = 0`.
-/

namespace OMA.R_mo_514243_R3

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a b c : ℝ, b = 0 →
    (∀ q ∈ OMA.S_mo_514243.cells n, a * q.1 + b * q.2 ≠ c) →
    ∑ q ∈ OMA.S_mo_514243.cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) ≠
      ∑ q ∈ OMA.S_mo_514243.cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ a b c : ℝ, b ≠ 0 →
    (∀ q ∈ OMA.S_mo_514243.cells n, a * q.1 + b * q.2 ≠ c) →
    ∑ q ∈ OMA.S_mo_514243.cells n, (if a * q.1 + b * q.2 < c then q.1.choose q.2 else 0) ≠
      ∑ q ∈ OMA.S_mo_514243.cells n, (if c < a * q.1 + b * q.2 then q.1.choose q.2 else 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514243.main := by
  intro h1 h2 ⟨n, hn, a, b, c, hl, heq⟩
  by_cases hb : b = 0
  · exact h1 n hn a b c hb hl heq
  · exact h2 n hn a b c hb hl heq

end OMA.R_mo_514243_R3
