import FormalConjectures.Other.BeaverMathOlympiad

/-!
# Canonical orbit and step-40 milestone reduction of BMO#8

Reduction `BeaverMathOlympiad.beaver_math_olympiad_problem_8.R1` of Beaver Math Olympiad Problem 8
(`1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA`, difficulty 60).

Credit: @gawydion

Eliminates the universally quantified parameters `(a, b, a_ini, a_rec, b_ini, b_rec)` by proving
uniqueness of the orbit `step^[n] (10, 12)` over `ℤ × ℤ`, and splits the halting condition
`a i = b i / 2 + 1` at the step-40 milestone `(88, 102)`:
* `H1`: `step^[40] (10, 12) = (88, 102)` (finite prefix computation).
* `H2`: Starting from `(88, 102)`, the orbit eventually satisfies `p.1 = p.2 / 2 + 1`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1

private lemma orbit_eq {a b : ℕ → ℤ}
    (a_ini : a 0 = 10)
    (a_rec : ∀ n, a (n + 1) = if b n / 2 < a n then a n - b n / 2 - 3 else 3 * a n + 5)
    (b_ini : b 0 = 12)
    (b_rec : ∀ n, b (n + 1) = if b n / 2 < a n then 3 * ((b n + 1) / 2) + 6 else b n - 2 * a n) :
    ∀ n : ℕ,
      ((fun p : ℤ × ℤ =>
        if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
        else (3 * p.1 + 5, p.2 - 2 * p.1))^[n] (10, 12)) = (a n, b n) := by
  intro n
  induction n with
  | zero => simp [a_ini, b_ini]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [a_rec n, b_rec n]
    split_ifs <;> rfl

/-- Milestone orbit value at step 40: `step^[40] (10, 12) = (88, 102)`. -/
def H1 : Prop :=
  let step : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  step^[40] (10, 12) = (88, 102)

/-- Starting from `(88, 102)`, the BMO#8 orbit eventually satisfies `a = b / 2 + 1`. -/
def H2 : Prop :=
  let step : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
    else (3 * p.1 + 5, p.2 - 2 * p.1)
  ∃ k : ℕ, (step^[k] (88, 102)).1 = (step^[k] (88, 102)).2 / 2 + 1

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_8 := by
  intro h1 h2 a b a_ini a_rec b_ini b_rec
  rcases h2 with ⟨k, hk⟩
  have hcomb :
      ((fun p : ℤ × ℤ =>
        if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
        else (3 * p.1 + 5, p.2 - 2 * p.1))^[k + 40] (10, 12)) =
      ((fun p : ℤ × ℤ =>
        if p.2 / 2 < p.1 then (p.1 - p.2 / 2 - 3, 3 * ((p.2 + 1) / 2) + 6)
        else (3 * p.1 + 5, p.2 - 2 * p.1))^[k] (88, 102)) := by
    rw [Function.iterate_add_apply, h1]
  have horb := orbit_eq a_ini a_rec b_ini b_rec (k + 40)
  rw [hcomb] at horb
  refine ⟨k + 40, ?_⟩
  rw [horb] at hk
  exact hk

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_8_R1
