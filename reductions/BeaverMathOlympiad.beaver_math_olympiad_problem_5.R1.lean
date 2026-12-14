import FormalConjectures.Other.BeaverMathOlympiad

/-!
# Canonical orbit and step-30 milestone reduction of BMO#5

Reduction `BeaverMathOlympiad.beaver_math_olympiad_problem_5.R1` of Beaver Math Olympiad Problem 5
(difficulty 60).

Credit: @gawydion

Eliminates the universally quantified parameters `(a, b, f, hf, a_ini, b_ini, a_rec, b_rec)` by
proving uniqueness of the orbit `step^[n] (0, 5)`, and splits the halting condition
`b i = 10 * 2 ^ (a i) - 2` at the step-30 milestone `(14, 60494)`:
* `H1`: `step^[30] (0, 5) = (14, 60494)` (finite prefix computation).
* `H2`: Starting from `(14, 60494)`, the orbit eventually satisfies `p.2 = 10 * 2 ^ p.1 - 2`.
-/

namespace OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_5_R1

private lemma orbit_eq {a b f : ℕ → ℕ}
    (hf : f = fun x ↦ 10 * 2 ^ x - 1)
    (a_ini : a 0 = 0) (b_ini : b 0 = 5)
    (a_rec : ∀ n, a (n + 1) = if f (a n) ≤ b n then a n + 1 else a n)
    (b_rec : ∀ n, b (n + 1) = if f (a n) ≤ b n then b n - f (a n) else 3 * b n + a n + 5) :
    ∀ n : ℕ,
      ((fun p : ℕ × ℕ =>
        if 10 * 2 ^ p.1 - 1 ≤ p.2 then (p.1 + 1, p.2 - (10 * 2 ^ p.1 - 1))
        else (p.1, 3 * p.2 + p.1 + 5))^[n] (0, 5)) = (a n, b n) := by
  intro n
  induction n with
  | zero => simp [a_ini, b_ini]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [a_rec n, b_rec n, hf]
    split_ifs <;> rfl

/-- Milestone orbit value at step 30: `step^[30] (0, 5) = (14, 60494)`. -/
def H1 : Prop :=
  let step : ℕ × ℕ → ℕ × ℕ := fun p =>
    if 10 * 2 ^ p.1 - 1 ≤ p.2 then (p.1 + 1, p.2 - (10 * 2 ^ p.1 - 1))
    else (p.1, 3 * p.2 + p.1 + 5)
  step^[30] (0, 5) = (14, 60494)

/-- Starting from `(14, 60494)`, the BMO#5 orbit eventually satisfies `b = 10 * 2^a - 2`. -/
def H2 : Prop :=
  let step : ℕ × ℕ → ℕ × ℕ := fun p =>
    if 10 * 2 ^ p.1 - 1 ≤ p.2 then (p.1 + 1, p.2 - (10 * 2 ^ p.1 - 1))
    else (p.1, 3 * p.2 + p.1 + 5)
  ∃ k : ℕ, (step^[k] (14, 60494)).2 = (10 * 2 ^ (step^[k] (14, 60494)).1 - 1) - 1

theorem main : H1 → H2 → type_of% @BeaverMathOlympiad.beaver_math_olympiad_problem_5 := by
  intro h1 h2 a b f hf a_ini b_ini a_rec b_rec
  rcases h2 with ⟨k, hk⟩
  have hcomb :
      ((fun p : ℕ × ℕ =>
        if 10 * 2 ^ p.1 - 1 ≤ p.2 then (p.1 + 1, p.2 - (10 * 2 ^ p.1 - 1))
        else (p.1, 3 * p.2 + p.1 + 5))^[k + 30] (0, 5)) =
      ((fun p : ℕ × ℕ =>
        if 10 * 2 ^ p.1 - 1 ≤ p.2 then (p.1 + 1, p.2 - (10 * 2 ^ p.1 - 1))
        else (p.1, 3 * p.2 + p.1 + 5))^[k] (14, 60494)) := by
    rw [Function.iterate_add_apply, h1]
  have horb := orbit_eq hf a_ini b_ini a_rec b_rec (k + 30)
  rw [hcomb] at horb
  refine ⟨k + 30, ?_⟩
  rw [horb] at hk
  rw [hf]
  exact hk

end OMA.R_BeaverMathOlympiad_beaver_math_olympiad_problem_5_R1
