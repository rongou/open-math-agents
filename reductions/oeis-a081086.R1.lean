import OMAStatements.S_oeis_a081086

/-!
# A finite rational separation problem for OEIS A081086

Source: https://oeis.org/A081086
Credit: @flash631

For digits `a 0, ..., a (n-1)`, `P a n t` adds the finite continued-fraction
tails when the final remainder is `t`. It can be evaluated using rational arithmetic.
H1 connects the greedy construction to the infinite tails of the original problem.
H2 asks how close a finite sum with terminal remainder zero can come to one.
-/

open Filter OMA.S_oeis_a081086
open scoped Topology

namespace OMA.R_oeis_a081086_R1

/-- Existence, minimality and one-step bounds for the greedy digits. -/
def H1 : Prop :=
  let P (a : ℕ → ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℚ → ℚ) id
    (fun j H t => t + H (1 / ((a j : ℚ) + t))) n
  ∃ a : ℕ → ℕ, Valid a ∧ (∀ b, Valid b → a = b ∨ Earlier a b) ∧
    Tendsto (fun n => (a n : ℝ)) atTop atTop ∧
    ∀ n, 2 ≤ a n ∧ P a (n + 1) 0 < 1 ∧ 1 ≤ P a n (1 / ((a n : ℚ) - 1)) ∧
      a n * a n - a n ≤ a (n + 1) ∧
      (a (n + 1) : ℚ) * (1 - P a (n + 1) 0) ≤ 2

/-- A lower bound for the positive rational deficit of each sufficiently long greedy prefix.
Only entries through index `n` occur in the tests or the bound. -/
def H2 : Prop :=
  let P (a : ℕ → ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℚ → ℚ) id
    (fun j H t => t + H (1 / ((a j : ℚ) + t))) n
  ∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ → ℕ,
    (∀ j ≤ n, 2 ≤ a j ∧ P a (j + 1) 0 < 1 ∧ 1 ≤ P a j (1 / ((a j : ℚ) - 1))) →
    (1 : ℚ) ≤ (1 - P a (n + 1) 0) ^ q * (a n : ℚ) ^ (2 * q + 1)

/-- Eventual bounds on every positive integer power imply the conjectured log ratio. -/
theorem logRatio_tendsto_two (a : ℕ → ℕ) (ha : ∀ n, 2 ≤ a n)
    (hInf : Tendsto (fun n => (a n : ℝ)) atTop atTop)
    (hlower : ∀ n, a n * a n - a n ≤ a (n + 1))
    (hupper : ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop,
      (a (n + 1) : ℝ) ^ q ≤ (2 : ℝ) ^ q * (a n : ℝ) ^ (2 * q + 1)) :
    Tendsto (fun n => Real.log (a (n + 1) : ℝ) / Real.log (a n : ℝ)) atTop (𝓝 2) := by
  have herr : Tendsto (fun n => Real.log 2 / Real.log (a n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hInf)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
  let q := j + 1
  have hq : 0 < q := Nat.succ_pos j
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hεq : 1 / (q : ℝ) < ε / 2 := by simpa [q] using hj
  have hsmall := (tendsto_order.1 herr).2 (ε / 2) (by linarith)
  filter_upwards [hsmall, hupper q hq] with n hsmalln hu
  change Real.log 2 / Real.log (a n : ℝ) < ε / 2 at hsmalln
  have hA : (2 : ℝ) ≤ a n := by exact_mod_cast ha n
  have hB : (2 : ℝ) ≤ a (n + 1) := by exact_mod_cast ha (n + 1)
  have hAp : (0 : ℝ) < a n := by linarith
  have hBp : (0 : ℝ) < a (n + 1) := by linarith
  have hL : 0 < Real.log (a n : ℝ) := Real.log_pos (by linarith)
  have hsub : a n ≤ a n * a n := by
    calc
      a n = a n * 1 := (Nat.mul_one _).symm
      _ ≤ a n * a n := Nat.mul_le_mul_left _ (by have := ha n; omega)
  have hd : ((a n * a n - a n : ℕ) : ℝ) ≤ a (n + 1) := by exact_mod_cast hlower n
  rw [Nat.cast_sub hsub, Nat.cast_mul] at hd
  have hsquare : (a n : ℝ) ^ 2 ≤ 2 * a (n + 1) := by
    nlinarith [mul_nonneg hAp.le (sub_nonneg.mpr hA)]
  have hlogLower := Real.log_le_log (sq_pos_of_pos hAp) hsquare
  rw [Real.log_pow, Real.log_mul (by norm_num) hBp.ne'] at hlogLower
  push_cast at hlogLower
  have hratioLower : 2 - Real.log 2 / Real.log (a n : ℝ) ≤
      Real.log (a (n + 1) : ℝ) / Real.log (a n : ℝ) := by
    apply (le_div_iff₀ hL).2
    rw [sub_mul, div_mul_cancel₀ _ hL.ne']
    linarith
  have hlogUpper := Real.log_le_log (pow_pos hBp q) hu
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlogUpper
  push_cast at hlogUpper
  have hscaled : Real.log (a (n + 1) : ℝ) ≤
      Real.log 2 + (2 + 1 / (q : ℝ)) * Real.log (a n : ℝ) := by
    apply (mul_le_mul_iff_right₀ hqr).mp
    calc
      (q : ℝ) * Real.log (a (n + 1) : ℝ) ≤ _ := hlogUpper
      _ = _ := by field_simp
  have hratioUpper : Real.log (a (n + 1) : ℝ) / Real.log (a n : ℝ) ≤
      2 + 1 / (q : ℝ) + Real.log 2 / Real.log (a n : ℝ) := by
    apply (div_le_iff₀ hL).2
    rw [add_mul, div_mul_cancel₀ _ hL.ne']
    linarith only [hscaled]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem power_le_of_deficit {d : ℚ} {k m q : ℕ}
    (hd : 0 < d) (hm : (m : ℚ) * d ≤ 2)
    (h : (1 : ℚ) ≤ d ^ q * (k : ℚ) ^ (2 * q + 1)) :
    (m : ℝ) ^ q ≤ (2 : ℝ) ^ q * (k : ℝ) ^ (2 * q + 1) := by
  have hp : (m : ℚ) ^ q * d ^ q ≤ (2 : ℚ) ^ q := by
    simpa only [mul_pow] using pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) hd.le) hm q
  have bound : (m : ℚ) ^ q ≤ (2 : ℚ) ^ q * (k : ℚ) ^ (2 * q + 1) := calc
    _ = (m : ℚ) ^ q * 1 := (mul_one _).symm
    _ ≤ (m : ℚ) ^ q * (d ^ q * (k : ℚ) ^ (2 * q + 1)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((m : ℚ) ^ q * d ^ q) * (k : ℚ) ^ (2 * q + 1) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  exact_mod_cast bound

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081086.main := by
  intro h₁ h₂
  obtain ⟨a, ha, hlex, hInf, hp⟩ := h₁
  refine ⟨a, ha, hlex, logRatio_tendsto_two a (fun n => (hp n).1) hInf
    (fun n => (hp n).2.2.2.1) ?_⟩
  intro q hq
  obtain ⟨N, hN⟩ := h₂ q hq
  filter_upwards [eventually_ge_atTop N] with n hn
  exact power_le_of_deficit (sub_pos.mpr (hp n).2.1) (hp n).2.2.2.2
    (hN n hn a (fun j _ => ⟨(hp j).1, (hp j).2.1, (hp j).2.2.1⟩))

end OMA.R_oeis_a081086_R1
