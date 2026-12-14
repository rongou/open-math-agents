import OMAReductions.R_mo_281938_R1_H3_R1
import Mathlib

-- Step mo-281938.R1.H3.R1.H1: hypothesis H1 of reduction mo-281938.R1.H3.R1

/-!
Bridge. If `p ^ ε = (a + 1) / a` with `p = 2` and `a = 1`, then `2 ^ ε = 2` forces `ε = 1`, which
is rational; similarly for `q`. Otherwise both equalities give, after taking logarithms,
`ε log p = log ((a + 1) / a)` and `ε log q = log ((b + 1) / b)`, hence
`log ((a + 1) / a) log q = log ((b + 1) / b) log p`, which the hypothesis excludes.
-/

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R1.H1 := by
  unfold OMA.R_mo_281938_R1_H3_R1.H1
  intro h p q a b hp hq hpq ha hb ε hε hirr hpε hqε
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have two_case : ∀ (r : ℕ), r = 2 → (r : ℝ) ^ ε = ((1 : ℕ) + 1) / ((1 : ℕ) : ℝ) → False := by
    intro r hr hrε
    subst hr
    norm_num at hrε
    have : ε = 1 := by
      have h2 := congrArg Real.log hrε
      rw [Real.log_rpow (by norm_num)] at h2
      have hl : Real.log 2 ≠ 0 := by positivity
      field_simp at h2
      linarith
    exact hirr ⟨1, by rw [this]; norm_num⟩
  have hpa : ¬ (p = 2 ∧ a = 1) := by
    rintro ⟨rfl, rfl⟩
    exact two_case 2 rfl (by exact_mod_cast hpε)
  have hqb : ¬ (q = 2 ∧ b = 1) := by
    rintro ⟨rfl, rfl⟩
    exact two_case 2 rfl (by exact_mod_cast hqε)
  apply h p q a b hp hq hpq ha hb hpa hqb
  have h1 := congrArg Real.log hpε
  have h2 := congrArg Real.log hqε
  rw [Real.log_rpow (by linarith)] at h1 h2
  rw [← h1, ← h2]
  ring
