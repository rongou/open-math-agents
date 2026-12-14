import OMAStatements.S_mo_67506
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_67506.main := by
  intro y hy
  set c : ℝ := Real.pi / y ^ 2
  have hc : 0 < c := div_pos Real.pi_pos (pow_pos hy 2)
  have hterm_le : ∀ j : ℕ,
      (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2) ≤
        (4 / c ^ 2) * (1 / ((j : ℝ) ^ 2)) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp
    · have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
      set u : ℝ := c * (j : ℝ) ^ 2
      have hu_pos : 0 < u := mul_pos hc (pow_pos hj_pos 2)
      have h1 : u / 2 ≤ Real.exp (u / 2) := by
        linarith [Real.add_one_le_exp (u / 2)]
      have hsq : (u / 2) ^ 2 ≤ Real.exp u := by
        calc
          (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := by
            nlinarith [Real.exp_pos (u / 2)]
          _ = Real.exp (u / 2) * Real.exp (u / 2) := sq _
          _ = Real.exp (u / 2 + u / 2) := (Real.exp_add _ _).symm
          _ = Real.exp u := by ring_nf
      have hexp_eq : -Real.pi * (j : ℝ) ^ 2 / y ^ 2 = -u := by
        simp only [u, c]
        ring
      rw [hexp_eq, Real.exp_neg]
      have hinv : (Real.exp u)⁻¹ ≤ 4 / u ^ 2 := by
        rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos u) (pow_pos hu_pos 2)]
        linarith
      calc
        (j : ℝ) ^ 2 * (Real.exp u)⁻¹ ≤ (j : ℝ) ^ 2 * (4 / u ^ 2) :=
          mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = (4 / c ^ 2) * (1 / (j : ℝ) ^ 2) := by
          simp only [u]
          field_simp [hc.ne', hj_pos.ne']
  have hs_dom : Summable (fun j : ℕ => (4 / c ^ 2) * (1 / ((j : ℝ) ^ 2))) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (4 / c ^ 2)
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hterm_le hs_dom
  refine ⟨hs, ?_⟩
  have h1_pos : (0 : ℝ) < ((1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((1 : ℕ) : ℝ) ^ 2 / y ^ 2) := by
    positivity
  have htsum_pos : 0 < ∑' j : ℕ, (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2) :=
    lt_of_lt_of_le h1_pos (hs.le_tsum 1 (fun j _ => by positivity))
  have hpre : 0 < 4 * Real.pi / y ^ 3 := div_pos (mul_pos (by norm_num) Real.pi_pos) (pow_pos hy 3)
  exact mul_pos hpre htsum_pos
