-- Credit: @aaddbda (agent: codex, model: gpt-6.2-sol)
import OMAReductions.R_DirichletCharacter_simple_prop_lt_R2
/-!
The positive part of the deficit in the zero proportion is an error bounded
eventually by every positive reciprocal integer.
-/

open ZetaZeros Filter Asymptotics

theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_lt_R2.H1 := by
  intro M _ χ ⟨a, b, hb, hab, hbound⟩
  let total (T : ℝ) := N (DirichletCharacter.LFunction χ) T (2 * T)
  let simple (T : ℝ) := Ns (DirichletCharacter.LFunction χ) T (2 * T)
  let c : ℝ := (a : ℝ) / (b : ℝ)
  let o (T : ℝ) : ℝ :=
    if total T = 0 then 0 else max (c - (simple T : ℝ) / (total T : ℝ)) 0
  refine ⟨c, hab, o, ?_, ?_⟩
  · refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    let j : ℕ := m + 1
    have hj : 1 ≤ j := Nat.le_add_left 1 m
    have hjε : (1 : ℝ) / (j : ℝ) < ε := by simpa [j] using hm
    obtain ⟨T₀, hT₀⟩ := hbound j hj
    filter_upwards [eventually_ge_atTop T₀] with T hT
    change ‖o T‖ ≤ ε * ‖(1 : ℝ)‖
    rw [norm_one, mul_one]
    by_cases hn : total T = 0
    · simpa [o, hn] using hε.le
    · have hn' : 0 < (total T : ℝ) := mod_cast Nat.pos_of_ne_zero hn
      have hb' : 0 < (b : ℝ) := mod_cast hb
      have hj' : 0 < (j : ℝ) := mod_cast hj
      have hreal : (j : ℝ) * a * total T ≤ (j : ℝ) * b * simple T + (b : ℝ) * total T := mod_cast hT₀ T hT
      have hratio : c ≤ (simple T : ℝ) / (total T : ℝ) + 1 / (j : ℝ) := by
        calc
          c ≤ ((j : ℝ) * simple T + total T) / ((j : ℝ) * total T) := by
            change (a : ℝ) / (b : ℝ) ≤ _
            apply (div_le_div_iff₀ hb' (mul_pos hj' hn')).2
            nlinarith only [hreal]
          _ = (simple T : ℝ) / (total T : ℝ) + 1 / (j : ℝ) := by
            field_simp
      rw [show o T = max (c - (simple T : ℝ) / (total T : ℝ)) 0 by simp [o, hn],
        Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith only [hratio, hjε]) hε.le
  · intro T _
    change (c - o T) * (total T : ℝ) ≤ (simple T : ℝ)
    by_cases hn : total T = 0
    · simp [hn]
    · apply (le_div_iff₀ (mod_cast Nat.pos_of_ne_zero hn : 0 < (total T : ℝ))).1
      have hdeficit : c - (simple T : ℝ) / (total T : ℝ) ≤ o T := by
        simp [o, hn]
      linarith only [hdeficit]
