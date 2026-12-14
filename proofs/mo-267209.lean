import OMAStatements.S_mo_267209
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  have inv_le : ∀ (a b : ℕ), 0 < a → a ≤ b → (1:ℚ)/(b:ℚ) ≤ 1/(a:ℚ) := fun a b ha hab =>
    one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast hab)
  have inv_pos' : ∀ (a : ℕ), 0 < a → (0:ℚ) < 1/(a:ℚ) := fun a ha => by positivity
  intro p q r hp hpq hqr hlt
  by_cases hp4 : 4 ≤ p
  · have h1 := inv_le 4 p (by norm_num) hp4
    have h2 := inv_le 4 q (by norm_num) (le_trans hp4 hpq)
    have h3 := inv_le 4 r (by norm_num) (le_trans (le_trans hp4 hpq) hqr)
    push_cast at h1 h2 h3
    linarith
  · have hp' : p < 4 := not_le.mp hp4
    interval_cases p
    · -- p = 2
      by_cases hq5 : 5 ≤ q
      · have h2 := inv_le 5 q (by norm_num) hq5
        have h3 := inv_le 5 r (by norm_num) (le_trans hq5 hqr)
        push_cast at h2 h3 ⊢
        linarith
      · have hq' : q < 5 := not_le.mp hq5
        interval_cases q
        · -- q = 2
          have h3 := inv_pos' r (by omega)
          push_cast at hlt
          linarith
        · -- q = 3
          by_cases hr7 : 7 ≤ r
          · have h3 := inv_le 7 r (by norm_num) hr7
            push_cast at h3 ⊢
            linarith
          · have hr' : r < 7 := not_le.mp hr7
            interval_cases r <;> norm_num at hlt
        · -- q = 4
          by_cases hr5 : 5 ≤ r
          · have h3 := inv_le 5 r (by norm_num) hr5
            push_cast at h3 ⊢
            linarith
          · have hr' : r < 5 := not_le.mp hr5
            interval_cases r
            norm_num at hlt
    · -- p = 3
      by_cases hq4 : 4 ≤ q
      · have h2 := inv_le 4 q (by norm_num) hq4
        have h3 := inv_le 4 r (by norm_num) (le_trans hq4 hqr)
        push_cast at h2 h3 ⊢
        linarith
      · have hq' : q < 4 := not_le.mp hq4
        interval_cases q
        by_cases hr4 : 4 ≤ r
        · have h3 := inv_le 4 r (by norm_num) hr4
          push_cast at h3 ⊢
          linarith
        · have hr' : r < 4 := not_le.mp hr4
          interval_cases r
          norm_num at hlt
