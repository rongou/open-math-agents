import OMAStatements.S_mo_27015
import Mathlib
open OMA.S_mo_27015
theorem OMA.solution : type_of% @OMA.S_mo_27015.main := by
  intro B A R T bp ap bq aq u m p hu hp b
  have hc (y : Fin A → ℤ) (h : ∀ a, 0 ≤ y a ∧ y a ≤ 1) r t : 0 ≤ freeCount m y r t := Finset.sum_nonneg fun a _ => by split_ifs <;> simp [(h a).1]
  have hs (y : Fin A → ℤ) r : ∑ t, u r t = ∑ t, (if 0 < freeCount m y r t then u r t else 0) + ∑ t, (if 0 < freeCount m y r t then 0 else u r t) := by
    rw [← Finset.sum_add_distrib]; simp [ite_add_ite]
  constructor
  · rintro ⟨x, y, h, hb⟩
    refine ⟨x, y, fun r t => if 0 < freeCount m y r t then u r t else 0, _, h, ⟨fun r t => ?_, fun r => ⟨le_max_left _ _, ?_⟩⟩, hb⟩
    · have := hc y h.2.2 r t
      dsimp only; split_ifs <;> simp [mul_nonneg, *] <;> nlinarith [hu r t]
    · linarith [hs y r, le_max_right 0 ((∑ t, if 0 < freeCount m y r t then 0 else u r t) - allowance bq aq x y r)]
  · rintro ⟨x, y, c, e, h, ⟨h1, h2⟩, hb⟩
    refine ⟨x, y, h, le_trans (add_le_add_right (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (max_le (h2 r).1 ?_) (hp r)) _) hb⟩
    have : ∑ t, c r t ≤ ∑ t, (if 0 < freeCount m y r t then u r t else 0) := Finset.sum_le_sum fun t _ => by
      have := hc y h.2.2 r t
      have := h1 r t
      split_ifs with g
      · exact this.2.1
      · simpa [show freeCount m y r t = 0 by omega] using this.2.2
    linarith [hs y r, (h2 r).2]
