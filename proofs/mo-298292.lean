import OMAStatements.S_mo_298292
import Mathlib
open OMA.S_mo_298292 Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_298292.main := by
  refine ⟨fun i => (i.val : ℂ), 1/4, by norm_num, by norm_num, fun n p q hp hq hn => ?_, .ofLinear
    ⟨⟨fun a => ![a 0, a 2, a 2+a 3-a 0-a 1, a 2+2*a 3-2*a 0-4*a 1], fun a b => by ext i; fin_cases i <;> simp <;> ring⟩, fun r a => by ext i; fin_cases i <;> simp <;> ring⟩
    ⟨⟨fun b => ![b 0, b 2 - b 1/2 - b 3/2, b 1, b 0 + 2*b 2 - 3*b 1/2 - b 3/2], fun a b => by ext i; fin_cases i <;> simp <;> ring⟩, fun r a => by ext i; fin_cases i <;> simp <;> ring⟩
    (by ext a i; fin_cases i <;> simp <;> ring) (by ext a i; fin_cases i <;> simp <;> ring), fun i a => ?_, by norm_num [Fin.sum_univ_succ]⟩
  · have : ((matchSet (fun i => (i.val : ℂ)) p q).card : ℚ) ≤ 3 := by exact_mod_cast Finset.card_le_univ _
    rcases n with _ | n
    · obtain ⟨a, rfl⟩ : ∃ a, p = C a := ⟨_, eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hp)⟩
      obtain ⟨b, rfl⟩ : ∃ b, q = C b := ⟨_, eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hq)⟩
      have : ((matchSet (fun i => (i.val : ℂ)) (C a) (C b)).card : ℚ) ≤ 1 := by
        exact_mod_cast Finset.card_le_one.2 fun i hi j hj => by
          simp [matchSet] at hi hj hn; fin_cases i <;> fin_cases j <;> simp at * <;> simp_all
      push_cast; linarith
    · push_cast; linarith [n.cast_nonneg (α := ℚ)]
  · fin_cases i <;> simp [Pres] <;> constructor <;> intro h <;> linear_combination h
