import OMAStatements.S_wp_pillai_s_conjecture

/-!
Disproof of the statement as formalized (statement loophole, not Pillai's conjecture itself).

The formal statement quantifies over all integers `A B C`, including `A = B = C = 0`, for which
every pair of positive integers solves `A * x ^ m - B * y ^ n = C`. The solution set is infinite.
-/

open OMA.S_wp_pillai_s_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_pillai_s_conjecture.main) := by
  intro h
  have hfin := h 0 0 0 3 3 (by norm_num) (by norm_num) (by norm_num)
  have hinj : Function.Injective (fun k : ℕ => (((k : ℤ) + 1, 1) : ℤ × ℤ)) := by
    intro a b hab; simp only [Prod.mk.injEq, and_true] at hab; omega
  apply Set.infinite_range_of_injective hinj
  apply hfin.subset
  rintro _ ⟨k, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> (try norm_num) <;> (try omega)
