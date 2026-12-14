import OMAStatements.S_mo_247474
import Mathlib

/-!
`delta` is the discrete metric on any type, so the sum of three of them is a pseudometric.
It separates points since a model category structure is determined by its three classes
of morphisms (all other fields are propositions).
-/

open CategoryTheory HomotopicalAlgebra OMA.S_mo_247474 in
theorem OMA.solution : type_of% @OMA.S_mo_247474.main := by
  intro C _ _ _
  have d0 : ∀ {α : Sort _} (x y : α), 0 ≤ delta x y := by
    intro α x y; unfold delta; split_ifs <;> norm_num
  have d1 : ∀ {α : Sort _} (x y : α), delta x y = 0 ↔ x = y := by
    intro α x y; unfold delta; split_ifs with h <;> simp [h]
  have d2 : ∀ {α : Sort _} (x y : α), delta x y = delta y x := by
    intro α x y; unfold delta
    by_cases h : x = y
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have d3 : ∀ {α : Sort _} (x y z : α), delta x z ≤ delta x y + delta y z := by
    intro α x y z; unfold delta
    by_cases hxz : x = z
    · rw [if_pos hxz]; split_ifs <;> norm_num
    · rw [if_neg hxz]
      by_cases hxy : x = y
      · subst hxy; split_ifs <;> norm_num
      · rw [if_neg hxy]; split_ifs <;> norm_num
  have key : ∀ a b : ModelCategory C, a.categoryWithFibrations = b.categoryWithFibrations →
      a.categoryWithCofibrations = b.categoryWithCofibrations →
      a.categoryWithWeakEquivalences = b.categoryWithWeakEquivalences → a = b := by
    intro a b h1 h2 h3; cases a; cases b; cases h1; cases h2; cases h3; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; unfold distance
    exact add_nonneg (add_nonneg (d0 _ _) (d0 _ _)) (d0 _ _)
  · intro a b; constructor
    · intro h; unfold distance at h
      have e1 := d0 a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
      have e2 := d0 a.categoryWithCofibrations b.categoryWithCofibrations
      have e3 := d0 a.categoryWithFibrations b.categoryWithFibrations
      apply key a b
      · exact (d1 _ _).1 (by linarith)
      · exact (d1 _ _).1 (by linarith)
      · exact (d1 _ _).1 (by linarith)
    · rintro rfl; unfold distance
      rw [(d1 _ _).2 rfl, (d1 _ _).2 rfl, (d1 _ _).2 rfl]; norm_num
  · intro a b; unfold distance
    rw [d2 a.categoryWithWeakEquivalences, d2 a.categoryWithCofibrations,
      d2 a.categoryWithFibrations]
  · intro a b c; unfold distance
    linarith [d3 a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
        c.categoryWithWeakEquivalences,
      d3 a.categoryWithCofibrations b.categoryWithCofibrations c.categoryWithCofibrations,
      d3 a.categoryWithFibrations b.categoryWithFibrations c.categoryWithFibrations]
