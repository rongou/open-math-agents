import OMAStatements.S_mo_489738
import Mathlib

open OMA.S_mo_489738

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489738.main) := by
  intro h
  obtain ⟨t, l, g⟩ := h 2 2
  let N := fun j : Grid 2 2 => ∑ s : Fin t → Grid 2 2,
    if (shuffle l s (0,0)).2 = (shuffle l s j).2 then 1 else (0:ℕ)
  have a (j : Grid 2 2) : hits l {(0,0),j} = N j := by
    unfold hits N
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    simp [eq_comm]
  have b : N (0,1) = N (1,0) := by
    rw [← a, ← a]; exact g _ _ (by decide) (by decide)
  have c : N (0,1) = N (1,1) := by
    rw [← a, ← a]; exact g _ _ (by decide) (by decide)
  have d : ∀ (A B C D : Grid 2 2),
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      (if A.2 = B.2 then 1 else 0) + (if A.2 = C.2 then 1 else 0) +
      (if A.2 = D.2 then 1 else 0) = (1:ℕ) := by
    simp only [Grid, Prod.forall]
    decide
  have e : N (0,1) + N (1,0) + N (1,1) = 4 ^ t := by
    simp only [N, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _s : Fin t → Grid 2 2, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro s _
        apply d <;> apply (shuffle l s).injective.ne <;> decide
      _ = _ := by simp [Grid]
  have f : 3 ∣ 4^t := ⟨N (0,1), by omega⟩
  exact (by decide : ¬ 3 ∣ 4) (Nat.prime_three.dvd_of_dvd_pow f)
