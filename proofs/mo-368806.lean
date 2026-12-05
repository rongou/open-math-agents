import OMAStatements.S_mo_368806
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := by
  intro A _ _ p hp hsum n l w
  have h1 : univ.filter (fun x : Fin n → A =>
      ∃ k ∈ OMA.S_mo_368806.starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i) =
      (OMA.S_mo_368806.starts n l).biUnion (fun k => univ.filter (fun x : Fin n → A =>
        ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
  rw [h1, inclusion_exclusion_sum_biUnion]
  have h2 : ∀ t : ↥((OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty)),
      ∑ x ∈ t.1.inf' (mem_filter.1 t.2).2 (fun k => univ.filter (fun x : Fin n → A =>
        ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i)), ∏ j, p (x j) =
        ∏ j : Fin n, ∑ a ∈ OMA.S_mo_368806.allowed w t.1 j, p a := by
    intro t
    rw [prod_univ_sum]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_inf', mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
      OMA.S_mo_368806.allowed]
    exact ⟨fun h j k hk i => h k hk j i, fun h k hk j i => h j k hk i⟩
  simp only [h2]
  rw [Finset.sum_coe_sort ((OMA.S_mo_368806.starts n l).powerset.filter (·.Nonempty))
    (fun S => (-1 : ℤ) ^ (S.card + 1) • ∏ j : Fin n, ∑ a ∈ OMA.S_mo_368806.allowed w S j, p a)]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp [zsmul_eq_mul]
