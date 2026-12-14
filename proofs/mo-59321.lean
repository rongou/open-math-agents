import OMAStatements.S_mo_59321
import Mathlib

/-!
Group the cells by row and sum each arithmetic progression by induction. Swapping the coordinates negates every summand.
-/

open OMA.S_mo_59321 in
theorem OMA.solution : type_of% @OMA.S_mo_59321.main := by
  have rows (ν : YoungDiagram) : cutAndJoinEigenvalue ν =
      2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - (b.1 : ℤ)) := by
    have hs : ∀ b ∈ ν.cells, Prod.fst b ∈ Finset.range (ν.colLen 0) := by
      rintro ⟨i,j⟩ h
      exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
        (ν.up_left_mem (le_refl i) (Nat.zero_le j) h))
    unfold cutAndJoinEigenvalue
    rw [← Finset.sum_fiberwise_of_maps_to hs, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = 2 * ∑ b ∈ ν.row i, ((b.2 : ℤ) - (b.1 : ℤ))
    rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
    generalize ν.rowLen i = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  intro ν
  refine ⟨rows ν, ?_⟩
  rw [rows, rows, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_bij' (fun b _ => b.swap) (fun b _ => b.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro b hb
    exact YoungDiagram.mem_transpose.mp hb
  · intro b hb
    exact YoungDiagram.mem_transpose.mpr hb
  · intro b _
    simp
