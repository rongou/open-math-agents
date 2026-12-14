import OMAStatements.S_mo_447278
import Mathlib

/-- Computable table of the first `n` Bernoulli numbers (B_1 = +1/2 convention), built from the recurrence. -/
def OMA.bl : ℕ → List ℚ
  | 0 => []
  | n + 1 => OMA.bl n ++
      [1 - ∑ k ∈ Finset.range n, (n.choose k : ℚ) / ((n : ℚ) - k + 1) * (OMA.bl n).getD k 0]

theorem OMA.bl_eq (n : ℕ) : OMA.bl n = (List.range n).map bernoulli' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OMA.bl, ih, List.range_succ, List.map_append, List.map_singleton, bernoulli'_def n]
    congr 3
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    simp [List.getD_eq_getElem?_getD, hk']

set_option maxRecDepth 100000 in
open OMA.S_mo_447278 in
-- Kernel evaluation of both sides for n = 0..30.
theorem OMA.table_check : ∀ n : Fin 31,
    (OMA.bl 31).getD n.val 0 = ((∑ k ∈ Finset.range (n.val + 1), (-1 : ℤ) ^ k * (T n.val k : ℤ) : ℤ) : ℚ) /
      (((Finset.range (n.val + 1)).lcm fun k => k + 1 : ℕ) : ℚ) := by
  decide +kernel

open OMA.S_mo_447278 in
theorem OMA.solution : type_of% @OMA.S_mo_447278.main := by
  intro n hn
  have h := OMA.table_check ⟨n, by omega⟩
  rw [OMA.bl_eq] at h
  simp only [List.getD_eq_getElem?_getD] at h
  rw [← h]
  simp [show n < 31 by omega]
