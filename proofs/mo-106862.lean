import OMAStatements.S_mo_106862
import Mathlib

namespace OMA.P_mo_106862

open OMA.S_mo_106862

def P0 : List (List (ℤ × ℕ × ℕ)) :=
  [[(1, 1, 0), (-2, 0, 0)], [(-1, 1, 0), (3, 0, 0)], [(1, 0, 1)], [(-1, 0, 1), (1, 0, 0)]]

theorem set_eq : semialgSet P0 = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [semialgSet, P0, evalPoly2, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Set.mem_prod, Set.mem_Icc]
  norm_num
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, h3, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, h3, by linarith⟩

theorem vol_eq : MeasureTheory.volume (semialgSet P0) = 1 := by
  rw [set_eq, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  norm_num

theorem cover_empty : truncatedGridCover (semialgSet P0) 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  simp only [truncatedGridCover, Set.mem_iUnion, Finset.mem_Ico] at hz
  obtain ⟨i, hi, j, hj, ⟨w, hw1, hw2⟩, -⟩ := hz
  rw [set_eq] at hw1
  have hx := hw1.1.1
  have hx2 := hw2.1.2
  have hi2 : i + 1 ≤ 1 := by
    have := hi.2
    norm_num at this
    omega
  have hi3 : ((i + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hi2
  simp only [Nat.cast_one, div_one] at hx2
  linarith

end OMA.P_mo_106862

/-- Counterexample: the unit box [2,3]×[0,1] has volume 1 but misses [-1,1]², so the k = 1 truncated cover is empty. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := by
  intro h
  have h1 := h OMA.P_mo_106862.P0 (by rw [OMA.P_mo_106862.vol_eq]; exact ENNReal.one_lt_top) 1 le_rfl
  rw [OMA.P_mo_106862.vol_eq, OMA.P_mo_106862.cover_empty, MeasureTheory.measure_empty] at h1
  exact absurd h1 (by norm_num)
