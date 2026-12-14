import OMAStatements.S_mo_441589
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Order.Interval.Finset.Nat

open OMA.S_mo_441589

theorem OMA.solution : type_of% @OMA.S_mo_441589.main := by
  intro μ i j hij
  have harm : armLen μ.transpose (j, i) = legLen μ (i, j) := by
    simp [armLen, legLen, YoungDiagram.rowLen_transpose]
  have hleg : legLen μ.transpose (j, i) = armLen μ (i, j) := by
    simp [armLen, legLen, YoungDiagram.colLen_transpose]
  have hhook : hookLen μ.transpose (j, i) = hookLen μ (i, j) := by
    simp only [hookLen, harm, hleg]
    omega
  have hge1 : 1 ≤ hookLen μ (i, j) := by
    simp only [hookLen]
    omega
  have hle : hookLen μ (i, j) ≤ μ.card := by
    have hj_lt : j < μ.rowLen i := μ.mem_iff_lt_rowLen.mp hij
    have hi_lt : i < μ.colLen j := μ.mem_iff_lt_colLen.mp hij
    let rowH : Finset (ℕ × ℕ) := (Finset.Ico j (μ.rowLen i)).image (fun k => (i, k))
    let colH : Finset (ℕ × ℕ) := (Finset.Ico (i + 1) (μ.colLen j)).image (fun r => (r, j))
    have hdisj : Disjoint rowH colH := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [rowH, colH, Finset.mem_image, Finset.mem_Ico] at hc1 hc2
      rcases hc1 with ⟨k, _, rfl⟩
      rcases hc2 with ⟨r, ⟨hr1, _⟩, hEq⟩
      have : r = i := congrArg Prod.fst hEq
      omega
    have hsub : rowH ∪ colH ⊆ μ.cells := by
      intro c hc
      rw [Finset.mem_union] at hc
      rcases hc with hc | hc
      · simp only [rowH, Finset.mem_image, Finset.mem_Ico] at hc
        rcases hc with ⟨k, ⟨_, hk2⟩, rfl⟩
        exact (μ.mem_cells _).mpr (μ.mem_iff_lt_rowLen.mpr hk2)
      · simp only [colH, Finset.mem_image, Finset.mem_Ico] at hc
        rcases hc with ⟨r, ⟨_, hr2⟩, rfl⟩
        exact (μ.mem_cells _).mpr (μ.mem_iff_lt_colLen.mpr hr2)
    have hrow_card : rowH.card = μ.rowLen i - j := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Ico]
    have hcol_card : colH.card = μ.colLen j - (i + 1) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Nat.card_Ico]
    have hcard : (rowH ∪ colH).card ≤ μ.card := by
      simpa [YoungDiagram.card] using Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hrow_card, hcol_card] at hcard
    simp only [hookLen, armLen, legLen]
    omega
  exact ⟨harm, hleg, hhook, hge1, hle⟩
