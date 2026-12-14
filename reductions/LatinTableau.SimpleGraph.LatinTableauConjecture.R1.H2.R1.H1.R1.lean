import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1
import Mathlib

-- Source: reductions/LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.lean
namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1

open SimpleGraph

private def TopBlock (μ : YoungDiagram) (h : ℕ) : Prop :=
  2 ≤ h ∧ 2 ≤ μ.rowLen 0 ∧ h < μ.colLen 0 ∧
  0 < μ.rowLen h ∧ μ.rowLen h < μ.rowLen 0 ∧
  ∀ i, i < h → μ.rowLen i = μ.rowLen 0

def H1 : Prop := ∀ (μ : YoungDiagram) (h : ℕ), TopBlock μ h →
  (∀ i, h ≤ i → i < μ.colLen 0 → μ.rowLen i = μ.rowLen h) →
  μ.toSimpleGraph.CDSColorable

def H2 : Prop := ∀ (μ : YoungDiagram) (h : ℕ), TopBlock μ h →
  (∃ i, h ≤ i ∧ i < μ.colLen 0 ∧ μ.rowLen i < μ.rowLen h) →
  μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1.H1 := by
  intro two more μ hs he hn
  have wide : 1 < μ.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp hs
  let j := μ.rowLen 0 - 1
  let h := μ.colLen j
  have hj : j < μ.rowLen 0 := by unfold j; omega
  have hh : 1 < h := YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr (show j < μ.rowLen 1 by rw [he]; exact hj))
  have full (i : ℕ) (hi : i < h) : μ.rowLen i = μ.rowLen 0 := by
    have lower : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr hi)
    have := μ.rowLen_anti 0 i (Nat.zero_le _)
    unfold j at lower
    omega
  have tailRow : h < μ.colLen 0 := by
    by_contra bad
    apply hn
    refine ⟨h, μ.rowLen 0, ?_⟩
    rintro ⟨i,k⟩
    change (i,k) ∈ μ ↔ i < h ∧ k < μ.rowLen 0
    constructor
    · intro mem
      have hi : i < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp
        (μ.up_left_mem (le_refl i) (Nat.zero_le k) mem)
      have hk : k < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp mem
      exact ⟨by omega, lt_of_lt_of_le hk (μ.rowLen_anti 0 i (Nat.zero_le _))⟩
    · rintro ⟨hi,hk⟩
      apply YoungDiagram.mem_iff_lt_rowLen.mpr
      rwa [full i hi]
  have last : ¬ j < μ.rowLen h := by
    intro ha
    have : h < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr ha)
    exact lt_irrefl h this
  have short : μ.rowLen h < μ.rowLen 0 := lt_of_le_of_lt (not_lt.mp last) hj
  have pos : 0 < μ.rowLen h := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr tailRow)
  have block : TopBlock μ h := ⟨hh, by omega, tailRow, pos, short, full⟩
  by_cases further : ∃ i, h ≤ i ∧ i < μ.colLen 0 ∧ μ.rowLen i < μ.rowLen h
  · exact more μ h block further
  · apply two μ h block
    intro i hi hi'
    exact le_antisymm (μ.rowLen_anti h i hi)
      (not_lt.mp fun lt => further ⟨i,hi,hi',lt⟩)

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H1_R1
