import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1
import Mathlib

-- Source: reductions/LatinTableau.SimpleGraph.LatinTableauConjecture.R1.H2.R1.lean
namespace OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1

open SimpleGraph

private def Overhang (μ : YoungDiagram) : Prop :=
  2 ≤ μ.rowLen 1 ∧ μ.rowLen 1 < μ.rowLen 0 ∧
  (∀ j, μ.rowLen 1 ≤ j → j < μ.rowLen 0 → μ.colLen j = 1)

def H1 : Prop := ∀ (μ : YoungDiagram), Overhang μ →
  (∀ i, 1 ≤ i → i < μ.colLen 0 → μ.rowLen i = μ.rowLen 1) →
  μ.toSimpleGraph.CDSColorable

def H2 : Prop := ∀ (μ : YoungDiagram), Overhang μ →
  (∃ i, 2 ≤ i ∧ i < μ.colLen 0 ∧ 0 < μ.rowLen i ∧ μ.rowLen i < μ.rowLen 1) →
  μ.toSimpleGraph.CDSColorable

theorem main : H1 → H2 → OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1.H2 := by
  intro flat step μ sq shorter _
  have shape : Overhang μ := by
    refine ⟨YoungDiagram.mem_iff_lt_rowLen.mp sq, shorter, ?_⟩
    intro j hj hj'
    have pos : 0 < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr hj')
    have upper : ¬ 1 < μ.colLen j := fun h =>
      (not_lt_of_ge hj) (YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr h))
    omega
  by_cases all : ∀ i, 1 ≤ i → i < μ.colLen 0 → μ.rowLen i = μ.rowLen 1
  · exact flat μ shape all
  push Not at all
  obtain ⟨i,hi,hi',hne⟩ := all
  have hne1 : i ≠ 1 := by rintro rfl; exact hne rfl
  have pos : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr hi')
  exact step μ shape ⟨i, by omega, hi', pos, lt_of_le_of_ne (μ.rowLen_anti 1 i hi) hne⟩

end OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R1_H2_R1_H2_R1
