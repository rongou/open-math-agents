import OMAStatements.S_arxiv_2007_00182
import Mathlib

/-!
# Signed differences on edges

The planar part asks for signs satisfying congruences around simple cycles.
The integration step makes no planarity or gap assumption.
-/

namespace OMA.R_arxiv_2007_00182_R1

open SimpleGraph OMA.S_arxiv_2007_00182
open scoped BigOperators

/-- Find an orientation with zero circulation modulo the girth. -/
def H1 : Prop :=
  ∀ m : ℕ, (m + 2).Prime → 5 ≤ m + 2 →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
      G.egirth = ((m + 2 : ℕ) : ℕ∞) →
      (∀ (v : V) (w : G.Walk v v), w.IsCycle → m + 2 < w.length →
        (m + 2) * (m + 2 - 2) < w.length) →
      ∃ d : V → V → Fin (m + 2),
        (∀ x y, G.Adj x y → d x y = -d y x) ∧
        (∀ x y, G.Adj x y → d x y = 1 ∨ d y x = 1) ∧
        ∀ (v : V) (w : G.Walk v v), w.IsCycle →
          ∑ i ∈ Finset.range w.length, d (w.getVert i) (w.getVert (i + 1)) = 0

/-- An antisymmetric labelling with zero integral on simple cycles is exact. -/
def H2 : Prop :=
  ∀ (m : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V)
    (d : V → V → Fin (m + 2)),
    (∀ x y, G.Adj x y → d x y = -d y x) →
    (∀ (v : V) (w : G.Walk v v), w.IsCycle →
      ∑ i ∈ Finset.range w.length, d (w.getVert i) (w.getVert (i + 1)) = 0) →
    ∃ f : V → Fin (m + 2), ∀ x y, G.Adj x y → f x - f y = d x y

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_00182.main := by
  intro signs integrate p hp h5 V inst G pl girth gap
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 2 := ⟨p - 2, by omega⟩
  obtain ⟨d, anti, unit, cycles⟩ := signs m hp h5 V G pl girth gap
  obtain ⟨f, hf⟩ := integrate m V G d anti cycles
  refine ⟨⟨f, ?_⟩⟩
  intro x y h
  apply cycleGraph_adj.mpr
  rw [hf x y h, hf y x h.symm]
  exact unit x y h

end OMA.R_arxiv_2007_00182_R1
