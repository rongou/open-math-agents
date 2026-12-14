import OMAStatements.S_arxiv_2503_08975

-- Reduction arxiv-2503.08975.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_arxiv_2503_08975_R1

open OMA.S_arxiv_2503_08975

def H1 : Prop := Disjoint infinite finite

def H2 : Prop := Finset.Icc 1 191 \ (infinite ∪ finite) = remaining

def H3 : Prop := remaining.card = 30

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2503_08975.main := by
  intro h1 h2 h3
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3⟩

end OMA.R_arxiv_2503_08975_R1
