import Mathlib
/-!
# Group Latin squares are isotopic to their transposes
As a recognizable class for the question, every group multiplication
table is a Latin square isotopic to its transpose: invert the row labels,
the column labels, and the symbols. The statement works for all groups,
so it applies in particular to finite group tables.
Source: https://mathoverflow.net/questions/266521
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_266521

theorem main : ∀ (G : Type) [Group G],
  (∀ a : G, Function.Bijective (fun b : G => a*b) ∧
    Function.Bijective (fun b : G => b*a)) ∧
  ∃ (row col sym : Equiv.Perm G), ∀ a b : G,
    sym (a*b) = col b * row a := by sorry
end OMA.S_mo_266521