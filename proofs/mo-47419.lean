import OMAStatements.S_mo_47419
import Mathlib

/-!
Poonen's family `𝒜³` on `{0, …, 8}`: counterexample to a naive union-closed conjecture variant.
-/

def fam : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {3, 4, 5, 6, 7}, {3, 4, 5, 6, 8}, {3, 4, 5, 7, 8}, {3, 4, 6, 7, 8},
    {3, 5, 6, 7, 8}, {4, 5, 6, 7, 8}, {0, 3, 5, 6, 7, 8}, {0, 4, 5, 6, 7, 8},
    {1, 3, 4, 5, 7, 8}, {1, 3, 4, 6, 7, 8}, {2, 3, 4, 5, 6, 7}, {2, 3, 4, 5, 6, 8},
    {3, 4, 5, 6, 7, 8}, {0, 3, 4, 5, 6, 7, 8}, {1, 3, 4, 5, 6, 7, 8}, {2, 3, 4, 5, 6, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 6, 8}, {0, 1, 2, 3, 4, 5, 7, 8},
    {0, 1, 2, 3, 4, 6, 7, 8}, {0, 1, 2, 3, 5, 6, 7, 8}, {0, 1, 2, 4, 5, 6, 7, 8},
    {0, 1, 3, 4, 5, 6, 7, 8}, {0, 2, 3, 4, 5, 6, 7, 8}, {1, 2, 3, 4, 5, 6, 7, 8},
    {0, 1, 2, 3, 4, 5, 6, 7, 8}}

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_47419.main := by
  intro h
  have fam_closed : ∀ S ∈ fam, ∀ T ∈ fam, S ∪ T ∈ fam := by decide +kernel
  have fam_min : ∀ T ∈ fam, T.Nonempty → ({0, 1, 2} : Finset (Fin 9)).card ≤ T.card := by decide
  have fam_rare : ∀ x ∈ ({0, 1, 2} : Finset (Fin 9)),
      2 * (fam.filter (fun T => x ∈ T)).card < fam.card := by decide
  obtain ⟨x, hx, hle⟩ := h 9 fam fam_closed {0, 1, 2} (by decide) (by decide) fam_min
  have := fam_rare x hx
  omega

