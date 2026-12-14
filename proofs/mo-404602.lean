import OMAStatements.S_mo_404602
import Mathlib

/-- Sign of a Boolean. -/
def OMA.sg (b : Bool) : ℤ := if b then 1 else -1

/-- A normalised sign row coded by three Booleans. -/
def OMA.row (c : Bool × Bool × Bool) : Fin 4 → ℤ := ![1, OMA.sg c.1, OMA.sg c.2.1, OMA.sg c.2.2]

set_option maxRecDepth 1000000 in
open OMA.S_mo_404602 in
-- Finite search over the 8^4 coded matrices.
theorem OMA.fin_search : ∀ c : Fin 4 → Bool × Bool × Bool,
    (∀ i j, i ≠ j → ∑ k, OMA.row (c i) k * OMA.row (c j) k = 0) →
    Finset.univ.image (fun i => OMA.row (c i)) = rows₁ ∨
      Finset.univ.image (fun i => OMA.row (c i)) = rows₂ := by
  unfold rows₁ rows₂
  decide +kernel

open OMA.S_mo_404602 in
theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X h1 h0 horth
  have hX : X = fun i => OMA.row (decide (X i 1 = 1), decide (X i 2 = 1), decide (X i 3 = 1)) := by
    funext i k
    fin_cases k
    · simpa [OMA.row] using h0 i
    · rcases h1 i 1 with h | h <;> simp [OMA.row, OMA.sg, h]
    · rcases h1 i 2 with h | h <;> simp [OMA.row, OMA.sg, h]
    · rcases h1 i 3 with h | h <;> simp [OMA.row, OMA.sg, h]
  have := OMA.fin_search (fun i => (decide (X i 1 = 1), decide (X i 2 = 1), decide (X i 3 = 1)))
    (by
      intro i j hij
      have h := horth i j hij
      rw [hX] at h
      exact h)
  rw [hX]
  exact this
