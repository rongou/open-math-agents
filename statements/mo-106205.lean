import Mathlib

/-! # Existence (or non) of definable ultrafilters
https://mathoverflow.net/questions/106205 -/

namespace OMA.S_mo_106205

open Filter

def action (U : Ultrafilter ℕ) (A : Set ℕ) : Set ℕ :=
  {j | {i | Nat.pair i j ∈ A} ∈ U}

/-- An arithmetic formula with free set variables A and B: each column is
 eventually constantly equal to its proposed answer. Nat.pair is arithmetic. -/
def phi (A B : Set ℕ) : Prop :=
  ∀ j, ∃ N : ℕ, ∀ i ≥ N, (Nat.pair i j ∈ A ↔ j ∈ B)

theorem main : ∃ C : Set (Set ℕ), (∀ k : ℕ, ({k} : Set ℕ) ∈ C) ∧
    ∀ U : Ultrafilter ℕ, (∀ k : ℕ, ({k} : Set ℕ) ∉ U) →
      action U '' C = C ∧ ∀ A ∈ C, ∀ B ∈ C, action U A = B ↔ phi A B := by sorry

end OMA.S_mo_106205
