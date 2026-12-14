import Mathlib

/-! How many linear matroids are transversal? https://mathoverflow.net/questions/446097
A lower bound on the number of labelled transversal matroids on r+s points, obtained already among presentations with r slots. -/
namespace OMA.S_mo_446097

def system {E : Type} {k : ℕ} (R : E → Fin k → Prop) : Set (Set E) :=
  {X | ∃ f : E → Fin k, Set.InjOn f X ∧ ∀ x ∈ X, R x (f x)}

def Transversal {E : Type} (S : Set (Set E)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ R : E → Fin k → Prop, system R = S

theorem main : ∀ r s : ℕ, 0 < r → 0 < s →
  2 ^ (r * s) ≤ Nat.card {S : Set (Set (Fin r ⊕ Fin s)) // Transversal S} := by sorry
end OMA.S_mo_446097
