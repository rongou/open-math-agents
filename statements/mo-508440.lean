import Mathlib
/-! # Closing gap between lower and upper bounds
https://mathoverflow.net/questions/508440 -/
namespace OMA.S_mo_508440
open Finset
structure Game (S V : Type) [Fintype S] [Fintype V] where
  N : S → Finset V
  alloc : S → V → ℝ
  val : S → ℝ
  frac : S → ℝ
  pos : ∀ s v, 0 ≤ alloc s v
  off : ∀ s v, v ∉ N s → alloc s v = 0
  valpos : ∀ s, 0 ≤ val s
  bounds : ∀ s, frac s ∈ Set.Icc (0:ℝ) 1
variable {S V : Type} [Fintype S] [Fintype V] [DecidableEq V]
def original (g : Game S V) := ∀ s (A : Finset V), A ⊆ g.N s → g.frac s * (∑ v ∈ g.N s, g.alloc s v) ≤ (∑ v ∈ A, g.alloc s v) → g.val s ≤ ∑ v ∈ A, g.alloc s v
def stake (g : Game S V) (v : V) := ∑ s, g.alloc s v
def secure (g : Game S V) (w : V → ℝ) := ∀ (A : Finset V) (M : Finset S), (∀ s ∈ M, g.frac s * (∑ v ∈ g.N s, w v) ≤ ∑ v ∈ A ∩ g.N s, w v) → (∑ s ∈ M, g.val s) ≤ ∑ v ∈ A, w v
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ g : Game Bool (Option (Fin n)), original g ∧ (∃ s, g.N s = univ) ∧ (0 < ∑ v, stake g v) ∧ ∀ w, (∀ v, stake g v ≤ w v) → secure g w → ((n:ℝ) - ε) * (∑ v, stake g v) ≤ ∑ v, (w v - stake g v) := by sorry
end OMA.S_mo_508440
