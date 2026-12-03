import Mathlib
/-! # In Search of a Kruskal–Katona Theorem for Sets Containing a Transversal
https://mathoverflow.net/questions/492637 -/
namespace OMA.S_mo_492637
open Finset

def hits {n r : ℕ} (c : Fin n → Fin r) (s : Finset (Fin n)) : Prop := ∀ i, ∃ x ∈ s, c x = i

noncomputable def sh {n r : ℕ} (c : Fin n → Fin r) (k : ℕ) (F : Finset (Finset (Fin n))) := by
  classical
  exact (univ.powersetCard (k-1)).filter (fun t => hits c t ∧ ∃ s ∈ F, t ⊆ s)

theorem main : ∀ (n k r : ℕ) (c : Fin n → Fin r), Function.Surjective c → 0 < r → 0 < k → k ≤ n → ∀ F : Finset (Finset (Fin n)), F.Nonempty → (∀ s ∈ F, s.card = k ∧ hits c s) → F.card * (k-r) ≤ (sh c k F).card * (n-k+1) := by sorry
end OMA.S_mo_492637
