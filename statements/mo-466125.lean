import Mathlib
/-! # Spherical functions in the space of functions on real Grassmannians
https://mathoverflow.net/questions/466125

We test the requested realization on the Grassmannian. Continuous functions on the compact quotient are represented by right K-invariant continuous functions on O(n) (hence also L² functions). To be a function of the plane gE alone requires invariance under the full block stabilizer on the right. The assertion below expresses the requested existence of a nonzero K-fixed vector as a function on the Grassmannian in each irreducible submodule.
-/
namespace OMA.S_mo_466125
abbrev G (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ
def block {n : ℕ} (k : ℕ) (g : G n) : Prop := ∀ i j : Fin n, ¬ (i.val < k ↔ j.val < k) → g.val i j = 0
def special {n : ℕ} (k : ℕ) (g : G n) : Prop := block k g ∧ g.val.det = 1
def stable {n : ℕ} (V : Submodule ℝ (G n → ℝ)) : Prop := ∀ f ∈ V, ∀ a : G n, (fun x => f (a*x)) ∈ V
theorem main : ∀ (n k : ℕ), 0 < k → k < n → ∀ V : Submodule ℝ (G n → ℝ), V ≠ ⊥ → stable V → (∀ W ≤ V, stable W → W = ⊥ ∨ W = V) → (∀ f ∈ V, Continuous f ∧ ∀ a, special k a → ∀ x, f (x*a) = f x) → ∃ f ∈ V, f ≠ 0 ∧ (∀ a, special k a → ∀ x, f (a*x) = f x) ∧ (∀ a, block k a → ∀ x, f (x*a) = f x) := by sorry
end OMA.S_mo_466125
