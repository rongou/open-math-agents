import Mathlib
/-! # Proving convergence of modified ALS for non-negative matrix factorization
https://mathoverflow.net/questions/277180 -/
namespace OMA.S_mo_277180
abbrev M (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ
abbrev Nonneg {a b : ℕ} (A : M a b) : Prop := ∀ i j, 0 ≤ A i j
noncomputable def clip {a b} (A : M a b) : M a b := fun i j => max (A i j) 0
def LS {a b k} (X : M a b) (T : M a k) (Q : M b k) : Prop := Q * (T.transpose * T) = X.transpose * T
 def critical {a b k} (X : M a b) (T : M a k) (P : M b k) : Prop := ∀ i j, let g := (P * (T.transpose * T) - X.transpose * T) i j; 0 ≤ g ∧ P i j * g = 0
theorem main : ∀ (m n k : ℕ), 0 < m → 0 < n → 0 < k → ∀ (X : M m n) (T : ℕ → M m k) (Q : ℕ → M n k) (R : ℕ → M m k), Nonneg X → Nonneg (T 0) → (∀ s, LS X (T s) (Q s) ∧ LS X.transpose (clip (Q s)) (R s) ∧ T (s+1) = clip (R s)) → (∃ s, Nonneg (Q s) ∨ Nonneg (R s)) ∨ ∃ A B, Filter.Tendsto T Filter.atTop (nhds A) ∧ Filter.Tendsto (fun s => clip (Q s)) Filter.atTop (nhds B) ∧ critical X A B ∧ critical X.transpose B A := by sorry
end OMA.S_mo_277180
