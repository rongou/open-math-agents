import Mathlib

/-! # Estimating overshoot in spline interpolation
Source: https://mathoverflow.net/questions/201004

Write the space in basis coordinates, so its functions are the linear combinations
of `φ`. Invertibility of the collocation matrix expresses unisolvence. On any
compact domain (in particular a closed bounded interval), nodes can be chosen
so the bound holds at every point with C = n. The finite Pi norm on the right
is the maximum absolute nodal value.
-/
namespace OMA.S_mo_201004

def coll {n : ℕ} {X : Type*} [TopologicalSpace X] (φ : Fin n → C(X, ℝ))
    (t : Fin n → X) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun j i => φ j (t i))

def spline {n : ℕ} {X : Type*} [TopologicalSpace X] (φ : Fin n → C(X, ℝ))
    (c : Fin n → ℝ) (x : X) : ℝ := ∑ j, c j * φ j x

theorem main : ∀ (n : ℕ) (_ : 0 < n) (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (φ : Fin n → C(X, ℝ)), (∃ t, (coll φ t).det ≠ 0) →
    ∃ t : Fin n → X, (coll φ t).det ≠ 0 ∧ ∀ c x,
      |spline φ c x| ≤ (n : ℝ) * ‖fun i => spline φ c (t i)‖ := by sorry

end OMA.S_mo_201004
