import Mathlib

/-! # “Geometric” proof of Kunneth formula
Source: https://mathoverflow.net/questions/389425

The necessary degree-zero case of the proposed de Rham decomposition on the
countable discrete smooth manifolds X = Y = ℕ. Here closed zero-forms are all
real functions, and there are no degree-zero coboundaries, so representation
of a class is equality of functions. External products are separated products.
-/
namespace OMA.S_mo_389425

theorem main : ∀ α : ℕ × ℕ → ℝ, ∃ (n : ℕ) (f g : Fin n → ℕ → ℝ),
    ∀ x y : ℕ, α (x,y) = ∑ k, f k x * g k y := by sorry

end OMA.S_mo_389425
