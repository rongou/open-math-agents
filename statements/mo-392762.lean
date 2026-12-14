import Mathlib
/-! # Bound on covering number for overparametrized manifold
https://mathoverflow.net/questions/392762

No prefactor independent of the parameter count can suffice, even at L = ε = 1
and for an image equal to an open interval (a one-dimensional manifold). The
real output metric is the uniform metric on scalar constant functions. -/
namespace OMA.S_mo_392762
abbrev Box (d : ℕ) := Fin d → Set.Ico (0 : ℝ) (2 * Real.pi)
def oneDist {d : ℕ} (x y : Box d) : ℝ := ∑ i, |(x i : ℝ) - (y i : ℝ)|
theorem main : ∀ N : ℕ, 0 < N → ∃ f : Box (N + 1) → ℝ,
    (∀ x y, dist (f x) (f y) ≤ oneDist x y) ∧
    Set.range f = Set.Ioo (-(2 * Real.pi)) (2 * Real.pi * N) ∧
    ∀ S : Finset ℝ, (∀ z ∈ Set.range f, ∃ c ∈ S, dist z c ≤ 1) → N < S.card := by sorry
end OMA.S_mo_392762
