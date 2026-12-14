import Mathlib

/-! Puncturing a curve and étale fundamental groups
https://mathoverflow.net/questions/285933

Via Riemann existence, finite monodromies of a once-punctured complex curve of genus g are tuples of 2g permutations, and the local inertia acts by the product of their commutators (up to conjugacy and orientation). -/
namespace OMA.S_mo_285933

def comm {G : Type} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

theorem main : ∀ g : ℕ, 0 < g → ∃ (d : ℕ) (a b : Fin g → Equiv.Perm (Fin d)),
    (List.ofFn fun k => comm (a k) (b k)).prod ≠ 1 := by sorry
end OMA.S_mo_285933
