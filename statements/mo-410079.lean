import Mathlib
/-! # Fundamental invariants as neural network inputs
https://mathoverflow.net/questions/410079
-/
namespace OMA.S_mo_410079
abbrev V := Fin 4 → ℝ
noncomputable def E (x : V) : V := ![x 0+x 1+x 2+x 3, x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3, x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3, x 0*x 1*x 2*x 3]
theorem main : ∀ f : V → ℝ, Continuous f → (∀ (p : Equiv.Perm (Fin 4)) x, f (x ∘ p) = f x) → ∀ K : Set V, IsCompact K → ∃ g : (E '' K) → ℝ, Continuous g ∧ ∀ (x : V) (hx : x ∈ K), g ⟨E x, Set.mem_image_of_mem E hx⟩ = f x := by sorry
end OMA.S_mo_410079
