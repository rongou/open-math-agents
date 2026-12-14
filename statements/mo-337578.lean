import Mathlib

/-! Source: https://mathoverflow.net/questions/337578 -/

namespace OMA.S_mo_337578

/-- On the discrete union of copies of Spec ℚ, restriction to each component
evaluates each section of a tensor power of the trivial line bundle
at that component. Direct sums on a discrete space are computed
componentwise, so the right side allows the support in the tensor
degree to vary from component to component. -/
noncomputable def componentComparison (s : ℕ →₀ (ℕ → ℚ)) (component : ℕ) : ℕ →₀ ℚ :=
  s.mapRange (fun f => f component) rfl

/-- For the disjoint union of countably many copies of the spectrum of a field and its trivial line bundle, the canonical direct-image comparison for the sum of tensor powers fails. -/
theorem main : ¬ Function.Surjective componentComparison := by sorry

end OMA.S_mo_337578
