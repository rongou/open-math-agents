import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Basic

/-! # Disproof: The characteristic cycle map on K₀(Perv(ℂ*)) is not injective
Source: https://mathoverflow.net/questions/345287

The question asks whether the characteristic cycle map from the Grothendieck
group `K₀(Perv(X))` of complex perverse sheaves on a smooth irreducible complex
variety `X` to the free abelian group of Lagrangian conic cycles in `T^* X` is
injective. As pointed out in the comments, it is not injective even on `X = ℂ*`:
rank-1 local systems `L_λ` (`λ ∈ ℂˣ`, corresponding to 1-dimensional
representations of `π₁(ℂ*) = ℤ` with monodromy `λ`) generate the free abelian
group `K₀(Loc(ℂ*)) ≅ ℂˣ →₀ ℤ` (since `L_λ` for distinct `λ ∈ ℂˣ` are pairwise
non-isomorphic simple perverse sheaves), yet every `L_λ` has the same
characteristic cycle `1 · [T^*_{ℂ*} ℂ*]`, so the characteristic cycle map
`ccMap : (ℂˣ →₀ ℤ) →+ ℤ` (`∑ c_λ [L_λ] ↦ ∑ c_λ`) is not injective.

We formalize the claim that `ccMap` is injective (equivalently, that
characteristic cycles distinguish classes in `K₀(Loc(ℂ*))`) and disprove it in
`OMA.disproof` using the trivial and sign local systems `L_1` and `L_{-1}`.

Credit: @yhay81
-/

namespace OMA.S_mo_345287

/-- The characteristic cycle map `K₀(Loc(ℂ*)) → ℤ · [T^*_{ℂ*} ℂ*]` on the
Grothendieck group `ℂˣ →₀ ℤ` of finite-dimensional complex local systems on `ℂ*`
(indexed by monodromy eigenvalues `λ ∈ ℂˣ`), sending each rank-1 local system
`[L_λ]` to its rank `1`. -/
noncomputable def ccMap : (ℂˣ →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (fun _ : ℂˣ => AddMonoidHom.id ℤ)

theorem main : Function.Injective ccMap := by
  sorry

end OMA.S_mo_345287
