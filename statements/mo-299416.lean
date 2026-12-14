import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Complex.Basic

/-!
# Dual of the space of all bounded holomorphic functions: quotient characterization `Y* ≃ₗᵢ X* / Y^⊥`

Source: https://mathoverflow.net/questions/299416
Credit: @yhay81

The question asks for a description of the dual space `(H^∞(𝔹))^*` of bounded holomorphic
functions on the open unit ball `𝔹 ⊂ ℂ^n`. As explained in the answer, viewing
`H^∞(𝔹)` as a subspace of `L^∞`, the dual of any subspace `Y` of a complex normed space `X`
is isometrically isomorphic to the quotient `X^* / Y^⊥` of the dual `X^*` by the
annihilator `Y^⊥ = {f ∈ X^* | ∀ y ∈ Y, f y = 0}`.

We formalize this general Banach-space duality theorem over `ℂ`:
1. The annihilator `annihilator Y = {f : StrongDual ℂ X | ∀ y : Y, f y = 0}` is a closed
   subspace of `StrongDual ℂ X`.
2. The restriction map `res : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ Y` (`f ↦ f ∘ Y.subtypeL`)
   is surjective with kernel `annihilator Y`.
3. `res` descends to an isometric linear equivalence
   `(StrongDual ℂ X ⧸ annihilator Y) ≃ₗᵢ[ℂ] StrongDual ℂ Y` (making
   `(H^∞)^* ≅ (L^∞)^* / (H^∞)^⊥` exact as an isometry of Banach spaces).
-/

namespace OMA.S_mo_299416

/-- The annihilator `Y^⊥ = {f ∈ X^* | ∀ y ∈ Y, f y = 0}` of a subspace `Y ≤ X` inside
the continuous dual `StrongDual ℂ X`. -/
def annihilator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (Y : Submodule ℂ X) :
    Submodule ℂ (StrongDual ℂ X) where
  carrier := {f : StrongDual ℂ X | ∀ y : Y, f y = 0}
  add_mem' {f g} hf hg y := by simp [hf y, hg y]
  zero_mem' y := by simp
  smul_mem' c {f} hf y := by simp [hf y]

/-- The restriction linear map `X^* → Y^*` given by precomposition with `Y.subtypeL`. -/
noncomputable def restrictDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (Y : Submodule ℂ X) :
    StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ Y where
  toFun f := f.comp Y.subtypeL
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp

theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (Y : Submodule ℂ X),
      IsClosed (annihilator Y : Set (StrongDual ℂ X)) ∧
      Function.Surjective (restrictDual Y) ∧
      LinearMap.ker (restrictDual Y) = annihilator Y ∧
      ∃ Φ : (StrongDual ℂ X ⧸ annihilator Y) ≃ₗᵢ[ℂ] StrongDual ℂ Y,
        ∀ f : StrongDual ℂ X, Φ (Submodule.Quotient.mk f) = restrictDual Y f := by
  sorry

end OMA.S_mo_299416
