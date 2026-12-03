import Mathlib

/-!
# Is there a tensor norm that preserves Rosenthal Banach spaces?

Source: https://mathoverflow.net/questions/162460
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_162460

open scoped BigOperators TensorProduct

/-- A bundled real Banach space. -/
structure BanachSpace where
  carrier : Type
  [instNormedAddCommGroup : NormedAddCommGroup carrier]
  [instNormedSpace : NormedSpace ℝ carrier]
  [instCompleteSpace : CompleteSpace carrier]

instance (E : BanachSpace) : NormedAddCommGroup E.carrier := E.instNormedAddCommGroup
instance (E : BanachSpace) : NormedSpace ℝ E.carrier := E.instNormedSpace
instance (E : BanachSpace) : CompleteSpace E.carrier := E.instCompleteSpace

instance : CoeSort BanachSpace Type := ⟨BanachSpace.carrier⟩

/-- The canonical pairing `TensorProduct ℝ E F →ₗ[ℝ] ℝ` induced by `(f, g) ∈ E* × F*`,
sending `x ⊗ₜ y ↦ f x * g y`. -/
def dualPair {E F : BanachSpace} (f : StrongDual ℝ E) (g : StrongDual ℝ F) :
    TensorProduct ℝ E F →ₗ[ℝ] ℝ :=
  TensorProduct.lift <|
    LinearMap.mk₂ ℝ (fun x y => f x * g y)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [mul_left_comm])

/-- A (finitely generated, uniform, reasonable) tensor norm `α` in Grothendieck's sense assigns
to every pair of real Banach spaces `(E, F)` a norm on `E ⊗_ℝ F` satisfying:
- reasonable crossnorm bounds `ε ≤ α ≤ π`,
- the metric mapping property `α((S ⊗ T)(u)) ≤ ‖S‖ * ‖T‖ * α(u)`,
- finite generation from finite-dimensional subspaces. -/
structure TensorNorm where
  norm : ∀ (E F : BanachSpace), TensorProduct ℝ E F → ℝ
  norm_nonneg : ∀ E F u, 0 ≤ norm E F u
  norm_eq_zero : ∀ E F u, norm E F u = 0 ↔ u = 0
  norm_add_le : ∀ E F u v, norm E F (u + v) ≤ norm E F u + norm E F v
  norm_smul : ∀ E F (c : ℝ) u, norm E F (c • u) = |c| * norm E F u
  norm_tmul_le : ∀ (E F : BanachSpace) (x : E) (y : F), norm E F (x ⊗ₜ[ℝ] y) ≤ ‖x‖ * ‖y‖
  dual_le_norm : ∀ (E F : BanachSpace) (f : StrongDual ℝ E) (g : StrongDual ℝ F)
    (u : TensorProduct ℝ E F), |dualPair f g u| ≤ ‖f‖ * ‖g‖ * norm E F u
  map_le : ∀ (E₁ E₂ F₁ F₂ : BanachSpace) (S : E₁ →L[ℝ] E₂) (T : F₁ →L[ℝ] F₂)
    (u : TensorProduct ℝ E₁ F₁),
    norm E₂ F₂ (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤ ‖S‖ * ‖T‖ * norm E₁ F₁ u
  finitely_generated : ∀ (E F : BanachSpace) (u : TensorProduct ℝ E F),
    norm E F u = sInf {r : ℝ | ∃ (M : Submodule ℝ E) (N : Submodule ℝ F)
      (_ : FiniteDimensional ℝ M) (_ : FiniteDimensional ℝ N)
      (v : TensorProduct ℝ M N),
      TensorProduct.map M.subtype N.subtype v = u ∧
      norm ⟨M⟩ ⟨N⟩ v = r}

/-- A normed space `(V, n)` (or equivalently its Banach space completion) contains an isomorphic
copy of `ℓ₁` if there is a sequence `(u_k)` in `V` equivalent to the unit vector basis of `ℓ₁`. -/
def ContainsEll1 {V : Type*} [AddCommGroup V] [Module ℝ V] (n : V → ℝ) : Prop :=
  ∃ (u : ℕ → V) (c C : ℝ), 0 < c ∧ 0 < C ∧
    ∀ (s : Finset ℕ) (a : ℕ → ℝ),
      c * (∑ i ∈ s, |a i|) ≤ n (∑ i ∈ s, a i • u i) ∧
      n (∑ i ∈ s, a i • u i) ≤ C * (∑ i ∈ s, |a i|)

/-- A Banach space is Rosenthal if it does not contain an isomorphic copy of `ℓ₁`. -/
def IsRosenthal (E : BanachSpace) : Prop :=
  ¬ ContainsEll1 (fun x : E => ‖x‖)

/-- Is there a tensor norm `α` such that the Banach tensor product `E ⊗_α F` is Rosenthal
whenever `E` and `F` are Rosenthal Banach spaces? -/
theorem main :
    ∃ α : TensorNorm,
      ∀ E F : BanachSpace, IsRosenthal E → IsRosenthal F →
        ¬ ContainsEll1 (α.norm E F) := by
  sorry

end OMA.S_mo_162460
