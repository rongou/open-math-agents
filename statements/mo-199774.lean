import Mathlib.LinearAlgebra.PiTensorProduct

/-!
# Commuting diagonal and symmetric-group actions on tensor powers `V^{⊗ N}`

Source: https://mathoverflow.net/questions/199774 (question body).
Credit: @yhay81

The question begins from Schur–Weyl duality: `GL(V)` acts diagonally on the `N`-fold tensor
power `V^{⊗ N}`, and the symmetric group `S_N` acts by permuting the tensor factors, landing
in the centralizer of the diagonal action.

We formalize the `N`-fold tensor power as `PiTensorProduct R (fun _ : Fin N => V)`, the
diagonal action `diagAction g := PiTensorProduct.map (fun _ => g)` of `g : V →ₗ[R] V`, and
the permutation action `permAction σ := (PiTensorProduct.reindex R _ σ).toLinearMap` of
`σ : Equiv.Perm (Fin N)`. We state that `diagAction` is multiplicative, `permAction` defines
a group action of `Equiv.Perm (Fin N)`, and the two actions commute on `V^{⊗ N}`.

Not stated here: the full surjectivity/centralizer theorem of Schur–Weyl duality, Young
symmetrizers, or the Brauer-algebra analogue asked in the question.
-/

namespace OMA.S_mo_199774

/-- The `N`-fold tensor power `V^{⊗ N}` over `R`. -/
abbrev TensorPower (R V : Type) [CommSemiring R] [AddCommMonoid V] [Module R V] (N : ℕ) : Type :=
  PiTensorProduct R (fun _ : Fin N => V)

/-- The diagonal action of `g : V →ₗ[R] V` on `V^{⊗ N}`. -/
noncomputable def diagAction {R V : Type} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
    (g : V →ₗ[R] V) : TensorPower R V N →ₗ[R] TensorPower R V N :=
  PiTensorProduct.map (fun _ : Fin N => g)

/-- The coordinate-permutation action of `σ : Equiv.Perm (Fin N)` on `V^{⊗ N}`. -/
noncomputable def permAction {R V : Type} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) : TensorPower R V N →ₗ[R] TensorPower R V N :=
  (PiTensorProduct.reindex R (fun _ : Fin N => V) σ).toLinearMap

/-- On `V^{⊗ N}`, the diagonal action of `End_R(V)` and the permutation action of
`Equiv.Perm (Fin N)` are functorial (multiplicative/unital) and commute with each other. -/
theorem main :
    ∀ {R V : Type} [CommSemiring R] [AddCommMonoid V] [Module R V] (N : ℕ),
      (diagAction (R := R) (V := V) (N := N) LinearMap.id = LinearMap.id) ∧
      (∀ g₁ g₂ : V →ₗ[R] V,
        diagAction (N := N) (g₁.comp g₂) = (diagAction g₁).comp (diagAction g₂)) ∧
      (permAction (R := R) (V := V) (N := N) 1 = LinearMap.id) ∧
      (∀ σ τ : Equiv.Perm (Fin N),
        permAction (R := R) (V := V) (σ * τ) = (permAction σ).comp (permAction τ)) ∧
      (∀ (g : V →ₗ[R] V) (σ : Equiv.Perm (Fin N)),
        (diagAction g).comp (permAction σ) = (permAction σ).comp (diagAction g)) := by
  sorry

end OMA.S_mo_199774
