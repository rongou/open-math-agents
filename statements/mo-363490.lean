import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Prod

/-!
# Equivariant decomposition of alternating bilinear forms on a direct sum

Source: https://mathoverflow.net/questions/363490
Credit: @yhay81

The question asks how to compute the Galois action on `H^2_et(A, Q_l)` for the
Weil restriction `A = Res_{K/Q}(E)` of an elliptic curve `E` over a quadratic
field `K/Q`. As noted in the first comment, `H^1(A)` is the induced
representation (restricting over `K` to `V ⊕ U` where `V = H^1(E)` and
`U = H^1(E_bar)`), and `H^2(A) = Λ^2 H^1(A)`.

We formalize the canonical `H`-equivariant `R`-linear isomorphism for the dual
exterior square `(Λ^2(V × U))*` (modeled as alternating `R`-bilinear forms on
`V × U`) over any commutative ring `R`, any `R`-modules `V, U`, and any group
`H` acting `R`-linearly on `V` and `U`:
  `Alt^2(V × U) ≃ₗ[R] Alt^2(V) × (V →ₗ[R] U →ₗ[R] R) × Alt^2(U)`,
sending `ω` to `(ω|_{V×V}, (v, u) ↦ ω((v, 0), (0, u)), ω|_{U×U})`, together
with `H`-equivariance under the pullback action.
-/

namespace OMA.S_mo_363490

/-- The `R`-submodule of alternating bilinear forms `M × M → R`. -/
def altBilin (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] :
    Submodule R (M →ₗ[R] M →ₗ[R] R) where
  carrier := {f | ∀ x : M, f x x = 0}
  add_mem' {f g} hf hg x := by
    change f x x + g x x = 0
    rw [hf x, hg x, add_zero]
  zero_mem' x := rfl
  smul_mem' r {f} hf x := by
    change r * f x x = 0
    rw [hf x, mul_zero]

/-- Pullback of an alternating bilinear form along an `R`-linear map. -/
def pullbackAlt {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (g : M →ₗ[R] M) (f : altBilin R M) : altBilin R M :=
  ⟨{ toFun := fun x =>
       { toFun := fun y => f.1 (g x) (g y)
         map_add' := fun y₁ y₂ => by simp
         map_smul' := fun r y => by simp }
     map_add' := fun x₁ x₂ => by ext y; simp
     map_smul' := fun r x => by ext y; simp },
   fun x => f.2 (g x)⟩

/-- Pullback of a bilinear form `V × U → R` along linear maps on `V` and `U`. -/
def pullbackBil {R : Type} [CommRing R]
    {V : Type} [AddCommGroup V] [Module R V]
    {U : Type} [AddCommGroup U] [Module R U]
    (gV : V →ₗ[R] V) (gU : U →ₗ[R] U) (β : V →ₗ[R] U →ₗ[R] R) : V →ₗ[R] U →ₗ[R] R where
  toFun v :=
    { toFun := fun u => β (gV v) (gU u)
      map_add' := fun u₁ u₂ => by simp
      map_smul' := fun r u => by simp }
  map_add' v₁ v₂ := by ext u; simp
  map_smul' r v := by ext u; simp

theorem main :
    ∀ (R : Type) [CommRing R]
      (V : Type) [AddCommGroup V] [Module R V]
      (U : Type) [AddCommGroup U] [Module R U]
      (H : Type) (ρV : H → (V →ₗ[R] V)) (ρU : H → (U →ₗ[R] U)),
      ∃ e : altBilin R (V × U) ≃ₗ[R]
          altBilin R V × (V →ₗ[R] U →ₗ[R] R) × altBilin R U,
        (∀ ω v₁ v₂, (e ω).1.1 v₁ v₂ = ω.1 (v₁, 0) (v₂, 0)) ∧
        (∀ ω v u, (e ω).2.1 v u = ω.1 (v, 0) (0, u)) ∧
        (∀ ω u₁ u₂, (e ω).2.2.1 u₁ u₂ = ω.1 (0, u₁) (0, u₂)) ∧
        (∀ h ω,
          e (pullbackAlt (LinearMap.prodMap (ρV h) (ρU h)) ω) =
            (pullbackAlt (ρV h) (e ω).1,
             pullbackBil (ρV h) (ρU h) (e ω).2.1,
             pullbackAlt (ρU h) (e ω).2.2)) := by
  sorry

end OMA.S_mo_363490
