import Mathlib

/-!
# MathOverflow 169152: Pullbacks of C*-algebras (Pedersen Proposition 3.1)

Source: https://mathoverflow.net/questions/169152

Let `X`, `A`, `B`, `C` be complex C*-algebras (`NonUnitalCStarAlgebra`) and let
`α : A →⋆ₙₐ[ℂ] C`, `β : B →⋆ₙₐ[ℂ] C`, `γ : X →⋆ₙₐ[ℂ] A`, `δ : X →⋆ₙₐ[ℂ] B` be
*-homomorphisms forming a pullback diagram in the category of complex C*-algebras.

Following Proposition 3.1 of G. K. Pedersen, "Pullback and Pushout Constructions in
C*-Algebra Theory", let `A ⊕_C B = { (a, b) ∈ A × B | α a = β b }` be the canonical
pullback C*-algebra with coordinate projections `π_A` and `π_B`, and let
`σ : X → A ⊕_C B` be the canonical *-homomorphism `x ↦ (γ x, δ x)`. Then:
1. The unique mediating *-homomorphism `χ : A ⊕_C B → X` satisfies both `χ ∘ σ = id`
   and `σ ∘ χ = id`, so `σ` is a *-isomorphism.
2. (i) `ker γ ∩ ker δ = {0}`.
3. (ii) `γ(X) = α⁻¹(β(B))` and `δ(X) = β⁻¹(α(A))`.
4. (iii) `δ(ker γ) = ker β` and `γ(ker δ) = ker α`.
-/

namespace OMA.S_mo_169152

/-- The canonical pullback C*-subalgebra `A ⊕_C B = { (a, b) ∈ A × B | α a = β b }`. -/
def pullbackSubalgebra {A B C : Type}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C) :
    NonUnitalStarSubalgebra ℂ (A × B) where
  carrier := { p : A × B | α p.1 = β p.2 }
  zero_mem' := by
    change α 0 = β 0
    rw [map_zero, map_zero]
  add_mem' := by
    intro x y hx hy
    change α (x.1 + y.1) = β (x.2 + y.2)
    rw [map_add, map_add, hx, hy]
  mul_mem' := by
    intro x y hx hy
    change α (x.1 * y.1) = β (x.2 * y.2)
    rw [map_mul, map_mul, hx, hy]
  smul_mem' := by
    intro r x hx
    change α (r • x.1) = β (r • x.2)
    rw [map_smul, map_smul, hx]
  star_mem' := by
    intro x hx
    change α (star x.1) = β (star x.2)
    rw [map_star, map_star, hx]

open scoped CStarAlgebra in
/-- `pullbackSubalgebra α β` is a closed *-subalgebra of `A × B`, hence a complex C*-algebra. -/
noncomputable instance pullbackCStarAlgebra {A B C : Type}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C) :
    NonUnitalCStarAlgebra (pullbackSubalgebra α β) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (pullbackSubalgebra α β)
    (h_closed := isClosed_eq ((map_continuous α).comp continuous_fst)
      ((map_continuous β).comp continuous_snd))

/-- The first canonical projection `A ⊕_C B →⋆ₙₐ[ℂ] A`. -/
def pullbackFst {A B C : Type}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C) :
    pullbackSubalgebra α β →⋆ₙₐ[ℂ] A :=
  (NonUnitalStarAlgHom.fst ℂ A B).comp
    (NonUnitalStarSubalgebraClass.subtype (pullbackSubalgebra α β))

/-- The second canonical projection `A ⊕_C B →⋆ₙₐ[ℂ] B`. -/
def pullbackSnd {A B C : Type}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C) :
    pullbackSubalgebra α β →⋆ₙₐ[ℂ] B :=
  (NonUnitalStarAlgHom.snd ℂ A B).comp
    (NonUnitalStarSubalgebraClass.subtype (pullbackSubalgebra α β))

/-- The canonical comparison *-homomorphism `σ : X →⋆ₙₐ[ℂ] A ⊕_C B`, `x ↦ (γ x, δ x)`. -/
def comparisonMap {X A B C : Type}
    [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (γ : X →⋆ₙₐ[ℂ] A) (δ : X →⋆ₙₐ[ℂ] B)
    (hcomm : α.comp γ = β.comp δ) :
    X →⋆ₙₐ[ℂ] pullbackSubalgebra α β where
  toFun x := ⟨(γ x, δ x), by
    change α (γ x) = β (δ x)
    exact DFunLike.congr_fun hcomm x⟩
  map_smul' r x := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_smul γ r x
    · exact map_smul δ r x
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_zero γ
    · exact map_zero δ
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_add γ x y
    · exact map_add δ x y
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_mul γ x y
    · exact map_mul δ x y
  map_star' x := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_star γ x
    · exact map_star δ x

/-- `(X, γ, δ)` is a pullback of `(α, β)` in the category of complex C*-algebras. -/
def IsCStarPullback {X A B C : Type}
    [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
    (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (γ : X →⋆ₙₐ[ℂ] A) (δ : X →⋆ₙₐ[ℂ] B) : Prop :=
  α.comp γ = β.comp δ ∧
  ∀ (Y : Type) [NonUnitalCStarAlgebra Y]
    (f : Y →⋆ₙₐ[ℂ] A) (g : Y →⋆ₙₐ[ℂ] B),
    α.comp f = β.comp g →
    ∃! h : Y →⋆ₙₐ[ℂ] X, γ.comp h = f ∧ δ.comp h = g

theorem main :
    ∀ (X A B C : Type)
      [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra A]
      [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
      (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
      (γ : X →⋆ₙₐ[ℂ] A) (δ : X →⋆ₙₐ[ℂ] B)
      (hpb : IsCStarPullback α β γ δ),
      (∃! χ : pullbackSubalgebra α β →⋆ₙₐ[ℂ] X,
        γ.comp χ = pullbackFst α β ∧
        δ.comp χ = pullbackSnd α β ∧
        χ.comp (comparisonMap α β γ δ hpb.1) = NonUnitalStarAlgHom.id ℂ X ∧
        (comparisonMap α β γ δ hpb.1).comp χ =
          NonUnitalStarAlgHom.id ℂ (pullbackSubalgebra α β)) ∧
      (∀ x : X, γ x = 0 → δ x = 0 → x = 0) ∧
      (∀ a : A, (∃ x : X, γ x = a) ↔ (∃ b : B, α a = β b)) ∧
      (∀ b : B, (∃ x : X, δ x = b) ↔ (∃ a : A, α a = β b)) ∧
      (∀ b : B, β b = 0 ↔ ∃ x : X, γ x = 0 ∧ δ x = b) ∧
      (∀ a : A, α a = 0 ↔ ∃ x : X, δ x = 0 ∧ γ x = a) := by
  sorry

end OMA.S_mo_169152
