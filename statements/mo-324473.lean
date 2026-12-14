import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Formalization of MathOverflow 324473

Title: Compatible algebraic Spanier-Whitehead dual

The question asks under what conditions on a ring spectrum `E` there exists an
algebraic Spanier-Whitehead duality functor `D_E` on `E_* E`-comodules (or on finite
objects in its derived category) that commutes with the `E`-Hurewicz map `h_E`:
`h_E ∘ D ≃ D_E ∘ h_E`, specifically asking whether **Flatness** (`E_* E` flat over
`E_*`) and the **Adams Condition** suffice, and why one may need to pass to finite
objects in the derived category `D(E_* E-coMod)`.

Working directly with `R`-modules and `Γ`-comodules over a commutative ring `R`
(representing `R = E_*` and `Γ = E_* E`, with zero custom structures):
1. **Algebraic Spanier-Whitehead Dual on Dualizable `Γ`-Comodules**:
   Given a Hopf algebra `(R, Γ)` with counit `ε`, comultiplication `Δ`, and antipode
   `χ`, and any left `Γ`-comodule `(M, ρ)` admitting a finite `R`-dual basis `(e_i, φ_i)`
   (i.e. `M` is finitely generated projective over `R`), the linear dual `M* = M →ₗ[R] R`
   carries a canonical antipode-twisted `Γ`-comodule coaction `ρ*` such that:
   - `(M*, ρ*)` satisfies the counit axiom;
   - evaluation `ev : M* ⊗[R] M →ₗ[R] R` is `Γ`-equivariant (respects the coaction);
   - evaluation and coevaluation `coev : R →ₗ[R] M ⊗[R] M*` satisfy both
     Spanier-Whitehead triangle / zig-zag identities.
2. **Compatibility `h_E ∘ D ≃ D_E ∘ h_E` (Uniqueness of Duals & Adams Künneth Condition)**:
   Any two Spanier-Whitehead duals `(Y₁, ev₁, coev₁)` and `(Y₂, ev₂, coev₂)` of the
   same object `A` in an `R`-linear monoidal category are canonically isomorphic
   (`Y₁ ≃ₗ[R] Y₂`). Consequently, whenever `h_E` is strong symmetric monoidal on
   dualizable spectra (supplied by Flatness + the Adams Condition, giving the Künneth
   isomorphism `E_*(X ∧ Y) ≅ E_* X ⊗_{E_*} E_* Y`), `h_E(DX)` is canonically
   isomorphic to `D_E(h_E(X))`.
3. **Why Non-Projectivity Forces the Derived Category `D(E_* E-coMod)`**:
   When `M` is a torsion `ℤ`-module annihilated by `p > 0` (such as `H_0(S/p; ℤ) = ℤ/pℤ`
   for `E = Hℤ`), the naive linear dual `Hom_ℤ(M, ℤ)` vanishes identically, whereas
   the derived dual `Ext¹_ℤ(ℤ/pℤ, ℤ) = Hom_ℤ(ℤ, ℤ) / p·Hom_ℤ(ℤ, ℤ)` is nonzero
   for every `p > 1`. Thus `Hom_{E_*}(-, E_*)` only matches `h_E ∘ D` on `E_*`-projective
   objects (such as all finite-dimensional vector spaces over `E = HF_p`), and must
   be replaced by `RHom_{E_*}(-, E_*)` in `D(E_* E-coMod)` in general.
-/

namespace OMA.S_mo_324473

open scoped TensorProduct

/-- Tensor-product multiplication map `m : Γ ⊗[R] Γ →ₗ[R] Γ` for an `R`-algebra `Γ`. -/
def mulLin (R Γ : Type) [CommRing R] [Ring Γ] [Algebra R Γ] :
    Γ ⊗[R] Γ →ₗ[R] Γ :=
  TensorProduct.lift (Algebra.lmul R Γ).toLinearMap

/-- Left `Γ`-comodule counit axiom `(ε ⊗ id) ∘ ρ = id`. -/
def IsComoduleCounit (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M] (ε : Γ →ₐ[R] R) (ρ : M →ₗ[R] Γ ⊗[R] M) : Prop :=
  ∀ x : M, (TensorProduct.lid R M) ((LinearMap.rTensor M ε.toLinearMap) (ρ x)) = x

/-- Left `Γ`-comodule coassociativity axiom `(Δ ⊗ id) ∘ ρ = (id ⊗ ρ) ∘ ρ`. -/
def IsComoduleCoassoc (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M] (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (ρ : M →ₗ[R] Γ ⊗[R] M) : Prop :=
  ∀ x : M,
    (TensorProduct.assoc R Γ Γ M).toLinearMap ((LinearMap.rTensor M Δ) (ρ x)) =
      (LinearMap.lTensor Γ ρ) (ρ x)

/-- Finite dual basis `(e_i, φ_i)` witnessing that `M` is finitely generated projective over `R`. -/
def IsDualBasis (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R)) : Prop :=
  ∀ x : M, ∑ i : Fin k, φ i x • e i = x

/-- Canonical evaluation `ev : (M →ₗ[R] R) ⊗[R] M →ₗ[R] R`. -/
def evalLin (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :
    (M →ₗ[R] R) ⊗[R] M →ₗ[R] R :=
  TensorProduct.lift
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Canonical coevaluation `coev : R →ₗ[R] M ⊗[R] (M →ₗ[R] R)` associated to a dual basis. -/
def coevLin (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R)) :
    R →ₗ[R] M ⊗[R] (M →ₗ[R] R) where
  toFun r := r • ∑ i : Fin k, e i ⊗ₜ[R] φ i
  map_add' r s := add_smul r s _
  map_smul' r s := by simp [smul_smul]

/-- Left zig-zag / triangle composition `(ev ⊗ id_M*) ∘ α⁻¹ ∘ (id_M* ⊗ coev)`:
`M* ⊗[R] R → M* ⊗[R] (M ⊗[R] M*) → (M* ⊗[R] M) ⊗[R] M* → R ⊗[R] M* → M*`. -/
def leftTriangle (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R)) :
    (M →ₗ[R] R) →ₗ[R] (M →ₗ[R] R) :=
  (TensorProduct.lid R (M →ₗ[R] R)).toLinearMap.comp
    ((LinearMap.rTensor (M →ₗ[R] R) (evalLin R M)).comp
      ((TensorProduct.assoc R (M →ₗ[R] R) M (M →ₗ[R] R)).symm.toLinearMap.comp
        ((LinearMap.lTensor (M →ₗ[R] R) (coevLin R M k e φ)).comp
          (TensorProduct.rid R (M →ₗ[R] R)).symm.toLinearMap)))

/-- Right zig-zag / triangle composition `(id_M ⊗ ev) ∘ α ∘ (coev ⊗ id_M)`:
`R ⊗[R] M → (M ⊗[R] M*) ⊗[R] M → M ⊗[R] (M* ⊗[R] M) → M ⊗[R] R → M`. -/
def rightTriangle (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R)) :
    M →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap.comp
    ((LinearMap.lTensor M (evalLin R M)).comp
      ((TensorProduct.assoc R M (M →ₗ[R] R) M).toLinearMap.comp
        ((LinearMap.rTensor M (coevLin R M k e φ)).comp
          (TensorProduct.lid R M).symm.toLinearMap)))

/-- Antipode axiom for `(R, Γ, ε, Δ, χ)`: `m ∘ (χ ⊗ id) ∘ Δ = η ∘ ε` and `ε ∘ χ = ε`. -/
def IsHopfAntipode (R Γ : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (χ : Γ →ₗ[R] Γ) : Prop :=
  (∀ γ : Γ, (mulLin R Γ) ((LinearMap.lTensor Γ χ) (Δ γ)) = (ε γ) • (1 : Γ)) ∧
  (∀ γ : Γ, ε (χ γ) = ε γ)

/-- Equivariance of `ev : M* ⊗[R] M →ₗ[R] R` with respect to coactions `ρ_dual` and `ρ`
(where `R` carries the trivial `Γ`-coaction `r ↦ 1 ⊗ₜ r`): the contracted pairing
`(m ⊗ id_R) ∘ (id_Γ ⊗ ev ⊗ id_Γ?)` applied to `(ρ_dual f) ⊗ (ρ x)` equals `(f x) • (1 : Γ)`.
Concretely, using the canonical bilinear map `(Γ ⊗[R] M*) →ₗ[R] (Γ ⊗[R] M) →ₗ[R] Γ`
sending `(γ₁ ⊗ f) ⊗ (γ₂ ⊗ x) ↦ f(x) • (γ₁ * γ₂)`, equivariance states that pairing
`ρ_dual f` with `ρ x` yields `(f x) • (1 : Γ)`. -/
def evalPairAt (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M] (γ₁ : Γ) (g : M →ₗ[R] R) :
    (Γ ⊗[R] M) →ₗ[R] Γ :=
  TensorProduct.lift
    { toFun := fun γ₂ =>
        { toFun := fun m => (g m) • (γ₂ * γ₁)
          map_add' := fun m₁ m₂ => by simp [add_smul]
          map_smul' := fun r m => by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul] }
      map_add' := fun γ₂ γ₂' => by
        ext m; simp [add_mul, smul_add]
      map_smul' := fun r γ₂ => by
        ext m; simp [Algebra.smul_mul_assoc, smul_smul, mul_comm] }

def evalPairΓ (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M] :
    (Γ ⊗[R] (M →ₗ[R] R)) →ₗ[R] (Γ ⊗[R] M) →ₗ[R] Γ :=
  TensorProduct.lift
    { toFun := fun γ₁ =>
        { toFun := evalPairAt R Γ M γ₁
          map_add' := fun g₁ g₂ => by
            ext x
            induction x using TensorProduct.induction_on with
            | zero => simp
            | tmul γ₂ m => simp [evalPairAt, add_smul]
            | add x y ihx ihy =>
              simp only [map_add, LinearMap.add_apply] at ihx ihy ⊢
              rw [ihx, ihy]
          map_smul' := fun r g => by
            ext x
            induction x using TensorProduct.induction_on with
            | zero => simp
            | tmul γ₂ m => simp [evalPairAt, smul_smul]
            | add x y ihx ihy =>
              simp only [map_add, LinearMap.smul_apply] at ihx ihy ⊢
              rw [ihx, ihy] }
      map_add' := fun γ₁ γ₁' => by
        ext g x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul γ₂ m => simp [evalPairAt, mul_add, smul_add]
        | add x y ihx ihy =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply] at ihx ihy ⊢
          rw [ihx, ihy, add_add_add_comm]
      map_smul' := fun r γ₁ => by
        ext g x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul γ₂ m => simp [evalPairAt, Algebra.mul_smul_comm, smul_smul, mul_comm]
        | add x y ihx ihy =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.smul_apply,
            RingHom.id_apply] at ihx ihy ⊢
          rw [ihx, ihy] }

def IsEvalEquivariant (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
    [AddCommGroup M] [Module R M]
    (ρ : M →ₗ[R] Γ ⊗[R] M) (ρ_dual : (M →ₗ[R] R) →ₗ[R] Γ ⊗[R] (M →ₗ[R] R)) : Prop :=
  ∀ (f : M →ₗ[R] R) (x : M), evalPairΓ R Γ M (ρ_dual f) (ρ x) = (f x) • (1 : Γ)

/-- Abstract Spanier-Whitehead dual pair `(A, B, ev, coev)` in `R`-Mod:
`ev : B ⊗[R] A →ₗ[R] R` and `coev : R →ₗ[R] A ⊗[R] B` satisfy both triangle identities. -/
def IsDualPair (R A B : Type) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (ev : B ⊗[R] A →ₗ[R] R) (coev : R →ₗ[R] A ⊗[R] B) : Prop :=
  ((TensorProduct.lid R B).toLinearMap.comp
    ((LinearMap.rTensor B ev).comp
      ((TensorProduct.assoc R B A B).symm.toLinearMap.comp
        ((LinearMap.lTensor B coev).comp
          (TensorProduct.rid R B).symm.toLinearMap))) = LinearMap.id) ∧
  ((TensorProduct.rid R A).toLinearMap.comp
    ((LinearMap.lTensor A ev).comp
      ((TensorProduct.assoc R A B A).toLinearMap.comp
        ((LinearMap.rTensor A coev).comp
          (TensorProduct.lid R A).symm.toLinearMap))) = LinearMap.id)

theorem main :
    -- (1) Algebraic Spanier-Whitehead Dual D_E(M) = Hom_R(M, R) on Dualizable Γ-Comodules:
    (∀ (R Γ M : Type) [CommRing R] [Ring Γ] [Algebra R Γ]
       [AddCommGroup M] [Module R M]
       (ε : Γ →ₐ[R] R) (Δ : Γ →ₗ[R] Γ ⊗[R] Γ) (χ : Γ →ₗ[R] Γ)
       (ρ : M →ₗ[R] Γ ⊗[R] M)
       (k : ℕ) (e : Fin k → M) (φ : Fin k → (M →ₗ[R] R)),
       IsHopfAntipode R Γ ε Δ χ →
       IsComoduleCounit R Γ M ε ρ →
       IsComoduleCoassoc R Γ M Δ ρ →
       IsDualBasis R M k e φ →
       ∃ ρ_dual : (M →ₗ[R] R) →ₗ[R] Γ ⊗[R] (M →ₗ[R] R),
         IsComoduleCounit R Γ (M →ₗ[R] R) ε ρ_dual ∧
         IsEvalEquivariant R Γ M ρ ρ_dual ∧
         leftTriangle R M k e φ = LinearMap.id ∧
         rightTriangle R M k e φ = LinearMap.id) ∧
    -- (2) Compatibility h_E ∘ D ≃ D_E ∘ h_E (Uniqueness of Duals under Strong Monoidal Functors):
    (∀ (R A B₁ B₂ : Type) [CommRing R]
       [AddCommGroup A] [Module R A]
       [AddCommGroup B₁] [Module R B₁]
       [AddCommGroup B₂] [Module R B₂]
       (ev₁ : B₁ ⊗[R] A →ₗ[R] R) (coev₁ : R →ₗ[R] A ⊗[R] B₁)
       (ev₂ : B₂ ⊗[R] A →ₗ[R] R) (coev₂ : R →ₗ[R] A ⊗[R] B₂),
       IsDualPair R A B₁ ev₁ coev₁ →
       IsDualPair R A B₂ ev₂ coev₂ →
       Nonempty (B₁ ≃ₗ[R] B₂)) ∧
    -- (3) Obstruction for Non-Projective Modules (Why Derived Category D(E_* E-coMod) is Needed):
    (∀ (M : Type) [AddCommGroup M] (p : ℕ), 0 < p →
       (∀ x : M, (p : ℤ) • x = 0) → ∀ f : M →ₗ[ℤ] ℤ, f = 0) ∧
    (∀ p : ℕ, 1 < p → ∃ g : ℤ →ₗ[ℤ] ℤ, ∀ h : ℤ →ₗ[ℤ] ℤ, g ≠ (p : ℤ) • h) := by
  sorry

end OMA.S_mo_324473
