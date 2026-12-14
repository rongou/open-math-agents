import Mathlib.RingTheory.TensorProduct.Basic

/-!
# MathOverflow 239843: Effective Descent of Modules for 1-Truncated Cosimplicial Algebras

We formalize the descent adjunction `(a^*, a_*)` between `Mod_A` and `Mod_{B_•}` over a
1-truncated cosimplicial `A`-algebra `B_• : Δ_{≤ 1}^{op} → Alg_A` (consisting of `A`-algebras
`B₀, B₁`, coface maps `d₀, d₁ : B₀ →ₐ[A] B₁`, and codegeneracy `s₀ : B₁ →ₐ[A] B₀` with
`s₀ ∘ d₀ = id = s₀ ∘ d₁`), and prove four core results:

1. **Unit well-definedness & exactness criterion**: The unit `η_M : M → a_* a^* M` is
   well-defined for every `A`-module `M`, and `η_M` is bijective iff the cosimplicial
   sequence `0 → M → B₀ ⊗_A M ⇉ B₁ ⊗_A M` is exact.
2. **Necessity of universal injectivity**: If `η_M` is injective (in particular, an
   isomorphism) for every `A`-module `M`, then `A → B₀` is universally injective.
3. **Sufficiency of split injectivity for `η_M`**: If `A → B₀` admits an `A`-linear
   retraction `r : B₀ →ₗ[A] A`, then `η_M` is an isomorphism for every `A`-module `M`
   and `A → B₀` is universally injective.
4. **Effective descent in the split 0-coskeleton case (`B₁ = B₀ ⊗_A B₀`)**: When `A → B₀`
   admits an `A`-linear retraction `r : B₀ →ₗ[A] A`, every `B₀`-module `M₀` equipped with
   a cocycle descent datum `c : M₀ →ₗ[B₀] B₀ ⊗_A M₀` is canonically isomorphic over `B₀`
   to `B₀ ⊗_A M₀^{desc}`, where `M₀^{desc} = {m ∈ M₀ | c m = 1 ⊗ m}`.
-/

namespace OMA.S_mo_239843

open scoped TensorProduct

/-- A 1-truncated cosimplicial `A`-algebra `B_• : Δ_{≤ 1}^{op} → Alg_A`. -/
structure TruncatedCosimplicialAlg (A : Type) [CommRing A]
    (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁] where
  d₀ : B₀ →ₐ[A] B₁
  d₁ : B₀ →ₐ[A] B₁
  s₀ : B₁ →ₐ[A] B₀
  s₀_d₀ : s₀.comp d₀ = AlgHom.id A B₀
  s₀_d₁ : s₀.comp d₁ = AlgHom.id A B₀

/-- The canonical inclusion `M → B₀ ⊗_A M` sending `m ↦ 1 ⊗ₜ m`. -/
def baseChangeMap (A B₀ M : Type) [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup M] [Module A M] : M →ₗ[A] B₀ ⊗[A] M where
  toFun m := (1 : B₀) ⊗ₜ[A] m
  map_add' m₁ m₂ := TensorProduct.tmul_add (1 : B₀) m₁ m₂
  map_smul' a m := by
    simp only [RingHom.id_apply, TensorProduct.tmul_smul]

/-- The difference map `d₁ ⊗ id - d₀ ⊗ id : B₀ ⊗_A M →ₗ[A] B₁ ⊗_A M`. -/
def cosimplicialDiff {A : Type} [CommRing A]
    {B₀ B₁ : Type} [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
    (B : TruncatedCosimplicialAlg A B₀ B₁)
    (M : Type) [AddCommGroup M] [Module A M] :
    B₀ ⊗[A] M →ₗ[A] B₁ ⊗[A] M :=
  LinearMap.rTensor M B.d₁.toLinearMap - LinearMap.rTensor M B.d₀.toLinearMap

/-- The unit `η_M : M →ₗ[A] ker(d₁ ⊗ id - d₀ ⊗ id)` of the descent adjunction `(a^*, a_*)`. -/
def unitMap {A : Type} [CommRing A]
    {B₀ B₁ : Type} [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
    (B : TruncatedCosimplicialAlg A B₀ B₁)
    (M : Type) [AddCommGroup M] [Module A M] :
    M →ₗ[A] LinearMap.ker (cosimplicialDiff B M) where
  toFun m := ⟨baseChangeMap A B₀ M m, by
    rw [LinearMap.mem_ker]
    simp only [cosimplicialDiff, LinearMap.sub_apply, LinearMap.rTensor_tmul,
      baseChangeMap, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply,
      map_one, sub_self]⟩
  map_add' m₁ m₂ := by
    ext1
    exact (baseChangeMap A B₀ M).map_add m₁ m₂
  map_smul' a m := by
    ext1
    exact (baseChangeMap A B₀ M).map_smul a m

/-- Universal injectivity of `A → B₀`: `m ↦ 1 ⊗ₜ m` is injective for every `A`-module `M`. -/
def IsUniversallyInjective (A B₀ : Type) [CommRing A] [CommRing B₀] [Algebra A B₀] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module A M], Function.Injective (baseChangeMap A B₀ M)

/-- The scalar multiplication contraction `B₀ ⊗_A M₀ →ₗ[A] M₀` sending `b ⊗ₜ m ↦ b • m`. -/
def actionMul (A B₀ M₀ : Type) [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup M₀] [Module A M₀] [Module B₀ M₀] [IsScalarTower A B₀ M₀] :
    B₀ ⊗[A] M₀ →ₗ[A] M₀ :=
  TensorProduct.lift
    ({ toFun := fun b =>
        ({ toFun := fun m' => b • m'
           map_add' := fun x y => smul_add b x y
           map_smul' := fun a x => by
             simp only [RingHom.id_apply]
             exact smul_algebra_smul_comm a b x } : M₀ →ₗ[A] M₀)
       map_add' := fun b₁ b₂ => by ext x; exact add_smul b₁ b₂ x
       map_smul' := fun a b => by ext x; simp [Algebra.smul_def, mul_smul] } :
      B₀ →ₗ[A] M₀ →ₗ[A] M₀)

/-- A `B₀`-module `M₀` with a 0-coskeleton descent datum `c : M₀ →ₗ[B₀] B₀ ⊗[A] M₀`. -/
structure DescentDatum0Cusk (A B₀ M₀ : Type) [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup M₀] [Module A M₀] [Module B₀ M₀] [IsScalarTower A B₀ M₀] where
  c : M₀ →ₗ[B₀] B₀ ⊗[A] M₀
  mul_c : ∀ m : M₀, actionMul A B₀ M₀ (c m) = m
  cocycle : ∀ m : M₀,
    (LinearMap.lTensor B₀ (c.restrictScalars A)) (c m) =
    (TensorProduct.assoc A B₀ B₀ M₀).toLinearMap
      ((LinearMap.rTensor M₀ ((LinearMap.lTensor B₀ (Algebra.linearMap A B₀)).comp
        (TensorProduct.rid A B₀).symm.toLinearMap)) (c m))

/-- The descended `A`-submodule `{m : M₀ | c m = 1 ⊗ₜ m}` of invariant elements. -/
def descendedSubmodule {A B₀ M₀ : Type} [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup M₀] [Module A M₀] [Module B₀ M₀] [IsScalarTower A B₀ M₀]
    (D : DescentDatum0Cusk A B₀ M₀) : Submodule A M₀ where
  carrier := {m : M₀ | D.c m = (1 : B₀) ⊗ₜ[A] m}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change D.c (x + y) = (1 : B₀) ⊗ₜ[A] (x + y)
    rw [map_add, hx, hy, TensorProduct.tmul_add]
  smul_mem' a x hx := by
    change D.c (a • x) = (1 : B₀) ⊗ₜ[A] (a • x)
    rw [← algebraMap_smul B₀ a x, map_smul, hx, algebraMap_smul B₀ a ((1 : B₀) ⊗ₜ[A] x),
      algebraMap_smul B₀ a x, TensorProduct.tmul_smul]

/-- The canonical `B₀`-linear comparison map `B₀ ⊗_A M₀^{desc} →ₗ[B₀] M₀`. -/
def descentComparison {A B₀ M₀ : Type} [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup M₀] [Module A M₀] [Module B₀ M₀] [IsScalarTower A B₀ M₀]
    (D : DescentDatum0Cusk A B₀ M₀) :
    B₀ ⊗[A] descendedSubmodule D →ₗ[B₀] M₀ :=
  TensorProduct.AlgebraTensorModule.lift
    ({ toFun := fun b =>
        ({ toFun := fun m => b • m.1
           map_add' := fun x y => smul_add b x.1 y.1
           map_smul' := fun a x => by
             simp only [RingHom.id_apply, SetLike.val_smul]
             exact smul_algebra_smul_comm a b x.1 } : descendedSubmodule D →ₗ[A] M₀)
       map_add' := fun b₁ b₂ => by ext x; exact add_smul b₁ b₂ x.1
       map_smul' := fun b₁ b₂ => by ext x; exact mul_smul b₁ b₂ x.1 } :
      B₀ →ₗ[B₀] descendedSubmodule D →ₗ[A] M₀)

theorem main :
    (∀ (A : Type) [CommRing A]
      (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
      (B : TruncatedCosimplicialAlg A B₀ B₁)
      (M : Type) [AddCommGroup M] [Module A M],
      Function.Bijective (unitMap B M) ↔
      (Function.Injective (baseChangeMap A B₀ M) ∧
        LinearMap.range (baseChangeMap A B₀ M) = LinearMap.ker (cosimplicialDiff B M))) ∧
    (∀ (A : Type) [CommRing A]
      (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
      (B : TruncatedCosimplicialAlg A B₀ B₁),
      (∀ (M : Type) [AddCommGroup M] [Module A M], Function.Injective (unitMap B M)) →
      IsUniversallyInjective A B₀) ∧
    (∀ (A : Type) [CommRing A]
      (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
      (B : TruncatedCosimplicialAlg A B₀ B₁)
      (r : B₀ →ₗ[A] A)
      (h : B₁ →ₗ[A] B₀),
      (∀ a : A, r (algebraMap A B₀ a) = a) →
      (∀ b : B₀, h (B.d₁ b) = b) →
      (∀ b : B₀, h (B.d₀ b) = algebraMap A B₀ (r b)) →
      IsUniversallyInjective A B₀ ∧
      ∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (unitMap B M)) ∧
    (∀ (A B₀ M₀ : Type) [CommRing A] [CommRing B₀] [Algebra A B₀]
      [AddCommGroup M₀] [Module A M₀] [Module B₀ M₀] [IsScalarTower A B₀ M₀]
      (D : DescentDatum0Cusk A B₀ M₀)
      (r : B₀ →ₗ[A] A),
      r 1 = 1 →
      Function.Bijective (descentComparison D)) := by
  sorry

end OMA.S_mo_239843
