import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Rat.Defs

/-!
# K-Theory as a Special λ-Ring Without the Splitting Principle

Formalizes direct, choice-free, functorial (splitting-principle-free) natural
isomorphisms on arbitrary `ℚ`-vector spaces underlying the special `λ`-ring
identities for `λ²(V ⊗ W)` and `λ²(λ²(V))`, together with their universal
Adams operation consequences:

1. **Choice-Free Natural Cauchy & `P₂` Stabilization Isomorphisms (`λ²(V ⊗ W)`)**:
   - Canonical splitting `V ⊗ V ≃ Sym²(V) × ⋀²(V)` natural in `V`.
   - Natural isomorphism `⋀²(V ⊗ W) ≃ (Sym²(V) ⊗ ⋀²(W)) × (⋀²(V) ⊗ Sym²(W))`.
   - Positive-summand K-theory stabilization
     `⋀²(V ⊗ W) × (⋀²(V) ⊗ ⋀²(W)) × (⋀²(V) ⊗ ⋀²(W)) ≃ ((V ⊗ V) ⊗ ⋀²(W)) × (⋀²(V) ⊗ (W ⊗ W))`,
     natural under all `(f, g)` (hence gluing directly to vector bundles).
2. **Choice-Free Natural `P₂,₂` Isomorphism (`λ²(λ²(V))`) via `ℚ[S₄]` Projectors**:
   - Exact universal Schur–Weyl projector identities in `End_ℚ(⨂⁴ V)`:
     `P₂,₂ ∘ P₁,₃ ∘ P₂,₂ = (1/3) P₂,₂` and `P₁,₃ ∘ P₂,₂ ∘ P₁,₃ = (1/3)(P₁,₃ - P₄)`.
   - Natural isomorphism `V ⊗ ⋀³(V) ≃ ⋀⁴(V) × ⋀²(⋀²(V))`, natural under all `f : V →ₗ[ℚ] V'`.
3. **Universal Special `λ`-Ring & Adams Operations (`ψ², ψ⁴`)**:
   - In any pre-`λ`-ring, `λ²(xy) = P₂` implies `ψ²` is a ring homomorphism, and
     `λ²(λ²(x)) = P₂,₂` implies `ψ² ∘ ψ² = ψ⁴`.
   - Concrete verification on the binomial `λ`-ring `(ℚ, binomLam)`.
-/

namespace OMA.S_mo_75533

open scoped TensorProduct

section SymAlt2

/-- Canonical symmetrizer `(1/2)(id + τ)` on `V ⊗[ℚ] V`. -/
noncomputable def sym2Proj (V : Type) [AddCommGroup V] [Module ℚ V] :
    V ⊗[ℚ] V →ₗ[ℚ] V ⊗[ℚ] V :=
  (1 / 2 : ℚ) • (LinearMap.id + (TensorProduct.comm ℚ V V).toLinearMap)

/-- Canonical antisymmetrizer `(1/2)(id - τ)` on `V ⊗[ℚ] V`. -/
noncomputable def alt2Proj (V : Type) [AddCommGroup V] [Module ℚ V] :
    V ⊗[ℚ] V →ₗ[ℚ] V ⊗[ℚ] V :=
  (1 / 2 : ℚ) • (LinearMap.id - (TensorProduct.comm ℚ V V).toLinearMap)

/-- The canonical symmetric square `Sym²(V) ⊆ V ⊗[ℚ] V`. -/
noncomputable def Sym2Sub (V : Type) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ (V ⊗[ℚ] V) :=
  LinearMap.range (sym2Proj V)

/-- The canonical exterior square `⋀²(V) ⊆ V ⊗[ℚ] V`. -/
noncomputable def Alt2Sub (V : Type) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ (V ⊗[ℚ] V) :=
  LinearMap.range (alt2Proj V)

/-- Functorial action of `f : V →ₗ[ℚ] V'` on `Sym²`. -/
noncomputable def sym2Map {V V' : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') :
    Sym2Sub V →ₗ[ℚ] Sym2Sub V' :=
  LinearMap.codRestrict (Sym2Sub V') ((TensorProduct.map f f).comp (Sym2Sub V).subtype) fun x => by
    rcases x.2 with ⟨t, ht⟩
    refine ⟨TensorProduct.map f f t, ?_⟩
    have hcomm : (TensorProduct.map f f).comp (sym2Proj V) =
        (sym2Proj V').comp (TensorProduct.map f f) := by
      apply TensorProduct.ext'
      intro u v
      simp only [sym2Proj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, map_smul, map_add]
    have h1 := LinearMap.congr_fun hcomm t
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 ⊢
    rw [← ht, ← h1]

/-- Functorial action of `f : V →ₗ[ℚ] V'` on `⋀²`. -/
noncomputable def alt2Map {V V' : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') :
    Alt2Sub V →ₗ[ℚ] Alt2Sub V' :=
  LinearMap.codRestrict (Alt2Sub V') ((TensorProduct.map f f).comp (Alt2Sub V).subtype) fun x => by
    rcases x.2 with ⟨t, ht⟩
    refine ⟨TensorProduct.map f f t, ?_⟩
    have hcomm : (TensorProduct.map f f).comp (alt2Proj V) =
        (alt2Proj V').comp (TensorProduct.map f f) := by
      apply TensorProduct.ext'
      intro u v
      simp only [alt2Proj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, map_smul, map_sub]
    have h1 := LinearMap.congr_fun hcomm t
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 ⊢
    rw [← ht, ← h1]

end SymAlt2

section SchurWeyl4

/-- Canonical action of `σ ∈ S₄` on the 4-fold tensor power `⨂[ℚ] _ : Fin 4, V`. -/
noncomputable def permAction4 (V : Type) [AddCommGroup V] [Module ℚ V]
    (σ : Equiv.Perm (Fin 4)) :
    (⨂[ℚ] _ : Fin 4, V) →ₗ[ℚ] (⨂[ℚ] _ : Fin 4, V) :=
  (PiTensorProduct.reindex ℚ (fun _ : Fin 4 => V) σ).toLinearMap

/-- Total antisymmetrizer `P₄ = (1/24) ∑_{σ ∈ S₄} sgn(σ) σ` onto `⋀⁴(V)`. -/
noncomputable def projAlt4 (V : Type) [AddCommGroup V] [Module ℚ V] :
    (⨂[ℚ] _ : Fin 4, V) →ₗ[ℚ] (⨂[ℚ] _ : Fin 4, V) :=
  (1 / 24 : ℚ) • ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℚ) • permAction4 V σ

/-- Antisymmetrizer `P₁,₃ = (1/6) ∑_{σ ∈ S_{1,2,3}} sgn(σ) σ` onto `V ⊗ ⋀³(V)`. -/
noncomputable def projVAlt3 (V : Type) [AddCommGroup V] [Module ℚ V] :
    (⨂[ℚ] _ : Fin 4, V) →ₗ[ℚ] (⨂[ℚ] _ : Fin 4, V) :=
  (1 / 6 : ℚ) • ∑ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ 0 = 0),
    ((Equiv.Perm.sign σ : ℤ) : ℚ) • permAction4 V σ

/-- Iterated exterior projector `P₂,₂ = (1/8)(1 - (01))(1 - (23))(1 - (02)(13))` onto `⋀²(⋀²(V))`. -/
noncomputable def projAlt2Alt2 (V : Type) [AddCommGroup V] [Module ℚ V] :
    (⨂[ℚ] _ : Fin 4, V) →ₗ[ℚ] (⨂[ℚ] _ : Fin 4, V) :=
  (1 / 8 : ℚ) •
    ((LinearMap.id - permAction4 V (Equiv.swap 0 1)).comp
      ((LinearMap.id - permAction4 V (Equiv.swap 2 3)).comp
        (LinearMap.id - permAction4 V (Equiv.swap 0 2 * Equiv.swap 1 3))))

/-- Canonical subspace `⋀⁴(V) ⊆ ⨂⁴ V`. -/
noncomputable def Alt4Sub (V : Type) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ (⨂[ℚ] _ : Fin 4, V) :=
  LinearMap.range (projAlt4 V)

/-- Canonical subspace `V ⊗ ⋀³(V) ⊆ ⨂⁴ V`. -/
noncomputable def VAlt3Sub (V : Type) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ (⨂[ℚ] _ : Fin 4, V) :=
  LinearMap.range (projVAlt3 V)

/-- Canonical subspace `⋀²(⋀²(V)) ⊆ ⨂⁴ V`. -/
noncomputable def Alt2Alt2Sub (V : Type) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ (⨂[ℚ] _ : Fin 4, V) :=
  LinearMap.range (projAlt2Alt2 V)

/-- Functorial 4-fold tensor power map `f^{⊗ 4}` on `⨂⁴ V`. -/
noncomputable def tensor4Map {V V' : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') :
    (⨂[ℚ] _ : Fin 4, V) →ₗ[ℚ] (⨂[ℚ] _ : Fin 4, V') :=
  PiTensorProduct.map (fun _ : Fin 4 => f)

/-- Functorial action of `f : V →ₗ[ℚ] V'` on `V ⊗ ⋀³(V)`. -/
noncomputable def vAlt3Map {V V' : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') :
    VAlt3Sub V →ₗ[ℚ] VAlt3Sub V' :=
  LinearMap.codRestrict (VAlt3Sub V') ((tensor4Map f).comp (VAlt3Sub V).subtype) fun x => by
    rcases x.2 with ⟨t, ht⟩
    refine ⟨tensor4Map f t, ?_⟩
    have hcomm : (tensor4Map f).comp (projVAlt3 V) = (projVAlt3 V').comp (tensor4Map f) := by
      apply PiTensorProduct.ext
      ext v
      simp only [LinearMap.compMultilinearMap_apply, projVAlt3, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, tensor4Map, permAction4,
        LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    have h1 := LinearMap.congr_fun hcomm t
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 ⊢
    rw [← ht, ← h1]

/-- Functorial action of `f : V →ₗ[ℚ] V'` on `⋀⁴(V)`. -/
noncomputable def alt4Map {V V' : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') :
    Alt4Sub V →ₗ[ℚ] Alt4Sub V' :=
  LinearMap.codRestrict (Alt4Sub V') ((tensor4Map f).comp (Alt4Sub V).subtype) fun x => by
    rcases x.2 with ⟨t, ht⟩
    refine ⟨tensor4Map f t, ?_⟩
    have hcomm : (tensor4Map f).comp (projAlt4 V) = (projAlt4 V').comp (tensor4Map f) := by
      apply PiTensorProduct.ext
      ext v
      simp only [LinearMap.compMultilinearMap_apply, projAlt4, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, tensor4Map, permAction4,
        LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod]
    have h1 := LinearMap.congr_fun hcomm t
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 ⊢
    rw [← ht, ← h1]

/-- Functorial action of `f : V →ₗ[ℚ] V'` on `⋀²(⋀²(V))`. -/
noncomputable def alt2Alt2Map {V V' : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup V'] [Module ℚ V'] (f : V →ₗ[ℚ] V') :
    Alt2Alt2Sub V →ₗ[ℚ] Alt2Alt2Sub V' :=
  LinearMap.codRestrict (Alt2Alt2Sub V') ((tensor4Map f).comp (Alt2Alt2Sub V).subtype) fun x => by
    rcases x.2 with ⟨t, ht⟩
    refine ⟨tensor4Map f t, ?_⟩
    have hcomm : (tensor4Map f).comp (projAlt2Alt2 V) = (projAlt2Alt2 V').comp (tensor4Map f) := by
      apply PiTensorProduct.ext
      ext v
      simp only [LinearMap.compMultilinearMap_apply, projAlt2Alt2, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_sub,
        tensor4Map, permAction4, LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod,
        PiTensorProduct.reindex_tprod]
    have h1 := LinearMap.congr_fun hcomm t
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1 ⊢
    rw [← ht, ← h1]

end SchurWeyl4

section SpecialLambdaRing

/-- A pre-`λ`-ring structure on a commutative ring `R`. -/
def IsPreLambdaRing (R : Type) [CommRing R] (lam : ℕ → R → R) : Prop :=
  (∀ x : R, lam 0 x = 1) ∧
  (∀ x : R, lam 1 x = x) ∧
  (∀ (n : ℕ) (x y : R),
    lam n (x + y) = ∑ i ∈ Finset.range (n + 1), lam i x * lam (n - i) y)

/-- Universal special `λ`-ring polynomial `P₂(e₁, e₂; f₁, f₂) = e₁² f₂ + e₂ f₁² - 2 e₂ f₂`. -/
def P2 {R : Type} [CommRing R] (e₁ e₂ f₁ f₂ : R) : R :=
  e₁ ^ 2 * f₂ + e₂ * f₁ ^ 2 - 2 * e₂ * f₂

/-- Universal special `λ`-ring polynomial `P₂,₂(e₁, e₃, e₄) = e₁ e₃ - e₄`. -/
def P22 {R : Type} [CommRing R] (e₁ e₃ e₄ : R) : R :=
  e₁ * e₃ - e₄

/-- Second Adams operation `ψ²(x) = x² - 2 λ²(x)`. -/
def adams2 {R : Type} [CommRing R] (lam : ℕ → R → R) (x : R) : R :=
  x ^ 2 - 2 * lam 2 x

/-- Fourth Adams operation `ψ⁴(x) = x⁴ - 4 x² λ²(x) + 2 (λ²(x))² + 4 x λ³(x) - 4 λ⁴(x)`. -/
def adams4 {R : Type} [CommRing R] (lam : ℕ → R → R) (x : R) : R :=
  x ^ 4 - 4 * x ^ 2 * lam 2 x + 2 * (lam 2 x) ^ 2 + 4 * x * lam 3 x - 4 * lam 4 x

/-- Binomial `λ`-operation `x ↦ x(x-1)⋯(x-n+1) / n!` on `ℚ`. -/
def binomLam (n : ℕ) (x : ℚ) : ℚ :=
  (∏ i ∈ Finset.range n, (x - (i : ℚ))) / (Nat.factorial n : ℚ)

end SpecialLambdaRing

/-- **Main Theorem (Splitting-Principle-Free Special `λ`-Ring Identities & Natural Isomorphisms)**:
1. **Natural Cauchy & `P₂` Stabilization Isomorphisms (`λ²(V ⊗ W)`)**:
   - Canonical natural splitting `V ⊗ V ≃ₗ[ℚ] Sym²(V) × ⋀²(V)`.
   - Natural isomorphism `⋀²(V ⊗ W) ≃ₗ[ℚ] (Sym²(V) ⊗ ⋀²(W)) × (⋀²(V) ⊗ Sym²(W))`.
   - Positive-summand natural stabilization
     `⋀²(V ⊗ W) × (⋀²(V) ⊗ ⋀²(W)) × (⋀²(V) ⊗ ⋀²(W)) ≃ₗ[ℚ] ((V ⊗ V) ⊗ ⋀²(W)) × (⋀²(V) ⊗ (W ⊗ W))`.
2. **Natural `P₂,₂` Isomorphism (`λ²(λ²(V))`) via `ℚ[S₄]` Schur–Weyl Projectors**:
   - Exact universal projector algebra identities on `⨂⁴ V`:
     `P₄² = P₄`, `P₁,₃² = P₁,₃`, `P₂,₂² = P₂,₂`, `P₁,₃ P₄ = P₄ P₁,₃ = P₄`,
     `P₂,₂ P₄ = P₄ P₂,₂ = 0`, `P₂,₂ P₁,₃ P₂,₂ = (1/3) P₂,₂`, and
     `P₁,₃ P₂,₂ P₁,₃ = (1/3)(P₁,₃ - P₄)`.
   - Natural isomorphism `V ⊗ ⋀³(V) ≃ₗ[ℚ] ⋀⁴(V) × ⋀²(⋀²(V))`, natural under all `f : V →ₗ[ℚ] V'`.
3. **Universal Special `λ`-Ring & Adams Operations**:
   - In any pre-`λ`-ring, `ψ²` is additive; `λ²(xy) = P₂` implies `ψ²` is a ring homomorphism;
     and `λ²(λ²(x)) = P₂,₂` implies `ψ²(ψ²(x)) = ψ⁴(x)`.
   - Concrete verification on the binomial `λ`-ring `(ℚ, binomLam)`. -/
theorem main :
    (∃ (Φ₁ : ∀ (V : Type) [AddCommGroup V] [Module ℚ V],
          V ⊗[ℚ] V ≃ₗ[ℚ] Sym2Sub V × Alt2Sub V),
        ∀ (V V' : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
          (f : V →ₗ[ℚ] V') (t : V ⊗[ℚ] V),
          Φ₁ V' (TensorProduct.map f f t) =
            (sym2Map f (Φ₁ V t).1, alt2Map f (Φ₁ V t).2)) ∧
    (∃ (Φ₂ : ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W],
          Alt2Sub (V ⊗[ℚ] W) ≃ₗ[ℚ]
            (Sym2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Sym2Sub W)),
        ∀ (V V' W W' : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
          [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']
          (f : V →ₗ[ℚ] V') (g : W →ₗ[ℚ] W') (x : Alt2Sub (V ⊗[ℚ] W)),
          Φ₂ V' W' (alt2Map (TensorProduct.map f g) x) =
            (TensorProduct.map (sym2Map f) (alt2Map g) (Φ₂ V W x).1,
              TensorProduct.map (alt2Map f) (sym2Map g) (Φ₂ V W x).2)) ∧
    (∃ (Ψ : ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W],
          (Alt2Sub (V ⊗[ℚ] W) × ((Alt2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Alt2Sub W))) ≃ₗ[ℚ]
            (((V ⊗[ℚ] V) ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] (W ⊗[ℚ] W)))),
        ∀ (V V' W W' : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
          [AddCommGroup W] [Module ℚ W] [AddCommGroup W'] [Module ℚ W']
          (f : V →ₗ[ℚ] V') (g : W →ₗ[ℚ] W')
          (x : Alt2Sub (V ⊗[ℚ] W) × ((Alt2Sub V ⊗[ℚ] Alt2Sub W) × (Alt2Sub V ⊗[ℚ] Alt2Sub W))),
          Ψ V' W' (alt2Map (TensorProduct.map f g) x.1,
              TensorProduct.map (alt2Map f) (alt2Map g) x.2.1,
              TensorProduct.map (alt2Map f) (alt2Map g) x.2.2) =
            (TensorProduct.map (TensorProduct.map f f) (alt2Map g) (Ψ V W x).1,
              TensorProduct.map (alt2Map f) (TensorProduct.map g g) (Ψ V W x).2)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V],
        (projAlt4 V).comp (projAlt4 V) = projAlt4 V ∧
        (projVAlt3 V).comp (projVAlt3 V) = projVAlt3 V ∧
        (projAlt2Alt2 V).comp (projAlt2Alt2 V) = projAlt2Alt2 V ∧
        (projVAlt3 V).comp (projAlt4 V) = projAlt4 V ∧
        (projAlt4 V).comp (projVAlt3 V) = projAlt4 V ∧
        (projAlt2Alt2 V).comp (projAlt4 V) = 0 ∧
        (projAlt4 V).comp (projAlt2Alt2 V) = 0 ∧
        (projAlt2Alt2 V).comp ((projVAlt3 V).comp (projAlt2Alt2 V)) = (1 / 3 : ℚ) • projAlt2Alt2 V ∧
        (projVAlt3 V).comp ((projAlt2Alt2 V).comp (projVAlt3 V)) =
          (1 / 3 : ℚ) • (projVAlt3 V - projAlt4 V)) ∧
    (∃ (Θ : ∀ (V : Type) [AddCommGroup V] [Module ℚ V],
          VAlt3Sub V ≃ₗ[ℚ] Alt4Sub V × Alt2Alt2Sub V),
        ∀ (V V' : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']
          (f : V →ₗ[ℚ] V') (x : VAlt3Sub V),
          Θ V' (vAlt3Map f x) = (alt4Map f (Θ V x).1, alt2Alt2Map f (Θ V x).2)) ∧
    (∀ (R : Type) [CommRing R] (lam : ℕ → R → R), IsPreLambdaRing R lam →
        (∀ x y : R, adams2 lam (x + y) = adams2 lam x + adams2 lam y) ∧
        ((∀ x y : R, lam 2 (x * y) = P2 (lam 1 x) (lam 2 x) (lam 1 y) (lam 2 y)) →
          (∀ x y : R, adams2 lam (x * y) = adams2 lam x * adams2 lam y)) ∧
        ((∀ x y : R, lam 2 (x * y) = P2 (lam 1 x) (lam 2 x) (lam 1 y) (lam 2 y)) →
          (∀ x : R, lam 2 (lam 2 x) = P22 (lam 1 x) (lam 3 x) (lam 4 x)) →
          (∀ x : R, adams2 lam (adams2 lam x) = adams4 lam x))) ∧
    (IsPreLambdaRing ℚ binomLam ∧
      (∀ x y : ℚ, binomLam 2 (x * y) = P2 (binomLam 1 x) (binomLam 2 x) (binomLam 1 y) (binomLam 2 y)) ∧
      (∀ x : ℚ, binomLam 2 (binomLam 2 x) = P22 (binomLam 1 x) (binomLam 3 x) (binomLam 4 x)) ∧
      (∀ x : ℚ, adams2 binomLam x = x) ∧
      (∀ x : ℚ, adams4 binomLam x = x)) := by
  sorry

end OMA.S_mo_75533
