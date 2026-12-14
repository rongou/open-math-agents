import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Data.Complex.Basic

/-!
# MathOverflow 93454: Schur–Weyl duality and plethysm for products of special unitary groups

Consider the compact semisimple group `K = SU(N₁) × ⋯ × SU(N_S)` acting naturally on
`ℋ = ℂ^{N₁} ⊗ ⋯ ⊗ ℂ^{N_S}`, and diagonally on `ℋ^{⊗ m}` and its symmetric subspace
`Sym^m(ℋ) = (ℋ^{⊗ m})^{S_m}`.

We establish for all `S, N, m`:
1. **Not multiplicity-free in general**: for `S = 4`, `N = (2, 2, 2, 2)`, `m = 3`, the fundamental
   irreducible representation `(ℂ²)⊗⁴` of `SU(2)⁴` occurs in `Sym³((ℂ²)⊗⁴)` with multiplicity `≥ 2`.
2. **Multiplicity-free for `S = 1`**: for every `N₁ ≥ 1` and `m ≥ 0`, `Sym^m(ℂ^{N₁})` is an
   irreducible representation of `SU(N₁)`.
3. **Multiplicity-free for `S = 2`**: for every `N₁, N₂ ≥ 1`, `m ≥ 0`, and every external tensor
   product `V₁ ⊗ V₂` of irreducible representations of `SU(N₁)` and `SU(N₂)`, its multiplicity in
   `Sym^m(ℂ^{N₁} ⊗ ℂ^{N₂})` is at most `1`.
4. **Generalized Schur–Weyl / Kronecker characterization**: for any `S`, `N₁, …, N_S ≥ 1`, `m ≥ 0`,
   and finite-dimensional representations `Vᵢ` of `SU(Nᵢ)`,
   `Hom_K(⨂ᵢ Vᵢ, Sym^m(ℋ)) ≃ₗ[ℂ] (⨂ᵢ Hom_{SU(Nᵢ)}(Vᵢ, (ℂ^{Nᵢ})^{⊗ m}))^{S_m}`,
   and whenever `Vᵢ` is irreducible and `Hom_{SU(Nᵢ)}(Vᵢ, (ℂ^{Nᵢ})^{⊗ m})` is nontrivial, it is an
   irreducible `S_m`-representation.
-/

namespace OMA.S_mo_93454

/-- The special unitary group `SU(n)` as the determinant-1 subgroup of `U(n)`. -/
def SU (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := { U | U.1.det = 1 }
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1).det = 1
    rw [Matrix.det_mul, hA, hB, mul_one]
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) ℂ).det = 1
    exact Matrix.det_one
  inv_mem' {A} hA := by
    change (star A.1).det = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hA, star_one]

/-- The direct product `K = SU(N₁) × ⋯ × SU(N_S)`. -/
abbrev ProductSU {S : ℕ} (N : Fin S → ℕ) : Type :=
  ∀ i : Fin S, SU (N i)

/-- Multi-indices indexing the standard basis of `ℋ = ℂ^{N₁} ⊗ ⋯ ⊗ ℂ^{N_S}`. -/
abbrev MultiIdx {S : ℕ} (N : Fin S → ℕ) : Type :=
  ∀ i : Fin S, Fin (N i)

/-- The `m`-th tensor power `(ℂ^n)^{⊗ m}` in the standard basis. -/
abbrev SingleTensorPower (n m : ℕ) : Type :=
  (Fin m → Fin n) → ℂ

/-- The `m`-th tensor power `ℋ^{⊗ m}` in the standard basis. -/
abbrev TensorPower {S : ℕ} (N : Fin S → ℕ) (m : ℕ) : Type :=
  (Fin m → MultiIdx N) → ℂ

/-- The diagonal action of `SU(n)` on `(ℂ^n)^{⊗ m}`. -/
def singleTensorRep (n m : ℕ) :
    SU n →* (SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) where
  toFun g :=
    { toFun := fun T α => ∑ β : Fin m → Fin n, (∏ k : Fin m, g.1.1 (α k) (β k)) * T β
      map_add' := fun T₁ T₂ => by
        ext α; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c T => by
        ext α
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        ring }
  map_one' := by
    apply LinearMap.ext; intro T; ext α
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      have ⟨k, hk⟩ : ∃ k, α k ≠ β k := by
        by_contra h; push Not at h; exact hβα (funext h).symm
      have h0 : ∏ j : Fin m, (1 : Matrix (Fin n) (Fin n) ℂ) (α j) (β j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      change (∏ j : Fin m, (1 : Matrix (Fin n) (Fin n) ℂ) (α j) (β j)) * T β = 0
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ α) h
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro T; ext α
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
    have hmul : ∀ β : Fin m → Fin n,
        ∏ k : Fin m, (g₁.1.1 * g₂.1.1) (α k) (β k) =
          ∑ γ : Fin m → Fin n,
            (∏ k : Fin m, g₁.1.1 (α k) (γ k)) * (∏ k : Fin m, g₂.1.1 (γ k) (β k)) := by
      intro β
      simp only [Matrix.mul_apply, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.prod_mul_distrib]
    change ∑ β, (∏ k, (g₁.1.1 * g₂.1.1) (α k) (β k)) * T β = _
    simp_rw [hmul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring

/-- The diagonal action of `K = ProductSU N` on `ℋ^{⊗ m}`. -/
def tensorRep {S : ℕ} (N : Fin S → ℕ) (m : ℕ) :
    ProductSU N →* (TensorPower N m →ₗ[ℂ] TensorPower N m) where
  toFun g :=
    { toFun := fun T α =>
        ∑ β : Fin m → MultiIdx N,
          (∏ k : Fin m, ∏ i : Fin S, (g i).1.1 (α k i) (β k i)) * T β
      map_add' := fun T₁ T₂ => by
        ext α; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c T => by
        ext α
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        ring }
  map_one' := by
    apply LinearMap.ext; intro T; ext α
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα
      have ⟨k, i, hki⟩ : ∃ k i, α k i ≠ β k i := by
        by_contra h; push Not at h
        exact hβα (funext fun k => funext fun i => (h k i).symm)
      have h0 : ∏ j : Fin m, ∏ r : Fin S, (1 : Matrix (Fin (N r)) (Fin (N r)) ℂ) (α j r) (β j r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k)
          (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hki]))
      change (∏ j, ∏ r, (1 : Matrix (Fin (N r)) (Fin (N r)) ℂ) (α j r) (β j r)) * T β = 0
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ α) h
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro T; ext α
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
    have hmul : ∀ β : Fin m → MultiIdx N,
        ∏ k : Fin m, ∏ i : Fin S, ((g₁ i).1.1 * (g₂ i).1.1) (α k i) (β k i) =
          ∑ γ : Fin m → MultiIdx N,
            (∏ k : Fin m, ∏ i : Fin S, (g₁ i).1.1 (α k i) (γ k i)) *
            (∏ k : Fin m, ∏ i : Fin S, (g₂ i).1.1 (γ k i) (β k i)) := by
      intro β
      have hinner : ∀ k : Fin m,
          ∏ i : Fin S, ((g₁ i).1.1 * (g₂ i).1.1) (α k i) (β k i) =
            ∑ c : MultiIdx N,
              (∏ i : Fin S, (g₁ i).1.1 (α k i) (c i)) * (∏ i : Fin S, (g₂ i).1.1 (c i) (β k i)) := by
        intro k
        simp only [Matrix.mul_apply, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.prod_mul_distrib]
      simp_rw [hinner, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.prod_mul_distrib]
    change ∑ β, (∏ k, ∏ i, ((g₁ i).1.1 * (g₂ i).1.1) (α k i) (β k i)) * T β = _
    simp_rw [hmul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring

/-- The coordinate-permutation action of `S_m` on `(ℂ^n)^{⊗ m}`: `(σ · T)(α) = T(α ∘ σ)`. -/
def permSingle (n m : ℕ) :
    Equiv.Perm (Fin m) →* (SingleTensorPower n m →ₗ[ℂ] SingleTensorPower n m) where
  toFun σ :=
    { toFun := fun T α => T (fun k => α (σ k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by apply LinearMap.ext; intro T; ext α; rfl
  map_mul' σ₁ σ₂ := by
    apply LinearMap.ext; intro T; ext α
    rfl

/-- The coordinate-permutation action of `S_m` on `ℋ^{⊗ m}`. -/
def permTensor {S : ℕ} (N : Fin S → ℕ) (m : ℕ) :
    Equiv.Perm (Fin m) →* (TensorPower N m →ₗ[ℂ] TensorPower N m) where
  toFun σ :=
    { toFun := fun T α => T (fun k => α (σ k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by apply LinearMap.ext; intro T; ext α; rfl
  map_mul' σ₁ σ₂ := by
    apply LinearMap.ext; intro T; ext α
    rfl

/-- The symmetric power `Sym^m(ℋ) = (ℋ^{⊗ m})^{S_m}`. -/
def SymPower {S : ℕ} (N : Fin S → ℕ) (m : ℕ) : Submodule ℂ (TensorPower N m) where
  carrier := { T | ∀ σ : Equiv.Perm (Fin m), permTensor N m σ T = T }
  add_mem' {T₁ T₂} h₁ h₂ σ := by rw [map_add, h₁ σ, h₂ σ]
  zero_mem' σ := map_zero _
  smul_mem' c {T} hT σ := by rw [map_smul, hT σ]

/-- The restricted representation of `K = ProductSU N` on `Sym^m(ℋ)`. -/
def symRep {S : ℕ} (N : Fin S → ℕ) (m : ℕ) :
    ProductSU N →* (SymPower N m →ₗ[ℂ] SymPower N m) where
  toFun g :=
    (tensorRep N m g).restrict fun T hT σ => by
      ext α
      change ∑ β : Fin m → MultiIdx N,
          (∏ k : Fin m, ∏ i : Fin S, (g i).1.1 (α (σ k) i) (β k i)) * T β =
        ∑ β : Fin m → MultiIdx N,
          (∏ k : Fin m, ∏ i : Fin S, (g i).1.1 (α k i) (β k i)) * T β
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (MultiIdx N))) _ _ fun β => ?_
      have hTβ : T (fun k => β (σ⁻¹ k)) = T β := congrFun (hT σ⁻¹) β
      have hprod : ∏ k : Fin m, ∏ i : Fin S, (g i).1.1 (α (σ k) i) (β k i) =
          ∏ k : Fin m, ∏ i : Fin S, (g i).1.1 (α k i) (β (σ⁻¹ k) i) := by
        refine Fintype.prod_equiv σ _ _ fun k => ?_
        simp
      change (∏ k, ∏ i, (g i).1.1 (α (σ k) i) (β k i)) * T β =
        (∏ k, ∏ i, (g i).1.1 (α k i) (β (σ⁻¹ k) i)) * T (fun k => β (σ⁻¹ k))
      rw [hprod, hTβ]
  map_one' := by ext T α; exact congrFun (congrArg (fun f => f T.1) (tensorRep N m).map_one) α
  map_mul' g₁ g₂ := by
    ext T α; exact congrFun (congrArg (fun f => f T.1) ((tensorRep N m).map_mul g₁ g₂)) α

/-- A complex linear representation `ρ : G →* (V →ₗ[ℂ] V)` is irreducible if `V` is nontrivial
and has no proper nonzero `G`-invariant subspaces. -/
def IsIrreducibleRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The space of `G`-equivariant linear maps (`Hom_G(V₁, V₂)`). -/
def EquivHom {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : G →* (V₁ →ₗ[ℂ] V₁)) (ρ₂ : G →* (V₂ →ₗ[ℂ] V₂)) : Submodule ℂ (V₁ →ₗ[ℂ] V₂) where
  carrier := { f | ∀ g : G, ∀ v : V₁, f (ρ₁ g v) = ρ₂ g (f v) }
  add_mem' {f₁ f₂} h₁ h₂ g v := by simp [h₁ g v, h₂ g v]
  zero_mem' g v := by simp
  smul_mem' c {f} hf g v := by simp [hf g v]

/-- External tensor product of finite-dimensional representations `ρᵢ` of `SU(Nᵢ)` on
`(∀ i, Fin (d i)) → ℂ`. -/
def prodRep {S : ℕ} {N d : Fin S → ℕ}
    (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))) :
    ProductSU N →* (((∀ i : Fin S, Fin (d i)) → ℂ) →ₗ[ℂ] ((∀ i : Fin S, Fin (d i)) → ℂ)) where
  toFun g :=
    { toFun := fun f a =>
        ∑ b : ∀ i : Fin S, Fin (d i),
          (∏ i : Fin S, ρ i (g i) (Pi.single (b i) 1) (a i)) * f b
      map_add' := fun f₁ f₂ => by
        ext a; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring }
  map_one' := by
    apply LinearMap.ext; intro f; ext a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply, Pi.one_apply, map_one]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have ⟨i, hi⟩ : ∃ i, b i ≠ a i := by
        by_contra h; push Not at h; exact hba (funext h)
      have h0 : ∏ r : Fin S, (Pi.single (b r) (1 : ℂ) : Fin (d r) → ℂ) (a r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.symm])
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro f; ext a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, Pi.mul_apply, map_mul]
    have hmul : ∀ b : ∀ i : Fin S, Fin (d i),
        ∏ i : Fin S, (ρ i (g₁ i) * ρ i (g₂ i)) (Pi.single (b i) 1) (a i) =
          ∑ c : ∀ i : Fin S, Fin (d i),
            (∏ i : Fin S, ρ i (g₁ i) (Pi.single (c i) 1) (a i)) *
            (∏ i : Fin S, ρ i (g₂ i) (Pi.single (b i) 1) (c i)) := by
      intro b
      have hfac : ∀ i : Fin S,
          (ρ i (g₁ i) * ρ i (g₂ i)) (Pi.single (b i) 1) (a i) =
            ∑ k : Fin (d i),
              ρ i (g₁ i) (Pi.single k 1) (a i) * ρ i (g₂ i) (Pi.single (b i) 1) k := by
        intro i
        have hdecomp : ρ i (g₂ i) (Pi.single (b i) 1) =
            ∑ k : Fin (d i), (ρ i (g₂ i) (Pi.single (b i) 1) k) • Pi.single k 1 := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [Module.End.mul_apply, hdecomp, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      simp_rw [hfac, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.prod_mul_distrib]
    change ∑ b, (∏ i, (ρ i (g₁ i) * ρ i (g₂ i)) (Pi.single (b i) 1) (a i)) * f b = _
    simp_rw [hmul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The `S_m`-representation on the Schur–Weyl multiplicity space
`Hom_{SU(n)}(V, (ℂ^n)^{⊗ m})` given by post-composition. -/
def permRepOnHom {n d : ℕ} (m : ℕ)
    (ρ : SU n →* ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))) :
    Equiv.Perm (Fin m) →*
      (EquivHom ρ (singleTensorRep n m) →ₗ[ℂ] EquivHom ρ (singleTensorRep n m)) where
  toFun σ :=
    { toFun := fun f =>
        ⟨(permSingle n m σ).comp f.1, fun g v => by
          simp only [LinearMap.comp_apply, f.2 g v]
          ext α
          change ∑ β : Fin m → Fin n, (∏ k : Fin m, g.1.1 (α (σ k)) (β k)) * f.1 v β =
            ∑ β : Fin m → Fin n, (∏ k : Fin m, g.1.1 (α k) (β k)) * f.1 v (fun k => β (σ k))
          refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))) _ _ fun β => ?_
          have hprod : ∏ k : Fin m, g.1.1 (α (σ k)) (β k) =
              ∏ k : Fin m, g.1.1 (α k) (β (σ⁻¹ k)) := by
            refine Fintype.prod_equiv σ _ _ fun k => ?_; simp
          change (∏ k, g.1.1 (α (σ k)) (β k)) * f.1 v β =
            (∏ k, g.1.1 (α k) (β (σ⁻¹ k))) * f.1 v (fun k => β (σ⁻¹ (σ k)))
          have hcomp : (fun k => β (σ⁻¹ (σ k))) = β := by ext k; simp
          rw [hprod, hcomp]⟩
      map_add' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro v; ext α; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; apply LinearMap.ext; intro v; ext α; rfl }
  map_one' := by
    apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro v; ext α; rfl
  map_mul' σ₁ σ₂ := by
    apply LinearMap.ext; intro f; apply Subtype.ext; apply LinearMap.ext; intro v; ext α; rfl

/-- The diagonal `S_m`-invariant subspace
`(⨂ᵢ Hom_{SU(Nᵢ)}(Vᵢ, (ℂ^{Nᵢ})^{⊗ m}))^{S_m}` whose dimension is the Kronecker multiplicity. -/
def KroneckerSpace {S : ℕ} {N d : Fin S → ℕ}
    (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))) (m : ℕ) :
    Submodule ℂ (PiTensorProduct ℂ fun i : Fin S => EquivHom (ρ i) (singleTensorRep (N i) m)) where
  carrier := { t | ∀ σ : Equiv.Perm (Fin m),
    PiTensorProduct.map (fun i => permRepOnHom m (ρ i) σ) t = t }
  add_mem' {t₁ t₂} h₁ h₂ σ := by rw [map_add, h₁ σ, h₂ σ]
  zero_mem' σ := map_zero _
  smul_mem' c {t} ht σ := by rw [map_smul, ht σ]

theorem main :
    -- 1. Not multiplicity-free in general: for S = 4, N = (2,2,2,2), m = 3,
    --    an irreducible representation of SU(2)⁴ appears in Sym³((ℂ²)⊗⁴) with multiplicity ≥ 2.
    (∃ (d : ℕ) (ρ : ProductSU (fun _ : Fin 4 => 2) →* ((Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))),
      IsIrreducibleRep ρ ∧
        2 ≤ Module.finrank ℂ (EquivHom ρ (symRep (fun _ : Fin 4 => 2) 3))) ∧
    -- 2. For S = 1, Sym^m(ℂ^N) is irreducible (hence multiplicity-free) for all N ≥ 1, m ≥ 0.
    (∀ (N : Fin 1 → ℕ) (_ : 1 ≤ N 0) (m : ℕ), IsIrreducibleRep (symRep N m)) ∧
    -- 3. For S = 2, Sym^m(ℂ^{N₁} ⊗ ℂ^{N₂}) is multiplicity-free for all N₁, N₂ ≥ 1, m ≥ 0.
    (∀ (N d : Fin 2 → ℕ) (_ : ∀ i, 1 ≤ N i) (m : ℕ)
      (ρ : ∀ i : Fin 2, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))),
      (∀ i, IsIrreducibleRep (ρ i)) →
        Module.finrank ℂ (EquivHom (prodRep ρ) (symRep N m)) ≤ 1) ∧
    -- 4. Generalized Schur–Weyl / Kronecker characterization for all S, N, m.
    (∀ (S : ℕ) (N d : Fin S → ℕ) (_ : ∀ i, 1 ≤ N i) (m : ℕ)
      (ρ : ∀ i : Fin S, SU (N i) →* ((Fin (d i) → ℂ) →ₗ[ℂ] (Fin (d i) → ℂ))),
      Nonempty (EquivHom (prodRep ρ) (symRep N m) ≃ₗ[ℂ] KroneckerSpace ρ m) ∧
      ∀ i : Fin S, IsIrreducibleRep (ρ i) →
        Nontrivial (EquivHom (ρ i) (singleTensorRep (N i) m)) →
        IsIrreducibleRep (permRepOnHom m (ρ i))) := by
  sorry

end OMA.S_mo_93454
