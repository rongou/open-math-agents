import Mathlib.Algebra.Field.Rat
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace OMA.S_mo_215753

/-- The wreath product `G ≀ S_m = G^m ⋊ S_m`, where `S_m` acts on `G^m` by permuting coordinates. -/
structure WreathProd (G : Type*) (m : ℕ) where
  base : Fin m → G
  perm : Equiv.Perm (Fin m)

instance {G : Type*} [Group G] {m : ℕ} : Group (WreathProd G m) where
  one := ⟨fun _ => 1, 1⟩
  mul x y := ⟨fun i => x.base i * y.base (x.perm⁻¹ i), x.perm * y.perm⟩
  inv x := ⟨fun i => (x.base (x.perm i))⁻¹, x.perm⁻¹⟩
  mul_assoc x y z := by
    cases x; cases y; cases z
    apply congrArg₂ WreathProd.mk
    · funext i
      exact mul_assoc _ _ _
    · exact mul_assoc _ _ _
  one_mul x := by
    cases x
    apply congrArg₂ WreathProd.mk
    · funext i
      exact one_mul _
    · exact one_mul _
  mul_one x := by
    cases x
    apply congrArg₂ WreathProd.mk
    · funext i
      exact mul_one _
    · exact mul_one _
  inv_mul_cancel x := by
    cases x
    apply congrArg₂ WreathProd.mk
    · funext i
      show (_ * _) = 1
      simp
    · exact inv_mul_cancel _

/-- A `ℚ`-linear representation of a group `H` on a `ℚ`-vector space. -/
structure GroupRep (H : Type*) [Group H] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module ℚ carrier
  rho : H →* (carrier →ₗ[ℚ] carrier)

instance {H : Type*} [Group H] (R : GroupRep H) : AddCommGroup R.carrier := R.addCommGroup
instance {H : Type*} [Group H] (R : GroupRep H) : Module ℚ R.carrier := R.module

/-- An `H`-invariant `ℚ`-linear subspace of a representation `R`. -/
structure Subrep {H : Type*} [Group H] (R : GroupRep H) where
  sub : Submodule ℚ R.carrier
  inv : ∀ (h : H) {v : R.carrier}, v ∈ sub → R.rho h v ∈ sub

/-- A representation is indecomposable if it is nontrivial and admits no nontrivial direct-sum
decomposition into two invariant subspaces. -/
def IsIndecomposableRep {H : Type*} [Group H] (R : GroupRep H) : Prop :=
  Nontrivial R.carrier ∧
    ∀ (A B : Subrep R), IsCompl A.sub B.sub → A.sub = ⊥ ∨ B.sub = ⊥

/-- An `H`-equivariant `ℚ`-linear isomorphism between two representations of `H`. -/
structure RepIso {H : Type*} [Group H] (R₁ R₂ : GroupRep H) where
  toLinearEquiv : R₁.carrier ≃ₗ[ℚ] R₂.carrier
  equivariant : ∀ (h : H) (v : R₁.carrier), toLinearEquiv (R₁.rho h v) = R₂.rho h (toLinearEquiv v)

/-- A module over the free associative algebra `ℚ⟨u, v⟩`: a `ℚ`-vector space equipped with two
arbitrary `ℚ`-linear endomorphisms. -/
structure TwoEndMod where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module ℚ carrier
  opU : carrier →ₗ[ℚ] carrier
  opV : carrier →ₗ[ℚ] carrier

instance (M : TwoEndMod) : AddCommGroup M.carrier := M.addCommGroup
instance (M : TwoEndMod) : Module ℚ M.carrier := M.module

/-- A `ℚ⟨u, v⟩`-submodule: a `ℚ`-linear subspace closed under both endomorphisms. -/
structure TwoEndSubmod (M : TwoEndMod) where
  sub : Submodule ℚ M.carrier
  invU : ∀ {w : M.carrier}, w ∈ sub → M.opU w ∈ sub
  invV : ∀ {w : M.carrier}, w ∈ sub → M.opV w ∈ sub

/-- A `ℚ⟨u, v⟩`-module is indecomposable if it is nontrivial and admits no nontrivial direct-sum
decomposition into two `ℚ⟨u, v⟩`-submodules. -/
def IsIndecomposableTwoEnd (M : TwoEndMod) : Prop :=
  Nontrivial M.carrier ∧
    ∀ (A B : TwoEndSubmod M), IsCompl A.sub B.sub → A.sub = ⊥ ∨ B.sub = ⊥

/-- An isomorphism of `ℚ⟨u, v⟩`-modules. -/
structure TwoEndIso (M₁ M₂ : TwoEndMod) where
  toLinearEquiv : M₁.carrier ≃ₗ[ℚ] M₂.carrier
  commU : ∀ (w : M₁.carrier), toLinearEquiv (M₁.opU w) = M₂.opU (toLinearEquiv w)
  commV : ∀ (w : M₁.carrier), toLinearEquiv (M₁.opV w) = M₂.opV (toLinearEquiv w)

/-- For every `d ≥ 1` and `m ≥ 2`, the wreath product `ℤ^d ≀ S_m` has wild representation type
over `ℚ`: there exists a construction mapping every `ℚ⟨u, v⟩`-module `M` (a `ℚ`-vector space with
two arbitrary `ℚ`-linear endomorphisms) to a `ℚ`-linear representation `Φ M` of `ℤ^d ≀ S_m` that
preserves finite-dimensionality, preserves indecomposability, and both preserves and reflects
isomorphism. In particular, classifying the finite-dimensional indecomposable `ℚ`-representations
of `ℤ^n ≀ S_n` (for any `n ≥ 2`) is representation-wild. -/
theorem main :
    ∀ (d m : ℕ), 1 ≤ d → 2 ≤ m →
      ∃ Φ : TwoEndMod → GroupRep (WreathProd (Multiplicative (Fin d → ℤ)) m),
        (∀ M : TwoEndMod, Module.Finite ℚ M.carrier → Module.Finite ℚ (Φ M).carrier) ∧
        (∀ M : TwoEndMod, IsIndecomposableTwoEnd M → IsIndecomposableRep (Φ M)) ∧
        (∀ M₁ M₂ : TwoEndMod, Nonempty (RepIso (Φ M₁) (Φ M₂)) ↔ Nonempty (TwoEndIso M₁ M₂)) := by
  sorry

end OMA.S_mo_215753
