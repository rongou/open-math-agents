import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_236540

/-- A rank-2 lattice in C, presenting the complex elliptic curve C / Lambda. -/
structure ComplexLattice where
  ω₁ : ℂ
  ω₂ : ℂ
  nondeg : ω₁.re * ω₂.im - ω₁.im * ω₂.re ≠ 0

/-- The additive subgroup of C generated over Z by the basis vectors of a lattice. -/
def ComplexLattice.points (Λ : ComplexLattice) : AddSubgroup ℂ where
  carrier := { z : ℂ | ∃ a b : ℤ, z = (a : ℂ) * Λ.ω₁ + (b : ℂ) * Λ.ω₂ }
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    push_cast
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    push_cast
    ring

/-- The Z-module of homomorphisms (isogenies and zero) between C / Λ₁ and C / Λ₂. -/
def IsogenyHom (Λ₁ Λ₂ : ComplexLattice) : Submodule ℤ ℂ where
  carrier := { α : ℂ | ∀ z ∈ Λ₁.points, α * z ∈ Λ₂.points }
  add_mem' := by
    intro α β hα hβ z hz
    rw [add_mul]
    exact Λ₂.points.add_mem (hα z hz) (hβ z hz)
  zero_mem' := by
    intro z _
    simp [Λ₂.points.zero_mem]
  smul_mem' := by
    intro n α hα z hz
    rw [zsmul_eq_mul, mul_assoc]
    have hmem := hα z hz
    rw [← zsmul_eq_mul]
    exact Λ₂.points.zsmul_mem hmem n

/-- The endomorphism ring of the complex elliptic curve C / Λ. -/
def EndRing (Λ : ComplexLattice) : Subring ℂ where
  carrier := { α : ℂ | ∀ z ∈ Λ.points, α * z ∈ Λ.points }
  mul_mem' := by
    intro α β hα hβ z hz
    rw [mul_assoc]
    exact hα (β * z) (hβ z hz)
  one_mem' := by
    intro z hz
    simpa using hz
  add_mem' := by
    intro α β hα hβ z hz
    rw [add_mul]
    exact Λ.points.add_mem (hα z hz) (hβ z hz)
  zero_mem' := by
    intro z _
    simp [Λ.points.zero_mem]
  neg_mem' := by
    intro α hα z hz
    rw [neg_mul]
    exact Λ.points.neg_mem (hα z hz)

/-- A complex lattice has ordinary-type (CM) endomorphism ring when End(C / Λ) has Z-rank 2. -/
def IsOrdinaryLattice (Λ : ComplexLattice) : Prop :=
  Module.finrank ℤ (EndRing Λ) = 2

/-- Structure and rank theorem for the group of isogenies between two ordinary elliptic curves.

1. Over any field (including finite fields), if End(E₁) is a free Z-module of rank 2 and
   Hom(E₁, E₂) is a torsion-free Z-module admitting a nonzero isogeny phi and dual isogeny
   phi_hat of degree d > 0 (with phi_hat o phi = [d] and phi o phi_hat = [d]), then
   Hom(E₁, E₂) is a free Z-module of rank 2, isomorphic to a finite-index submodule of End(E₁)
   containing d * End(E₁).
2. For any complex elliptic curve C / Λ, End(C / Λ) is free over Z of rank 1 or 2; and
   whenever Hom(C / Λ₁, C / Λ₂) is nonzero, there exists a concrete dual isogeny of degree d > 0.
3. For any two ordinary-type (rank-2 endomorphism ring) elliptic curves C / Λ₁ and C / Λ₂,
   Hom(C / Λ₁, C / Λ₂) is always a free Z-module of rank strictly 0 (when non-isogenous) or 2
   (when isogenous); ranks 1, 3, and 4 never occur.
4. Both ranks 2 (even with distinct endomorphism rings) and 0 occur among ordinary-type curves. -/
theorem main :
    (∀ (E₁ : Type) [Ring E₁] [Module.Free ℤ E₁] [Module.Finite ℤ E₁],
      Module.finrank ℤ E₁ = 2 →
      ∀ (H : Type) [AddCommGroup H] [NoZeroSMulDivisors ℤ H],
      ∀ (postΦ : E₁ →ₗ[ℤ] H) (preDual : H →ₗ[ℤ] E₁) (d : ℕ), 0 < d →
      (∀ α : E₁, preDual (postΦ α) = (d : ℤ) • α) →
      (∀ ψ : H, postΦ (preDual ψ) = (d : ℤ) • ψ) →
        Module.Free ℤ H ∧
        Module.finrank ℤ H = 2 ∧
        Nonempty (H ≃ₗ[ℤ] (Fin 2 → ℤ)) ∧
        Function.Injective preDual ∧
        ∀ α : E₁, (d : ℤ) • α ∈ LinearMap.range preDual) ∧
    (∀ Λ : ComplexLattice,
      Module.Free ℤ (EndRing Λ) ∧
      (Module.finrank ℤ (EndRing Λ) = 1 ∨ Module.finrank ℤ (EndRing Λ) = 2)) ∧
    (∀ Λ₁ Λ₂ : ComplexLattice,
      IsogenyHom Λ₁ Λ₂ ≠ ⊥ →
      ∃ (α : ℂ) (α_hat : ℂ) (d : ℕ),
        α ∈ IsogenyHom Λ₁ Λ₂ ∧
        α_hat ∈ IsogenyHom Λ₂ Λ₁ ∧
        0 < d ∧
        α_hat * α = (d : ℂ) ∧
        α * α_hat = (d : ℂ)) ∧
    (∀ Λ₁ Λ₂ : ComplexLattice,
      IsOrdinaryLattice Λ₁ → IsOrdinaryLattice Λ₂ →
        Module.Free ℤ (IsogenyHom Λ₁ Λ₂) ∧
        (IsogenyHom Λ₁ Λ₂ = ⊥ → Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 0) ∧
        (IsogenyHom Λ₁ Λ₂ ≠ ⊥ →
          Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2 ∧
          Nonempty (IsogenyHom Λ₁ Λ₂ ≃ₗ[ℤ] (Fin 2 → ℤ))) ∧
        (Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 0 ∨
          Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2)) ∧
    (∃ Λ₁ Λ₂ : ComplexLattice,
      IsOrdinaryLattice Λ₁ ∧ IsOrdinaryLattice Λ₂ ∧
      (EndRing Λ₁ : Set ℂ) ≠ (EndRing Λ₂ : Set ℂ) ∧
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₂) = 2) ∧
    (∃ Λ₁ Λ₃ : ComplexLattice,
      IsOrdinaryLattice Λ₁ ∧ IsOrdinaryLattice Λ₃ ∧
      Module.finrank ℤ (IsogenyHom Λ₁ Λ₃) = 0) := by
  sorry

end OMA.S_mo_236540
