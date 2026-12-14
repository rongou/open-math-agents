import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.NumberTheory.LocalField.Basic

/-!
MathOverflow 291589, https://mathoverflow.net/questions/291589

For a finite Galois extension of a nonarchimedean local field, its absolute
inertia group is normal in the base field's absolute inertia group and has
finite index. Both use the same valuation on a common algebraic closure.
-/

namespace OMA.S_mo_291589

/-- Automorphisms preserving the valuation and acting trivially on its residue field. -/
def inertia {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | (∀ x, v (σ x) = v x) ∧ ∀ x, v x ≤ 1 → v (σ x - x) < 1}
  one_mem' := by
    change (∀ x : L, v ((1 : L ≃ₐ[K] L) x) = v x) ∧
      (∀ x : L, v x ≤ 1 → v ((1 : L ≃ₐ[K] L) x - x) < 1)
    simp [zero_lt_one]
  mul_mem' {σ τ} hσ hτ := by
    change (∀ x, v (σ x) = v x) ∧ (∀ x, v x ≤ 1 → v (σ x - x) < 1) at hσ
    change (∀ x, v (τ x) = v x) ∧ (∀ x, v x ≤ 1 → v (τ x - x) < 1) at hτ
    constructor
    · intro x
      rw [AlgEquiv.mul_apply, hσ.1, hτ.1]
    · intro x hx
      have hτx : v (τ x) ≤ 1 := by rwa [hτ.1]
      rw [AlgEquiv.mul_apply, ← sub_add_sub_cancel (σ (τ x)) (τ x) x]
      exact v.map_add_lt (hσ.2 (τ x) hτx) (hτ.2 x hx)
  inv_mem' {σ} hσ := by
    change (∀ x, v (σ x) = v x) ∧ (∀ x, v x ≤ 1 → v (σ x - x) < 1) at hσ
    have hval (x : L) : v (σ.symm x) = v x := by
      simpa only [AlgEquiv.apply_symm_apply] using (hσ.1 (σ.symm x)).symm
    refine ⟨hval, fun x hx ↦ ?_⟩
    have h := hσ.2 (σ.symm x) ((hval x).trans_le hx)
    rw [AlgEquiv.apply_symm_apply] at h
    change v (σ.symm x - x) < 1
    rwa [v.map_sub_swap (σ.symm x) x]

theorem main :
    ∀ (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (E : IntermediateField K (AlgebraicClosure K))
      [FiniteDimensional K E] [IsGalois K E]
      (Γ : Type*) [LinearOrderedCommGroupWithZero Γ]
      (v : Valuation (AlgebraicClosure K) Γ),
      (v.comap (algebraMap K (AlgebraicClosure K))).Compatible →
      let I := inertia (K := K) v
      let I' := E.fixingSubgroup.subgroupOf I
      I'.Normal ∧ Finite (I ⧸ I') := by
  sorry

end OMA.S_mo_291589
