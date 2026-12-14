import OMAStatements.S_mo_301548
import Mathlib.Algebra.QuaternionBasis

open OMA.S_mo_301548
open scoped Quaternion

namespace OMA.P_mo_301548

theorem aux {K : Type*} [Field K] (a u v : K) (h : u ^ 2 + u * v - a * v ^ 2 ≠ 0) :
    u * v * (u * v + u ^ 2 - v ^ 2 * a)⁻¹ + u ^ 2 * (u * v + u ^ 2 - v ^ 2 * a)⁻¹ -
      v ^ 2 * a * (u * v + u ^ 2 - v ^ 2 * a)⁻¹ = 1 := by
  rw [← add_mul, ← sub_mul]
  exact mul_inv_cancel₀ (by intro h'; apply h; linear_combination h')

/-- Forward basis: i, w j, i (w j) with w = u + v i. -/
def fwd (K : Type*) [Field K] (a b u v : K) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b] a 1 (b * (u ^ 2 + u * v - a * v ^ 2)) where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, u, v⟩
  k := ⟨0, 0, a * v, u + v⟩
  i_mul_i := by ext <;> simp <;> ring
  j_mul_j := by ext <;> simp <;> ring
  i_mul_j := by ext <;> simp <;> ring
  j_mul_i := by ext <;> simp <;> ring

/-- Backward basis. -/
def bwd (K : Type*) [Field K] (a b u v : K) (hN : u ^ 2 + u * v - a * v ^ 2 ≠ 0) :
    QuaternionAlgebra.Basis ℍ[K,a,1,b * (u ^ 2 + u * v - a * v ^ 2)] a 1 b where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, (u + v) / (u ^ 2 + u * v - a * v ^ 2), -v / (u ^ 2 + u * v - a * v ^ 2)⟩
  k := ⟨0, 0, -(a * v) / (u ^ 2 + u * v - a * v ^ 2), u / (u ^ 2 + u * v - a * v ^ 2)⟩
  i_mul_i := by ext <;> simp <;> ring
  j_mul_j := by
    have hX := mul_inv_cancel₀ hN
    have hY : (u * v + u ^ 2 - v ^ 2 * a) * (u * v + u ^ 2 - v ^ 2 * a)⁻¹ = 1 :=
      mul_inv_cancel₀ (by intro h; apply hN; linear_combination h)
    ext <;> simp <;> first | ring1 | linear_combination (b * (u ^ 2 + u * v - a * v ^ 2) * (u ^ 2 + u * v - a * v ^ 2)⁻¹ + b) * hX
  i_mul_j := by ext <;> simp <;> ring
  j_mul_i := by ext <;> simp <;> ring

end OMA.P_mo_301548

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro K _ _ a b u v _ N hN0
  have hN : u ^ 2 + u * v - a * v ^ 2 ≠ 0 := hN0
  have hX := mul_inv_cancel₀ hN
  have hY : (u * v + u ^ 2 - v ^ 2 * a) * (u * v + u ^ 2 - v ^ 2 * a)⁻¹ = 1 :=
    mul_inv_cancel₀ (by intro h; apply hN; linear_combination h)
  refine ⟨AlgEquiv.ofAlgHom (OMA.P_mo_301548.fwd K a b u v).liftHom
    (OMA.P_mo_301548.bwd K a b u v hN).liftHom ?_ ?_⟩
  · apply QuaternionAlgebra.hom_ext
    · ext <;> simp [QuaternionAlgebra.Basis.lift, OMA.P_mo_301548.fwd,
        OMA.P_mo_301548.bwd, QuaternionAlgebra.Basis.self]
    · ext <;> simp [QuaternionAlgebra.Basis.lift, OMA.P_mo_301548.fwd,
        OMA.P_mo_301548.bwd, QuaternionAlgebra.Basis.self] <;> first | ring1 | linear_combination hX
  · apply QuaternionAlgebra.hom_ext
    · ext <;> simp [QuaternionAlgebra.Basis.lift, OMA.P_mo_301548.fwd,
        OMA.P_mo_301548.bwd, QuaternionAlgebra.Basis.self]
    · ext <;> simp [QuaternionAlgebra.Basis.lift, OMA.P_mo_301548.fwd,
        OMA.P_mo_301548.bwd, QuaternionAlgebra.Basis.self] <;> first | ring1 | linear_combination hX
