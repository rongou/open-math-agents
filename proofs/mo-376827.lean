import OMAStatements.S_mo_376827
import Mathlib

namespace Pre0Mo376827
open OMA.S_mo_376827

theorem crystal : crystalMultiplicity = 1 := by
  decide +kernel

def U : Submodule ℂ Sl3 where
  carrier := {x | x.val 2 0 = 0 ∧ x.val 2 1 = 0 ∧ x.val 2 2 = 0}
  add_mem' := by
    rintro a b ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [*]
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [*]

theorem ad_val (a x : Sl3) : (ad a x).val = a.val * x.val - x.val * a.val := rfl

theorem dem_le : demazureModule ≤ U := by
  apply sInf_le
  refine ⟨?_, ?_, ?_⟩
  · show (extremal.val 2 0 = 0 ∧ extremal.val 2 1 = 0 ∧ extremal.val 2 2 = 0)
    simp [extremal]
  · rintro x ⟨h1, h2, h3⟩
    show ((ad e1 x).val 2 0 = 0 ∧ (ad e1 x).val 2 1 = 0 ∧ (ad e1 x).val 2 2 = 0)
    rw [ad_val]
    simp [e1, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, h1, h2, h3]
  · rintro x ⟨h1, h2, h3⟩
    show ((ad e2 x).val 2 0 = 0 ∧ (ad e2 x).val 2 1 = 0 ∧ (ad e2 x).val 2 2 = 0)
    rw [ad_val]
    simp [e2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, h1, h2, h3]

theorem inter_bot : (demazureModule ⊓ ((ad h1).ker ⊓ (ad h2).ker) ⊓
    ((ad e1 ∘ₗ ad e1).ker ⊓ (ad e2).ker) : Submodule ℂ Sl3) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨hD, hh1, -⟩, -, he2⟩
  obtain ⟨u1, u2, u3⟩ := dem_le hD
  have hh : (ad h1 x).val = 0 := by rw [LinearMap.mem_ker.mp hh1]; rfl
  have he : (ad e2 x).val = 0 := by rw [LinearMap.mem_ker.mp he2]; rfl
  rw [ad_val] at hh he
  have a01 := congrFun (congrFun hh 0) 1
  have a02 := congrFun (congrFun hh 0) 2
  have a10 := congrFun (congrFun hh 1) 0
  have a12 := congrFun (congrFun hh 1) 2
  have b12 := congrFun (congrFun he 1) 2
  have tr : x.val 0 0 + x.val 1 1 + x.val 2 2 = 0 := by
    have := x.property
    have h2 : Matrix.trace x.val = 0 := this
    simpa [Matrix.trace, Fin.sum_univ_three] using h2
  simp [h1, e2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply] at a01 a02 a10 a12 b12
  have x11 : x.val 1 1 = 0 := by linear_combination u3 - b12
  have x00 : x.val 0 0 = 0 := by linear_combination tr - x11 - u3
  have x01 : x.val 0 1 = 0 := a01
  have x10 : x.val 1 0 = 0 := by linear_combination -a10 / 2
  have x12 : x.val 1 2 = 0 := a12
  rw [Submodule.mem_bot]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [*]

end Pre0Mo376827

theorem OMA.solution : type_of% @OMA.S_mo_376827.main := by
  refine ⟨?_, Pre0Mo376827.crystal⟩
  show Module.finrank ℂ _ = 0
  rw [Pre0Mo376827.inter_bot]
  exact finrank_bot ℂ _
