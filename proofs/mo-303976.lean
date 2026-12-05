import OMAStatements.S_mo_303976
import Mathlib

namespace Aux303976

abbrev Mt := Matrix (Fin 2) (Fin 2) ℝ

def J : Mt := !![0, -1; 1, 0]
def J' : Mt := !![1, -2; 1, -1]

lemma J_sq : J * J = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]

lemma J'_sq : J' * J' = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J', Matrix.mul_apply, Fin.sum_univ_two]

lemma det_ne (g : Mtˣ) : (g : Mt).det ≠ 0 :=
  (g.isUnit.map Matrix.detMonoidHom).ne_zero

lemma pos_J (g : Mtˣ) (h : Commute (g : Mt) J) : 0 < (g : Mt).det := by
  have hg : (g : Mt) * J = J * (g : Mt) := h
  have h00 := congrFun (congrFun hg 0) 0
  have h01 := congrFun (congrFun hg 0) 1
  simp [J, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have e1 : (g : Mt) 0 1 = -(g : Mt) 1 0 := by linarith
  have e2 : (g : Mt) 1 1 = (g : Mt) 0 0 := by linarith
  have hne := det_ne g
  have hnn : 0 ≤ (g : Mt).det := by
    rw [Matrix.det_fin_two, e1, e2]
    nlinarith [sq_nonneg ((g : Mt) 0 0), sq_nonneg ((g : Mt) 1 0)]
  exact lt_of_le_of_ne hnn (Ne.symm hne)

lemma pos_J' (g : Mtˣ) (h : Commute (g : Mt) J') : 0 < (g : Mt).det := by
  have hg : (g : Mt) * J' = J' * (g : Mt) := h
  have h00 := congrFun (congrFun hg 0) 0
  have h10 := congrFun (congrFun hg 1) 0
  simp [J', Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  have e1 : (g : Mt) 0 1 = -2 * (g : Mt) 1 0 := by linarith
  have e2 : (g : Mt) 1 1 = (g : Mt) 0 0 - 2 * (g : Mt) 1 0 := by linarith
  have hne := det_ne g
  have hnn : 0 ≤ (g : Mt).det := by
    rw [Matrix.det_fin_two, e1, e2]
    nlinarith [sq_nonneg ((g : Mt) 0 0 - (g : Mt) 1 0), sq_nonneg ((g : Mt) 1 0)]
  exact lt_of_le_of_ne hnn (Ne.symm hne)

def P : Subgroup Mtˣ where
  carrier := {g | 0 < (g : Mt).det}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [Units.val_mul, Matrix.det_mul]
    exact mul_pos ha hb
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    have h : (a : Mt).det * ((a⁻¹ : Mtˣ) : Mt).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    by_contra hneg
    push_neg at hneg
    nlinarith

def d : Mtˣ := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1],
  by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
  by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

end Aux303976

open Aux303976

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303976.main) := by
  intro h
  have key := h 2 ℝ ℂ ℂ (Complex.liftAux J J_sq) (Complex.liftAux J' J'_sq)
  have hle : OMA.S_mo_303976.aut (Set.range (Complex.liftAux J J_sq)) ⊔
      OMA.S_mo_303976.aut (Set.range (Complex.liftAux J' J'_sq)) ≤ P := by
    apply sup_le
    · intro g hg
      have hg' : ∀ x ∈ Set.range (Complex.liftAux J J_sq), Commute (g : Mt) x := hg
      exact pos_J g (hg' J ⟨Complex.I, Complex.liftAux_apply_I _ _⟩)
    · intro g hg
      have hg' : ∀ x ∈ Set.range (Complex.liftAux J' J'_sq), Commute (g : Mt) x := hg
      exact pos_J' g (hg' J' ⟨Complex.I, Complex.liftAux_apply_I _ _⟩)
  have hd : d ∈ OMA.S_mo_303976.aut (Set.range (Complex.liftAux J J_sq) ∩
      Set.range (Complex.liftAux J' J'_sq)) := by
    change ∀ x ∈ Set.range (Complex.liftAux J J_sq) ∩ Set.range (Complex.liftAux J' J'_sq),
      Commute ((d : Mtˣ) : Mt) x
    rintro x ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
    rw [Complex.liftAux_apply, Complex.liftAux_apply] at hw
    rw [Complex.liftAux_apply]
    have h00 := congrFun (congrFun hw 0) 0
    have h11 := congrFun (congrFun hw 1) 1
    have h10 := congrFun (congrFun hw 1) 0
    simp [J, J', Matrix.algebraMap_matrix_apply] at h00 h11 h10
    have hz : z.im = 0 := by linarith
    rw [hz, zero_smul, add_zero]
    exact Algebra.commute_algebraMap_right _ _
  rw [← key] at hd
  have hpos : 0 < ((d : Mtˣ) : Mt).det := hle hd
  norm_num [d, Matrix.det_fin_two_of] at hpos
