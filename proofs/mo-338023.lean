import OMAStatements.S_mo_338023
import Mathlib
open OMA.S_mo_338023
private noncomputable def act : Bool → ℂ → ℂ
  | false => id
  | true => Complex.conjCLE
private theorem dconj (z : ℂ) : fderiv ℝ (act true) z = Complex.conjCLE.toContinuousLinearMap := Complex.conjCLE.toContinuousLinearMap.fderiv
private theorem did (z : ℂ) : fderiv ℝ (act false) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
private noncomputable def mu (a _b : Bool) (x y : ℂ) := x + act a y
theorem OMA.solution : type_of% @OMA.S_mo_338023.main := by
  refine ⟨mu, fun a x => -act a x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c x y z
    cases a <;> cases b <;> cases c <;> simp [mu, act, add_assoc]
  · intro a x
    cases a <;> simp [mu, act]
  · intro a b
    cases a
    · exact contDiff_fst.add contDiff_snd
    · exact contDiff_fst.add (Complex.conjCLE.toContinuousLinearMap.contDiff.comp contDiff_snd)
  · intro a
    cases a
    · exact contDiff_id.neg
    · exact Complex.conjCLE.toContinuousLinearMap.contDiff.neg
  · intro v w
    have hf (u : ℂ) : field mu u = fun _ => u := by
      funext x
      unfold field mu
      rw [fderiv_const_add, did]
      rfl
    simp [bracket, hf, VectorField.lieBracket]
  · rintro ⟨J, h0, -, hl, hr⟩
    have hd : fderiv ℝ (mu true false 0) 0 = Complex.conjCLE.toContinuousLinearMap := by
      rw [show mu true false 0 = act true by funext; simp [mu], dconj]
    have h := hl true false 0 0 1
    have k := hr false true 0 0 1
    rw [hd] at h
    simp [mu, act, h0] at h k
    have he : -Complex.I = Complex.I := h.trans k.symm
    exact Complex.I_ne_zero (by linear_combination -he / 2)
