import OMAStatements.S_mo_312910
import Mathlib.Tactic

open OMA.S_mo_312910

theorem W12norm_one {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) (ha : a ≠ 0) :
    ‖‖a‖⁻¹ • a‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]

noncomputable def W12fw (n : ℕ) (a : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0}) :
    {v : EuclideanSpace ℝ (Fin (n + 1)) // ‖v‖ = 1} :=
  ⟨‖a.1‖⁻¹ • a.1, W12norm_one a.1 a.2⟩

theorem W12fw_wd (n : ℕ) : ∀ a b : {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0},
    (posRaySetoid n).r a b → W12fw n a = W12fw n b := by
  rintro a b ⟨r, hr, h⟩
  apply Subtype.ext
  show ‖a.1‖⁻¹ • a.1 = ‖b.1‖⁻¹ • b.1
  have hb : ‖b.1‖ ≠ 0 := norm_ne_zero_iff.2 b.2
  rw [h, norm_smul, Real.norm_of_nonneg hr.le, smul_smul]
  congr 1
  field_simp

theorem W12fw_cont (n : ℕ) : Continuous (W12fw n) := by
  apply Continuous.subtype_mk
  exact ((continuous_subtype_val.norm).inv₀ (fun a => norm_ne_zero_iff.2 a.2)).smul
    continuous_subtype_val

theorem OMA.solution : type_of% @OMA.S_mo_312910.main := by
  intro n
  refine ⟨{
    toFun := Quotient.lift (W12fw n) (W12fw_wd n)
    invFun := fun u => Quotient.mk (posRaySetoid n) ⟨u.1, fun h => by
      have := u.2
      rw [h, norm_zero] at this
      exact zero_ne_one this⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      apply Quotient.sound
      exact ⟨‖a.1‖⁻¹, inv_pos.2 (norm_pos_iff.2 a.2), rfl⟩
  · intro u
    apply Subtype.ext
    show ‖u.1‖⁻¹ • u.1 = u.1
    rw [u.2, inv_one, one_smul]
  · exact (W12fw_cont n).quotient_lift _
  · exact continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)
