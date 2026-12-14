import OMAReductions.R_OpenQuantumProblem35_ame_8_4_open_R2
import Mathlib

-- Step OpenQuantumProblem35.ame_8_4_open.R2.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_8_4_open.R2
-- Credit: @MatEE404
-- H2: every parity character g : L →+ ZMod 2 on a subgroup L of the free abelian group on Config 8 4
-- is realized by unit phases f, with f x * conj (f y) = -(f u * conj (f v)) on every odd relation.
-- Proof: send g into the divisible group AddCircle 2 (1 goes to half a turn), extend it from L to the
-- whole free group by Baer's criterion for divisible groups, and take f x = toCircle (Phi (single x 1)).

open OpenQuantumProblem35

lemma oqp35_half_turn_two :
    (zmultiplesHom (AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ))) ((2 : ℕ) : ℤ) = 0 := by
  rw [zmultiplesHom_apply, ← AddCircle.coe_zsmul]
  norm_num [AddCircle.coe_period]

lemma oqp35_toCircle_one :
    ((AddCircle.toCircle ((1 : ℝ) : AddCircle (2 : ℝ)) : Circle) : ℂ) = -1 := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have h : (2 * Real.pi / 2 * 1 : ℝ) = Real.pi := by ring
  rw [h]
  exact Complex.exp_pi_mul_I

lemma oqp35_star_eq (z : Circle) : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := by
  rw [Circle.coe_inv_eq_conj]
  rfl

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_4_open_R2.H2 := by
  unfold OMA.R_OpenQuantumProblem35_ame_8_4_open_R2.H2
  intro e L g
  let φ0 : ZMod 2 →+ AddCircle (2 : ℝ) :=
    ZMod.lift 2 ⟨zmultiplesHom (AddCircle (2 : ℝ)) ((1 : ℝ) : AddCircle (2 : ℝ)), oqp35_half_turn_two⟩
  have hφ0 : φ0 1 = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    have h1 : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := by simp
    rw [h1]
    simp only [φ0, ZMod.lift_coe, zmultiplesHom_apply, one_smul]
  haveI : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  obtain ⟨Φ, hΦ⟩ :=
    (Module.Baer.of_divisible (AddCircle (2 : ℝ))).extension_property_addMonoidHom
      L.subtype Subtype.val_injective (φ0.comp g)
  refine ⟨fun x => ((AddCircle.toCircle (Φ (e x)) : Circle) : ℂ), fun x => Circle.norm_coe _, ?_⟩
  intro x y u v h hg
  have hr : Φ (e x - e y - e u + e v) = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    have hc := DFunLike.congr_fun hΦ ⟨_, h⟩
    first
      | (rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hg, hφ0] at hc; exact hc)
      | (simp only [AddMonoidHom.coe_comp, Function.comp_apply, hg, hφ0] at hc; exact hc)
      | simpa [hg, hφ0] using hc
  rw [map_add, map_sub, map_sub] at hr
  have hsplit : Φ (e x) - Φ (e y) = (Φ (e u) - Φ (e v)) + ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    rw [← hr]
    abel
  have hcirc : AddCircle.toCircle (Φ (e x)) * (AddCircle.toCircle (Φ (e y)))⁻¹ =
      AddCircle.toCircle (Φ (e u)) * (AddCircle.toCircle (Φ (e v)))⁻¹ *
        AddCircle.toCircle ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    have h' := congrArg AddCircle.toCircle hsplit
    first
      | (simp only [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg] at h'; exact h')
      | (rw [← AddCircle.toCircle_neg, ← AddCircle.toCircle_neg, ← AddCircle.toCircle_add,
          ← AddCircle.toCircle_add, ← AddCircle.toCircle_add, ← sub_eq_add_neg, ← sub_eq_add_neg,
          hsplit]; done)
  have key : ((AddCircle.toCircle (Φ (e x)) : Circle) : ℂ) *
        star ((AddCircle.toCircle (Φ (e y)) : Circle) : ℂ) =
      -(((AddCircle.toCircle (Φ (e u)) : Circle) : ℂ) *
        star ((AddCircle.toCircle (Φ (e v)) : Circle) : ℂ)) := by
    rw [oqp35_star_eq, oqp35_star_eq, ← Circle.coe_mul, ← Circle.coe_mul, hcirc]
    simp only [Circle.coe_mul, oqp35_toCircle_one]
    ring
  exact key
