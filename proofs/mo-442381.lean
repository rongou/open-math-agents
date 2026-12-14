import OMAStatements.S_mo_442381
import Mathlib.Tactic

noncomputable def W7_442381_v (a : Fin 3 → ℝ) : {x : Fin 4 → ℝ // x ≠ 0} :=
  ⟨![a 0, a 1, a 2, 1], fun h => by have := congrFun h 3; simp at this⟩

theorem W7_442381_cont : Continuous W7_442381_v := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442381.main) := by
  intro h
  apply h
  have hc : Continuous (fun a : Fin 3 → ℝ =>
      (Quotient.mk OMA.S_mo_442381.projSetoid (W7_442381_v a) : OMA.S_mo_442381.RP3)) :=
    continuous_quotient_mk'.comp W7_442381_cont
  have hrange : Set.range (fun a : Fin 3 → ℝ =>
      (Quotient.mk OMA.S_mo_442381.projSetoid (W7_442381_v a) : OMA.S_mo_442381.RP3))
      = OMA.S_mo_442381.RP2Subᶜ := by
    ext p
    constructor
    · rintro ⟨a, rfl⟩ ⟨x, hx3, hx⟩
      have hx' : ∃ c : ℝ, c ≠ 0 ∧ (W7_442381_v a).val = c • x.val := Quotient.exact hx
      obtain ⟨c, hc0, hcx⟩ := hx'
      have := congrFun hcx 3
      simp [W7_442381_v, hx3] at this
    · intro hp
      induction p using Quotient.inductionOn with
      | h x =>
        have hx3 : x.val 3 ≠ 0 := fun h0 => hp ⟨x, h0, rfl⟩
        refine ⟨![x.val 0 / x.val 3, x.val 1 / x.val 3, x.val 2 / x.val 3], ?_⟩
        apply Quotient.sound
        show ∃ c : ℝ, c ≠ 0 ∧ (W7_442381_v _).val = c • x.val
        refine ⟨(x.val 3)⁻¹, inv_ne_zero hx3, ?_⟩
        funext i
        fin_cases i <;> simp [W7_442381_v] <;> field_simp
  rw [← hrange]
  exact isConnected_range hc
