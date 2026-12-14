import OMAStatements.S_mo_372406
import Mathlib

/-! The doubling map `x ↦ 2 • x` of `ℝ/ℤ` is a covering map (Mathlib's `nsmul` covering of `AddCircle`).
For `|a - b| ≤ 1/4` both `a - b` and `2(a - b)` have absolute value at most `1/2`, so their circle norms are
their absolute values, and distances double. If `2 • γ t = x + t` along a path `γ`, then
`h t = γ t - t/2` satisfies `2 • h t = x` for all `t`; a continuous map whose doubles are constant is
constant (lifting uniqueness for the covering), so `γ 1 = γ 0 + 1/2 ≠ γ 0`. -/

namespace OMA.Helpers

open OMA.S_mo_372406

theorem cover372406 : IsCoveringMap (fun x : AddCircle (1 : ℝ) => (2 : ℕ) • x) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap

theorem norm372406 {x : ℝ} (hx : |x| ≤ 1 / 2) : ‖(x : AddCircle (1 : ℝ))‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hx)

end OMA.Helpers

open OMA.S_mo_372406 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_372406.main := by
  refine ⟨fun x : AddCircle (1 : ℝ) => (2 : ℕ) • x, cover372406, ?_, ?_⟩
  · intro a b hab
    have e1 : (2 : ℕ) • (a : AddCircle (1 : ℝ)) = ((2 * a : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_nsmul]; norm_num
    have e2 : (2 : ℕ) • (b : AddCircle (1 : ℝ)) = ((2 * b : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_nsmul]; norm_num
    simp only
    rw [e1, e2, dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub, ← AddCircle.coe_sub,
      norm372406 (by rw [abs_le] at hab ⊢; constructor <;> linarith),
      norm372406 (by rw [abs_le] at hab ⊢; constructor <;> linarith)]
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul]
    norm_num
  · intro x γ hγ hrel
    set h : unitInterval → AddCircle (1 : ℝ) := fun t => γ t - (((t : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) with hh
    have hcont : Continuous h := by
      apply hγ.sub
      exact continuous_quotient_mk'.comp ((continuous_subtype_val).div_const 2)
    have hfix : ∀ t, (2 : ℕ) • h t = x := by
      intro t
      simp only [hh, smul_sub, hrel t]
      rw [← AddCircle.coe_nsmul]
      rw [show ((2 : ℕ) • ((t : ℝ) / 2) : ℝ) = (t : ℝ) by norm_num; ring]
      abel
    have hc := cover372406.const_of_comp hcont (fun a a' => by simp only [hfix]) 0 1
    simp only [hh, Set.Icc.coe_zero, Set.Icc.coe_one, zero_div, AddCircle.coe_zero, sub_zero] at hc
    intro heq
    rw [heq] at hc
    have : (((1 : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have := congrArg (fun z => γ 1 - z) hc
      simp only [sub_sub_cancel, sub_self] at this
      exact this.symm
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)] at this
    norm_num at this
