import OMAStatements.S_mo_327608
import Mathlib
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_327608.main := by
  intro E U _ _ _ _ a b hab A B x y u v L F D p q hD hF hx hy hi hp hadj hstat l k d r s gap hk hl hd
  have H : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => p t (y t-x t)) (-d t) t := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have h := (hp t ht).clm_apply ((hy t ht).sub (hx t ht))
    have hd' : -d t = q t (y t-x t) + p t ((A t (y t) + B t (v t)) - (A t (x t) + B t (u t))) := by
      change -D t (y t-x t,v t-u t) = _
      have hspl : (y t-x t,v t-u t) = (y t-x t, (0 : U)) + ((0 : E), v t-u t) := by simp
      rw [hspl, map_add, hadj t ht]
      have S := hstat t ht (v t-u t)
      simp only [map_sub, map_add] at S ⊢
      linarith
    rw [hd']
    exact h
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt H hd.neg
  rw [intervalIntegral.integral_neg, hi, sub_self, map_zero, sub_zero] at I
  have eq : gap = (∫ t in a..b, r t) + s := by
    rw [intervalIntegral.integral_sub (hk.sub hl) hd, intervalIntegral.integral_sub hk hl]
    linarith
  refine ⟨eq, ?_⟩
  intro lo up hlo hup h
  rw [eq]
  have hr : IntervalIntegrable r volume a b := (hk.sub hl).sub hd
  have hlo' := intervalIntegral.integral_mono_on hab hlo hr (fun t ht => (h t ht).1)
  have hup' := intervalIntegral.integral_mono_on hab hr hup (fun t ht => (h t ht).2)
  constructor
  · linarith
  · linarith
