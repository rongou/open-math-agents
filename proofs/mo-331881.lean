import OMAStatements.S_mo_331881
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_331881

theorem OMA.solution : type_of% @OMA.S_mo_331881.main := by
  intro A L _ _ _ act bracket hadd hsub hmul hsmul hVV hanti hLeib hanc hJac ω f
  have hact1 : ∀ V, act V 1 = 0 := by
    intro V
    have h := hmul V 1 1
    simp only [mul_one, one_mul] at h
    have h2 : act V 1 + act V 1 = act V 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  have hact0 : ∀ V, act V 0 = 0 := by
    intro V
    have h := hsub V 0 0
    rw [sub_self, sub_self] at h
    exact h
  have hactm1 : ∀ V, act V (-1) = 0 := by
    intro V
    have h := hsub V 0 1
    rw [zero_sub, hact0, hact1, sub_self] at h
    exact h
  have hbneg : ∀ V X, bracket V (-X) = -bracket V X := by
    intro V X
    have h := hLeib V (-1) X
    rw [hactm1, zero_smul, add_zero, neg_one_smul, neg_one_smul] at h
    exact h
  have d1anti : ∀ V W, d1 act bracket ω V W = -d1 act bracket ω W V := by
    intro V W
    unfold d1
    rw [hanti V W, map_neg]
    ring
  have d1right : ∀ g V W, d1 act bracket ω V (g • W) = g * d1 act bracket ω V W := by
    intro g V W
    unfold d1
    rw [hLeib, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hmul, hsmul]
    ring
  refine ⟨?_, d1anti, d1right, ?_, ?_, ?_⟩
  · intro V
    unfold d1
    rw [hVV, map_zero]
    ring
  · intro g V W
    rw [d1anti, d1right, d1anti W V]
    ring
  · intro V W
    rw [hanc]
    ring
  · intro U V W
    unfold d2 d1
    simp only [hsub, hanc]
    have a1 : ω (bracket (bracket U V) W) = -ω (bracket W (bracket U V)) := by
      rw [hanti, map_neg]
    have a2 : ω (bracket (bracket U W) V) = -ω (bracket V (bracket U W)) := by
      rw [hanti, map_neg]
    have a4 : ω (bracket (bracket V W) U) = -ω (bracket U (bracket V W)) := by
      rw [hanti, map_neg]
    have a3 : ω (bracket V (bracket U W)) = -ω (bracket V (bracket W U)) := by
      rw [hanti U W, hbneg, map_neg]
    have a5 : ω (bracket U W) = -ω (bracket W U) := by
      rw [hanti, map_neg]
    have J : ω (bracket U (bracket V W)) + ω (bracket V (bracket W U)) +
        ω (bracket W (bracket U V)) = 0 := by
      rw [← map_add, ← map_add, hJac, map_zero]
    linear_combination a1 - a2 + a4 + a3 - J
