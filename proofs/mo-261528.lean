import OMAStatements.S_mo_261528
import Mathlib

-- Problem: mo-261528
-- Upstream: https://mathoverflow.net/questions/261528
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_261528.main := by
  open OMA.S_mo_261528 in
  refine ⟨?_, ?_, ?_⟩
  · intro W omega V hanti
    refine ⟨?_, ?_⟩
    · intro v hv w hw
      rw [hanti, hw v hv, neg_zero]
    · constructor
      · intro h
        refine ⟨fun u v hu hv => (h v).2 hv u hu, fun w hw => (h w).1 hw⟩
      · rintro ⟨hiso, hsub⟩ w
        exact ⟨hsub w, fun hw u hu => hiso u w hu hw⟩
  · refine ⟨fun v => by simp [omega2]; ring, fun v w => by simp [omega2, sub_eq_zero]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      simp only [OnKleinQuadric, pluckerOf]
      ring
    · rintro ⟨a, b, c, d, e, f⟩
      simp [sympSigma]
    · rintro ⟨a, b, c, d, e, f⟩ hp
      simp only [OnKleinQuadric, sympSigma] at hp ⊢
      linear_combination hp
    · rintro ⟨a, b, c, d, e, f⟩
      constructor
      · intro h
        have := congrArg Plucker4.p12 h
        simp only [sympSigma] at this
        simp only [antiInv]
        omega
      · intro h
        simp only [antiInv] at h
        simp only [sympSigma]
        congr 1 <;> omega
    · intro u v
      simp only [antiInv, pluckerOf, omega4]
    · rintro ⟨a, b, c, d, e, f⟩ hp
      simp only [OnKleinQuadric, antiInv, branchQuad, quotMap] at hp ⊢
      linear_combination 4 * hp
    · rintro ⟨a, b, c, d, e, f⟩ hp
      have key : (a + f) * (a + f) = (a - f) * (a - f) + 4 * (b * e - c * d) := by
        simp only [OnKleinQuadric] at hp
        linear_combination 4 * hp
      simp only [antiInv, branchQuad, quotMap]
      rw [← key]
      constructor
      · intro h; rw [h, mul_zero]
      · intro h; exact mul_self_eq_zero.mp h
    · rintro ⟨a, b, c, d, e, f⟩
      simp [quotMap, sympSigma]
      ring
    · rintro ⟨a, b, c, d, e, f⟩
      simp only [antiInv, sympSigma]
      ring
    · rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ hp hq
      simp only [OnKleinQuadric] at hp hq
      simp only [quotMap, sympSigma, Prod.mk.injEq, Plucker4.mk.injEq]
      constructor
      · rintro ⟨h1, rfl, rfl, rfl, rfl⟩
        have hk : a * f = a' * f' := by linarith
        have hδ : (a - a') * (a' + f' + (a - a')) = 0 := by
          have : a = a' + (a - a') := by ring
          have hf : f = f' + (a - a') := by linarith
          rw [hf] at hk
          linear_combination hk
        rcases mul_eq_zero.mp hδ with h | h
        · left
          refine ⟨by linarith, rfl, rfl, rfl, rfl, by linarith⟩
        · right
          refine ⟨by linarith, rfl, rfl, rfl, rfl, by linarith⟩
      · rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨by ring, rfl, rfl, rfl, rfl⟩
    · simp [omega4, pluckerOf, sympSigma]
