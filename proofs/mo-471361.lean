import OMAStatements.S_mo_471361

namespace OMA.S_mo_471361

end OMA.S_mo_471361

open OMA.S_mo_471361 Finset

theorem OMA.solution : type_of% @OMA.S_mo_471361.main := by
  intro K _ _ _ a b c d e
  constructor
  · rintro ⟨x, y, z, rfl, rfl, rfl, rfl, rfl⟩
    by_cases h : x = 0
    · subst x
      right
      refine ⟨by ring, by ring, by ring⟩
    · left
      exact ⟨pow_ne_zero _ h, by ring, by ring⟩
  rintro (⟨ha, hd, he⟩ | ⟨rfl, rfl, hd⟩)
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
    subst a
    have hn : x ≠ 0 := by intro h; simp [h] at ha
    refine ⟨x, b/(2*x), (4*x^2*c-b^2)/(8*x^3), rfl, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      ring
    · apply mul_left_cancel₀ (show 8*(x^2)^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
      rw [hd]
      field_simp
    · apply mul_left_cancel₀ (show 64*(x^2)^3 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
      rw [he]
      field_simp
      ring
  · by_cases hc : c = 0
    · subst c
      have h : d = 0 := by simpa using hd
      subst d
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq e (n := 2) (by decide)
      exact ⟨0, 0, z, by ring, by ring, by ring, by ring, hz.symm⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 2) (by decide)
    subst c
    have hn : y ≠ 0 := by intro h; simp [h] at hc
    refine ⟨0, y, d/(2*y), by ring, by ring, by ring, by field_simp, ?_⟩
    apply mul_left_cancel₀ (show 4*y^2 ≠ 0 by exact mul_ne_zero (by norm_num) hc)
    rw [← hd]
    field_simp
    ring
