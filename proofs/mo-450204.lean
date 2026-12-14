import OMAStatements.S_mo_450204
import Mathlib

open NumberField

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450204.main) := by
  intro h
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    @CyclotomicField.isCyclotomicExtension 4 _ ℚ _ ⟨by norm_num⟩
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 (CyclotomicField 4 ℚ), IsPrimitiveRoot z 4 :=
    ⟨_, (IsCyclotomicExtension.zeta_spec 4 ℚ _).toInteger_isPrimitiveRoot⟩
  obtain ⟨P, hPmax, hP3⟩ := Ideal.exists_le_maximal (Ideal.span {(3 : 𝓞 (CyclotomicField 4 ℚ))})
    (by
      rw [Ne, Ideal.span_singleton_eq_top]
      intro h3
      have h : IsUnit (3 : ℤ) := (isUnit_map_iff (algebraMap ℤ (𝓞 (CyclotomicField 4 ℚ))) 3).mp (by simpa using h3)
      norm_num [Int.isUnit_iff] at h)
  obtain ⟨n, hn⟩ := h _ (hz.isUnit (by norm_num)).unit P hPmax
  have := hPmax
  have h2 := congrArg (Ideal.Quotient.mk P) (hz.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right
  have h3 := Ideal.Quotient.eq_zero_iff_mem.mpr (hP3 (Ideal.mem_span_singleton_self _))
  have h1 := Ideal.Quotient.eq_zero_iff_mem.mpr hn
  simp only [map_pow, map_neg, map_one, map_ofNat, map_add, map_mul, map_natCast, IsUnit.unit_spec] at h1 h2 h3
  generalize Ideal.Quotient.mk P z = w at h1 h2
  apply one_ne_zero (α := 𝓞 (CyclotomicField 4 ℚ) ⧸ P)
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩ <;> push_cast at h1
  · linear_combination h1 - w * k * h3
  · linear_combination (w - 1) * (h1 - w * k * h3) + h3 - h2
  · linear_combination (1 + w * (w + 1) + (w + 1) * w * k) * h3 - h2 - (w + 1) * h1
