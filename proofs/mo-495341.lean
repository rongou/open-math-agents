import OMAStatements.S_mo_495341

open Polynomial

namespace OMA_Helpers

open OMA.S_mo_495341

lemma globalSections_neg_one_eq_zero (k : Type) [Field k]
    (s : GlobalSections k (-1)) : s.1 = (0, 0) := by
  obtain ⟨⟨p, q⟩, h⟩ := s
  apply Prod.ext
  · ext m
    have hm := h ((m : ℤ) + 1)
    have h1 : (0 : ℤ) ≤ ((m : ℤ) + 1) + (-1) := by omega
    have h2 : ¬ ((m : ℤ) + 1) ≤ 0 := by omega
    simp only [h1, h2, ↓reduceIte] at hm
    have hnat : (((m : ℤ) + 1) + (-1)).toNat = m := by omega
    rw [hnat] at hm
    simpa using hm
  · ext m
    have hm := h (-(m : ℤ))
    have h1 : ¬ (0 : ℤ) ≤ -(m : ℤ) + (-1) := by omega
    have h2 : -(m : ℤ) ≤ 0 := by omega
    simp only [h1, h2, ↓reduceIte] at hm
    have hnat : (-(-(m : ℤ))).toNat = m := by omega
    rw [hnat] at hm
    simpa using hm.symm

end OMA_Helpers

open OMA_Helpers OMA.S_mo_495341 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495341.main) := by
  rintro ⟨k, hk, hall⟩
  have hnt := hall (-1)
  obtain ⟨s₁, s₂, hne⟩ := hnt
  apply hne
  apply Subtype.ext
  rw [globalSections_neg_one_eq_zero k s₁, globalSections_neg_one_eq_zero k s₂]
