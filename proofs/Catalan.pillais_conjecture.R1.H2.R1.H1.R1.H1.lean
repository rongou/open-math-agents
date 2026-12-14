import OMAReductions.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1

/-!
The exponent classification in the reduction by @Oceanswave gives a bound on the
smaller power. Doubling that bound and adding the positive gap bounds the sum.
SPDX-License-Identifier: Apache-2.0
-/

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h c hc
  obtain ⟨B, hB⟩ := h c hc
  refine ⟨2 * B + c, ?_⟩
  intro x y m n hx hy hm hn hmc hnc hcop hxy hyx hsub
  have hne : m ≠ n := by
    rintro rfl
    have hone : m = 1 := by simpa using hcop
    omega
  have heq : x ^ n = y ^ m + c := by omega
  have hsmall := hB x y m n hx hy (by
    rcases hmc with hp | hm4 <;> rcases hnc with hq | hn4
    · exact Or.inr (Or.inr ⟨hp, hq, hp.odd_of_ne_two (by omega), hq.odd_of_ne_two (by omega), hne⟩)
    · exact Or.inr (Or.inl ⟨hn4, hp, hp.odd_of_ne_two (by omega)⟩)
    · exact Or.inl ⟨hm4, hq, hq.odd_of_ne_two (by omega)⟩
    · exact (hne (hm4.trans hn4.symm)).elim) hxy hyx heq
  omega
