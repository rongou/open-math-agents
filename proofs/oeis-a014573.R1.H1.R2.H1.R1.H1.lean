import OMAReductions.R_oeis_a014573_R1_H1_R2_H1_R1

-- Step oeis-a014573.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a014573.R1.H1.R2.H1.R1
-- Credit: @MatEE404
-- H1 := if 31 or 79 is not squared in x then x has a totient partner
-- Proof: contrapositive of the reduction's own force_square lemma with a = 30 and a = 78.

theorem OMA.solution : OMA.R_oeis_a014573_R1_H1_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a014573_R1_H1_R2_H1_R1.H1
  intro x q hx h1806 h8 h25 h169 hq hsq
  by_contra hno
  push Not at hno
  have U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x := by
    intro y hy hphi
    by_contra hne
    exact hno y hy hne hphi
  have hx4 : 4 ∣ x := (show 4 ∣ 1806 ^ 2 by norm_num).trans h1806
  have hx9 : 9 ∣ x := (show 9 ∣ 1806 ^ 2 by norm_num).trans h1806
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · -- a = 30
    have h900 : 900 ∣ x := by
      have h36 : 4 * 9 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hx4 hx9
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h36 h25
    obtain ⟨c, hc⟩ := h900
    have he : x = 30 * (30 * c) := by rw [hc]; ring
    apply hsq
    exact OMA.R_oeis_a014573_R1_H1_R2_H1_R1.force_square (a := 30) (b := 30) (c := 30 * c) hx U
      (by norm_num) he (by norm_num) (he ▸ dvd_mul_right _ _)
      (by rw [he, OMA.R_oeis_a014573_R1_H1_R2_H1_R1.phi_mul_dvd (by norm_num) (dvd_mul_right _ _)])
  · -- a = 78
    have h6084 : 6084 ∣ x := by
      have h36 : 4 * 9 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hx4 hx9
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h36 h169
    obtain ⟨c, hc⟩ := h6084
    have he : x = 78 * (78 * c) := by rw [hc]; ring
    apply hsq
    exact OMA.R_oeis_a014573_R1_H1_R2_H1_R1.force_square (a := 78) (b := 78) (c := 78 * c) hx U
      (by norm_num) he (by norm_num) (he ▸ dvd_mul_right _ _)
      (by rw [he, OMA.R_oeis_a014573_R1_H1_R2_H1_R1.phi_mul_dvd (by norm_num) (dvd_mul_right _ _)])
