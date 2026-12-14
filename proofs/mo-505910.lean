import OMAStatements.S_mo_505910
import Mathlib

open OMA.S_mo_505910 MvPowerSeries

private lemma d0x : pderiv ℂ 0 (x ^ 2) = 2 * x := by
  rw [Derivation.leibniz_pow, pderiv_X_self]; simp [nsmul_eq_mul]

private lemma d1x : pderiv ℂ 1 (x ^ 2) = 0 := by
  rw [Derivation.leibniz_pow, pderiv_X_of_ne (by decide)]; simp

private lemma d0y : pderiv ℂ 0 (y ^ 2) = 0 := by
  rw [Derivation.leibniz_pow, pderiv_X_of_ne (by decide)]; simp

private lemma d1y : pderiv ℂ 1 (y ^ 2) = 2 * y := by
  rw [Derivation.leibniz_pow, pderiv_X_self]; simp [nsmul_eq_mul]

private lemma d0xy : pderiv ℂ 0 (x * y ^ 2) = y ^ 2 := by
  rw [Derivation.leibniz, d0y, pderiv_X_self]; simp

private lemma d1xy : pderiv ℂ 1 (x * y ^ 2) = 2 * x * y := by
  rw [Derivation.leibniz, d1y, pderiv_X_of_ne (by decide)]; simp; ring

private lemma m01 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  rw [minor, d0x, d1x, d0y, d1y]; ring

private lemma m02 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  rw [minor, d0x, d1x, d0xy, d1xy]; ring

private lemma m12 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  rw [minor, d0y, d1y, d0xy, d1xy]; ring

private lemma jac2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [m01] <;> exact absurd hij (by decide)
  · rintro rfl
    exact ⟨0, 1, by decide, by simp [m01]⟩

private lemma jac3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] =
    Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
  unfold Jac
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j <;> simp_all [m01, m02, m12] <;> exact absurd hij (by decide)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by simp [m01]⟩
    · exact ⟨0, 2, by decide, by simp [m02]⟩
    · exact ⟨1, 2, by decide, by simp [m12]⟩

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := by
  refine ⟨?_, jac2, jac3, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_mono
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      tauto
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [jac2, jac3]
    refine lt_of_le_of_ne ?_ ?_
    · rw [Ideal.span_le]
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      exact Ideal.subset_span (by simp)
    · intro h
      have hm : (-2 * y ^ 3 : R) ∈ Ideal.span {4 * x * y} := by
        rw [h]; exact Ideal.subset_span (by simp)
      rw [Ideal.mem_span_singleton] at hm
      have hx : (X 0 : R) ∣ -2 * y ^ 3 := by
        refine dvd_trans ⟨4 * y, by ring⟩ hm
      rw [X_dvd_iff] at hx
      have := hx (Finsupp.single 1 3) (by simp)
      have e : (-2 * y ^ 3 : R) = C (-2 : ℂ) * X 1 ^ 3 := by rw [map_neg, map_ofNat]
      rw [e, coeff_C_mul, coeff_X_pow] at this
      simp at this
