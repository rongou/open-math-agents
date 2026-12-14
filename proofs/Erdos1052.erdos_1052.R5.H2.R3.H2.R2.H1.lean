import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2
import Mathlib.NumberTheory.SumTwoSquares

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R2.H1 := by
  rintro n q e hn ⟨k, rfl⟩ hmod hd
  let a := 1 + q ^ (k + k)
  let d := a / 2
  change a % 8 = 2 at hmod
  change a ∣ 2 * n at hd
  change d ∣ _
  have ha : a = 2 * d := by dsimp [d]; omega
  have hd0 : d ≠ 0 := by omega
  have hdn : d ∣ n := by
    rw [ha] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  have hda : d ∣ a := ⟨2, by omega⟩
  have hs : IsSquare (-1 : ZMod d) := by
    apply ZMod.isSquare_neg_one_of_dvd hda
    apply ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (x := 1) (y := q ^ k)
    · simp [a, pow_add, pow_two]
    · simp
  have hsub : d.primeFactors ⊆ n.primeFactors.filter (fun p => p % 4 = 1) := by
    intro p hp
    obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have h3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hp hs
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have hodd := hprime.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hodd
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hprime, hpd.trans hdn, hn.ne'⟩, by omega⟩
  calc
    d = _ := Nat.prod_primeFactors_pow_factorization hd0
    _ ∣ ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      exact pow_dvd_pow p ((Nat.factorization_le_iff_dvd hd0 hn.ne').mpr hdn p)
    _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ hsub
