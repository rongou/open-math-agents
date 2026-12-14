import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro q e p he hp hpq hpQ
  have hmul : (1 + (q:ℤ)) * (∑ i ∈ Finset.range e, (-(q:ℤ)) ^ i) = 1 + (q:ℤ) ^ e := by
    have h := mul_neg_geom_sum (-(q:ℤ)) e
    rw [sub_neg_eq_add, he.neg_pow, sub_neg_eq_add] at h
    exact h
  have hdvd : (1 + q) ∣ 1 + q ^ e := by
    simpa [one_pow] using he.nat_add_dvd_pow_add_pow 1 q
  obtain ⟨k, hk⟩ := hdvd
  have hkdiv : (1 + q ^ e) / (1 + q) = k := by
    rw [hk, Nat.mul_div_cancel_left _ (by omega)]
  rw [hkdiv] at hpQ
  have hkz : ((1:ℤ) + (q:ℤ) ^ e) = (1 + (q:ℤ)) * (k:ℤ) := by exact_mod_cast hk
  have hne : (1 + (q:ℤ)) ≠ 0 := by positivity
  have hQ : (∑ i ∈ Finset.range e, (-(q:ℤ)) ^ i) = (k:ℤ) := by
    apply mul_left_cancel₀ hne
    rw [hmul, hkz]
  have hpQz : (p:ℤ) ∣ ∑ i ∈ Finset.range e, (-(q:ℤ)) ^ i := by
    rw [hQ]
    exact Int.natCast_dvd_natCast.mpr hpQ
  have hpqz : (p:ℤ) ∣ 1 + (q:ℤ) := by exact_mod_cast hpq
  have hsub : (p:ℤ) ∣ -(q:ℤ) - 1 := by
    have h2 : -(q:ℤ) - 1 = -(1 + (q:ℤ)) := by ring
    rw [h2]
    exact (dvd_neg).2 hpqz
  have key := dvd_geom_sum₂_iff_of_dvd_sub (n := e) hsub
  simp only [one_pow, mul_one] at key
  have hpe : (p:ℤ) ∣ (e:ℤ) := key.mp hpQz
  exact Int.natCast_dvd_natCast.mp hpe
