-- Credit: @longvvy
import OMAReductions.R_oeis_a181553_R1_H2_R1

open OMA.S_oeis_a181553 Nat

private lemma evenA (j : ℕ) (hj : 0 < j) : 2 ∣ a j := by
  unfold a
  apply Finset.dvd_sum
  intro i _
  by_cases hi : i = 0
  · subst i
    apply dvd_mul_of_dvd_right
    exact dvd_pow (by decide : 2 ∣ 98) (by omega)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (two_dvd_centralBinom_of_one_le (by omega : 0 < i)) _) _

-- Advancing one index costs at most one additional factor of two.
private lemma carry (j d k : ℕ) (h : 2 ^ k ∣ 4 * centralBinom (j + d)) :
    2 ^ k ∣ 4 * centralBinom j * 112 ^ (2 * d) := by
  induction d generalizing k with
  | zero => simpa using h
  | succ d ih =>
    rw [← add_assoc] at h
    have ht := dvd_mul_of_dvd_left h (j+d+1)
    rw [show 4 * centralBinom (j+d+1) * (j+d+1) =
      4 * ((j+d+1) * centralBinom (j+d+1)) by ring, succ_mul_centralBinom_succ,
      show 4 * (2 * (2 * (j+d) + 1) * centralBinom (j+d)) =
        (2 * (j+d) + 1) * (2 * (4 * centralBinom (j+d))) by ring] at ht
    have hc : Coprime (2^k) (2 * (j+d) + 1) :=
      (prime_two.coprime_iff_not_dvd.mpr (by omega)).pow_left _
    have hh := hc.dvd_of_dvd_mul_left ht
    clear hc ht h
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hh
      rw [mul_add, pow_add 112, ← mul_assoc, pow_succ 2 k]
      exact mul_dvd_mul (ih k hh) (by decide)

theorem OMA.solution : OMA.R_oeis_a181553_R1_H2_R1.H1 := by
  rintro (_ | m) k hn h
  · omega
  change 2 ^ k ∣ 2 * (m+1) * (2 * (m+1) + 1) * centralBinom (m+1) at h
  rw [show 2 * (m+1) * (2 * (m+1) + 1) * centralBinom (m+1) =
      2 * (2 * (m+1) + 1) * ((m+1) * centralBinom (m+1)) by ring,
      succ_mul_centralBinom_succ,
      show 2 * (2 * (m+1) + 1) * (2 * (2*m+1) * centralBinom m) =
        ((2*(m+1)+1)*(2*m+1)) * (4 * centralBinom m) by ring] at h
  have hc : Coprime (2^k) ((2*(m+1)+1)*(2*m+1)) :=
    (Coprime.mul_right (prime_two.coprime_iff_not_dvd.mpr (by omega))
      (prime_two.coprime_iff_not_dvd.mpr (by omega))).pow_left _
  have hh := hc.dvd_of_dvd_mul_left h
  apply Finset.dvd_sum
  intro j hj
  have hjm := Finset.mem_range.mp hj
  rw [Nat.add_sub_cancel]
  by_cases hj0 : j = 0
  · subst j
    have hu := carry 1 (m-1) k (by rwa [Nat.add_sub_of_le (by omega : 1 ≤ m)])
    rw [Nat.sub_zero, show 2*m = 2 + 2*(m-1) by omega, pow_add]
    exact hu.trans (dvd_mul_of_dvd_right (mul_dvd_mul
      (by decide : 4 * centralBinom 1 ∣ 112 ^ 2) dvd_rfl) _)
  · have he : 4 ∣ a j * centralBinom (2*j) :=
      mul_dvd_mul (evenA j (by omega)) (two_dvd_centralBinom_of_one_le (by omega))
    have ht := carry j (m-j) k (by rwa [Nat.add_sub_of_le (by omega : j ≤ m)])
    refine ht.trans (mul_dvd_mul ?_ dvd_rfl)
    unfold c
    rw [show 4*j = 2*(2*j) by ring]
    change 4 * centralBinom j ∣ (40*j+3) * a j * (centralBinom (2*j) * centralBinom j)
    rw [← mul_assoc, mul_assoc (40*j+3)]
    exact mul_dvd_mul (dvd_mul_of_dvd_right he _) dvd_rfl
