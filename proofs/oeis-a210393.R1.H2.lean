import OMAReductions.R_oeis_a210393_R1

namespace OMA.Aux210393
open OMA.S_oeis_a210393

lemma S_succ (k : ℕ) : S (k+1) = S k + Nat.nth Nat.Prime k := by
  unfold S; rw [Finset.sum_range_succ]

lemma S_mono {i j : ℕ} (h : i ≤ j) : S i ≤ S j :=
  (monotone_nat_of_le_succ (fun k => by rw [S_succ]; omega)) h

lemma S0 : S 0 = 0 := by simp [S]
lemma S1 : S 1 = 2 := by rw [S_succ, S0, Nat.nth_prime_zero_eq_two]
lemma S2 : S 2 = 5 := by rw [S_succ, S1, Nat.nth_prime_one_eq_three]
lemma S3 : S 3 = 10 := by rw [S_succ, S2, Nat.nth_prime_two_eq_five]

lemma nth_succ_le (k : ℕ) : Nat.nth Nat.Prime (k+1) ≤ 2 * Nat.nth Nat.Prime k := by
  have hpos : Nat.nth Nat.Prime k ≠ 0 := (Nat.prime_nth_prime k).ne_zero
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hpos
  have hsm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have h1 : k < Nat.count Nat.Prime p := hsm.lt_iff_lt.mp (by rw [hc]; exact hlt)
  have h2 : Nat.nth Nat.Prime (k+1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
    hsm.monotone (by omega)
  omega

lemma nth_le_S (k : ℕ) (hk : 2 ≤ k) : Nat.nth Nat.Prime k ≤ S k := by
  induction k, hk using Nat.le_induction with
  | base => simp [S2, Nat.nth_prime_two_eq_five]
  | succ k hk ih =>
    rw [S_succ]; have := nth_succ_le k; omega

lemma comp_dvd (m K : ℕ) (hm : 2 ≤ m) (hnp : ¬ m.Prime) (hmK : m ≤ 2 * K) (hK : 6 ≤ K) :
    m ∣ K.factorial := by
  have hpp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hd : m.minFac ∣ m := Nat.minFac_dvd m
  generalize m.minFac = p at hpp hsq hd
  have hp2 : 2 ≤ p := hpp.two_le
  obtain ⟨q, hq⟩ := hd
  subst hq
  have hpq : p ≤ q := by
    by_contra h; push_neg at h
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < p by omega)]
  have hqK : q ≤ K := by nlinarith
  rcases Nat.lt_or_eq_of_le hpq with h | h
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have h1 : p ∣ r.factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : p * (r+1) ∣ (r+1).factorial := by
      rw [Nat.factorial_succ, mul_comm p]; exact Nat.mul_dvd_mul_left _ h1
    exact h2.trans (Nat.factorial_dvd_factorial hqK)
  · subst h
    have h2p : 2 * p ≤ K := by
      by_contra hc; push_neg at hc
      have h4 : 4 ≤ p := by omega
      nlinarith [Nat.mul_le_mul_right p h4]
    obtain ⟨r, hr⟩ : ∃ r, 2 * p = r + 1 := ⟨2 * p - 1, by omega⟩
    have h1 : p ∣ r.factorial := Nat.dvd_factorial (by omega) (by omega)
    have h3 : p ∣ r + 1 := ⟨2, by omega⟩
    have h2 : p * p ∣ (r+1).factorial := by
      rw [Nat.factorial_succ]; exact Nat.mul_dvd_mul h3 h1
    rw [← hr] at h2
    exact h2.trans (Nat.factorial_dvd_factorial h2p)

lemma not_adm (n m : ℕ) (hn : 2 ≤ n) (h : m ∣ (S (n-1)).factorial) : ¬ IsAdmissible n m := by
  intro hadm
  apply hadm.2 (n-1) n (by omega) (by omega) le_rfl
  have h2 : m ∣ (S n).factorial := h.trans (Nat.factorial_dvd_factorial (S_mono (by omega)))
  exact (Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm

end OMA.Aux210393

theorem OMA.solution : OMA.R_oeis_a210393_R1.H2 := by
  intro n m hn hm hmS
  have hadm : OMA.S_oeis_a210393.IsAdmissible n m := hm.1
  have hlow : ∀ k, OMA.S_oeis_a210393.IsAdmissible n k → m ≤ k := fun k hk => hm.2 hk
  have hm1 := hadm.1
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have := hlow 2 ⟨by norm_num, fun i j hi hij hj => (by omega : False).elim⟩
    obtain rfl : m = 2 := by omega
    norm_num
  have hgt : OMA.S_oeis_a210393.S (n-1) < m := by
    by_contra h; push_neg at h
    exact OMA.Aux210393.not_adm n m hn2 (Nat.dvd_factorial (by omega) h) hadm
  rcases Nat.lt_or_ge n 4 with hn4 | hn4
  · interval_cases n
    · have hg : OMA.S_oeis_a210393.S 1 < m := by simpa using hgt
      rw [OMA.Aux210393.S1] at hg
      have := hlow 3 ⟨by norm_num, fun i j hi hij hj => by
        obtain rfl : i = 1 := by omega
        obtain rfl : j = 2 := by omega
        rw [OMA.Aux210393.S1, OMA.Aux210393.S2]; decide⟩
      obtain rfl : m = 3 := by omega
      norm_num
    · have hg : OMA.S_oeis_a210393.S 2 < m := by simpa using hgt
      rw [OMA.Aux210393.S2] at hg
      have h7 : OMA.S_oeis_a210393.IsAdmissible 3 7 := ⟨by norm_num, fun i j hi hij hj => by
        have hi2 : i ≤ 2 := by omega
        interval_cases i <;> interval_cases j <;>
          simp only [OMA.Aux210393.S1, OMA.Aux210393.S2, OMA.Aux210393.S3] <;> decide⟩
      have := hlow 7 h7
      interval_cases m
      · exact absurd hadm (fun h => h.2 2 3 (by norm_num) (by norm_num) le_rfl
          (by rw [OMA.Aux210393.S2, OMA.Aux210393.S3]; decide))
      · norm_num
  · have hK : 10 ≤ OMA.S_oeis_a210393.S (n-1) := by
      have := OMA.Aux210393.S_mono (show 3 ≤ n-1 by omega)
      rw [OMA.Aux210393.S3] at this; exact this
    have hSn : OMA.S_oeis_a210393.S n = OMA.S_oeis_a210393.S (n-1) + Nat.nth Nat.Prime (n-1) := by
      have := OMA.Aux210393.S_succ (n-1)
      rwa [show n - 1 + 1 = n by omega] at this
    have hnth := OMA.Aux210393.nth_le_S (n-1) (by omega)
    by_contra hnp
    exact OMA.Aux210393.not_adm n m hn2
      (OMA.Aux210393.comp_dvd m (OMA.S_oeis_a210393.S (n-1)) (by omega) hnp (by omega) (by omega)) hadm
