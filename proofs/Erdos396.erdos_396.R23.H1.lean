import OMAReductions.R_Erdos396_erdos_396_R23

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R23.H1 := by
  constructor
  · intro k n i j hkn hij hjk
    have h := Nat.dvd_sub (Nat.gcd_dvd_left (n-i) (n-j)) (Nat.gcd_dvd_right (n-i) (n-j))
    rw [show (n-i)-(n-j) = j-i by omega] at h
    exact ⟨h, h.trans (Nat.dvd_factorial (by omega) (by omega))⟩
  · intro k n p hkn hp hd
    have hf (i : ℕ) (hi : 0 < i) (hik : i ≤ k) :
        (n - i).factorization p = i.factorization p := by
      have hpbig : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
      have hnz : n - i ≠ 0 := by omega
      have hif : p ^ i.factorization p ∣ i :=
        (hp.pow_dvd_iff_le_factorization hi.ne').2 le_rfl
      have hlt : i.factorization p < k + 1 := by
        by_contra! hle
        have hx := Nat.le_of_dvd hi ((pow_dvd_pow p hle).trans hif)
        omega
      have hA := (pow_dvd_pow p hlt.le).trans hd
      have hlo := (hp.pow_dvd_iff_le_factorization hnz).1 (Nat.dvd_sub hA hif)
      apply le_antisymm _ hlo
      by_contra! hgt
      have hz := (hp.pow_dvd_iff_le_factorization hnz).2 (show i.factorization p + 1 ≤ (n-i).factorization p by omega)
      have hn' := (pow_dvd_pow p (show i.factorization p + 1 ≤ k + 1 by omega)).trans hd
      have hi' := Nat.dvd_sub hn' hz
      rw [show n - (n-i) = i by omega] at hi'
      have := (hp.pow_dvd_iff_le_factorization hi.ne').1 hi'
      omega
    have hdf : ((n-1).descFactorial k).factorization p = (k.factorial).factorization p := by
      rw [OMA.R_Erdos396_erdos_396_R23.descFactorial_factorization_eq_sum (by omega),
        Nat.factorial_eq_prod_range_add_one, Nat.factorization_prod (by simp)]
      rw [Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      simpa only [show n - 1 - i = n - (i+1) by omega] using hf (i+1) (by omega) (by omega)
    refine ⟨hdf, ?_⟩
    have hpull : n.descFactorial (k+1) = n * (n-1).descFactorial k := by
      cases n with
      | zero => omega
      | succ m => simpa only [Nat.succ_sub_one] using Nat.succ_descFactorial_succ m k
    rw [hpull, Nat.factorization_mul (by omega)
      (OMA.R_Erdos396_erdos_396_R23.descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, hdf]
