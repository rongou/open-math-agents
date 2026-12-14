import OMAReductions.R_Erdos396_erdos_396_R22

open Finset OMA.R_Erdos396_erdos_396_R22

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R22.H1 := by
  have square (k n p : ℕ) (hn : k < n) (hp : p.Prime) (hlarge : max k n.sqrt < p) :
      ¬ p ^ 2 ∣ n.descFactorial (k + 1) := by
    have hp2 := Nat.sqrt_lt'.mp ((le_max_right k n.sqrt).trans_lt hlarge)
    have hpk := (le_max_left k n.sqrt).trans_lt hlarge
    have hn0 := descFactorial_ne_zero_of_le (show k + 1 ≤ n by omega)
    intro hd
    have hh := (hp.pow_dvd_iff_le_factorization hn0).mp hd
    rw [descFactorial_factorization_eq_sum (by omega)] at hh
    have hsingle (i : ℕ) (hi : i ∈ range (k + 1)) : (n-i).factorization p ≤ 1 := by
      have hi' := mem_range.mp hi
      by_contra! h
      have hs := (hp.pow_dvd_iff_le_factorization (show n-i ≠ 0 by omega)).mpr
        (show 2 ≤ (n-i).factorization p by omega)
      have := Nat.le_of_dvd (show 0 < n-i by omega) hs
      omega
    have hlt (i j : ℕ) (hij : i < j) (hj : j ∈ range (k+1)) (hdi : p ∣ n-i)
        (hdj : p ∣ n-j) : False := by
      have hj' := mem_range.mp hj
      have h := Nat.dvd_sub hdi hdj
      rw [show (n-i)-(n-j) = j-i by omega] at h
      have := Nat.le_of_dvd (show 0 < j-i by omega) h
      omega
    have hsum : ∑ i ∈ range (k + 1), (n-i).factorization p ≤ 1 := by
      apply Finset.sum_le_one_iff.mpr
      intro i j hi hj hni hnj
      have hdi : p ∣ n-i := by
        by_contra hn'; exact hni (Nat.factorization_eq_zero_of_not_dvd hn')
      have hdj : p ∣ n-j := by
        by_contra hn'; exact hnj (Nat.factorization_eq_zero_of_not_dvd hn')
      refine ⟨?_, by have := hsingle i hi; omega⟩
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hlt i j hij hj hdi hdj).elim
      · exact hij
      · exact (hlt j i hij hi hdj hdi).elim
    omega
  refine ⟨square, ?_⟩
  intro k n hn
  let a := n.descFactorial (k+1)
  let b := n.centralBinom
  have ha : a ≠ 0 := descFactorial_ne_zero_of_le (by omega)
  have hb : b ≠ 0 := Nat.centralBinom_ne_zero _
  change a ∣ b ↔ ((∏ p ∈ a.primeFactors, p) ∣ b ∧ ∀ p : ℕ,
    p.Prime → p ≤ max k n.sqrt → a.factorization p ≤ b.factorization p)
  constructor
  · intro hd
    exact ⟨(Nat.prod_primeFactors_dvd a).trans hd,
      fun p _ _ => (Nat.factorization_le_iff_dvd ha hb).mpr hd p⟩
  · rintro ⟨hrad, hsmall⟩
    apply (Nat.factorization_le_iff_dvd ha hb).mp
    intro p
    by_cases hpa : p ∈ a.primeFactors
    · have hp := (Nat.mem_primeFactors.mp hpa).1
      by_cases hl : p ≤ max k n.sqrt
      · exact hsmall p hp hl
      · have hv : a.factorization p ≤ 1 := by
          by_contra! h
          exact square k n p hn hp (lt_of_not_ge hl)
            ((hp.pow_dvd_iff_le_factorization ha).mpr (by omega))
        have hpdb : p ∣ b := (Finset.dvd_prod_of_mem id hpa).trans hrad
        have hvb := (hp.pow_dvd_iff_le_factorization hb).mp (by simpa using hpdb : p ^ 1 ∣ b)
        omega
    · have hz : a.factorization p = 0 := by
        by_contra h
        apply hpa
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr h
      simp [hz]
