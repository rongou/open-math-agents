import OMAStatements.S_arxiv_2307_03037

open OMA.S_arxiv_2307_03037

namespace OMA.P_arxiv_2307_03037

lemma factorial_pow_mul_factorial_dvd (m n : ℕ) (hm : 0 < m) :
    (Nat.factorial m) ^ n * Nat.factorial n ∣ Nat.factorial (m * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨q, hq⟩ := ih
    refine ⟨q * ((k + 1) * n + k).choose k, ?_⟩
    have h1 := Nat.add_choose_mul_factorial_mul_factorial ((k + 1) * n) k
    have h2 : (k + 1) * (n + 1) = ((k + 1) * n + k) + 1 := by ring
    rw [h2, Nat.factorial_succ, ← h1, hq, pow_succ, Nat.factorial_succ n, Nat.factorial_succ k]
    ring

lemma padicValNat_factorial_pow_succ (p : ℕ) [Fact p.Prime] (i : ℕ) :
    padicValNat p (Nat.factorial (p ^ (i + 1))) = p * padicValNat p (Nat.factorial (p ^ i)) + 1 := by
  induction i with
  | zero =>
    simpa [pow_one, mul_one] using padicValNat_factorial_mul (p := p) 1
  | succ i ih =>
    have h1 : padicValNat p (Nat.factorial (p ^ (i + 2))) =
        padicValNat p (Nat.factorial (p ^ (i + 1))) + p ^ (i + 1) := by
      simpa [pow_succ'] using padicValNat_factorial_mul (p := p) (p ^ (i + 1))
    have h2 : padicValNat p (Nat.factorial (p ^ (i + 1))) =
        padicValNat p (Nat.factorial (p ^ i)) + p ^ i := by
      simpa [pow_succ'] using padicValNat_factorial_mul (p := p) (p ^ i)
    calc
      padicValNat p (Nat.factorial (p ^ (i + 2)))
        = padicValNat p (Nat.factorial (p ^ (i + 1))) + p ^ (i + 1) := h1
      _ = (p * padicValNat p (Nat.factorial (p ^ i)) + 1) + p * p ^ i := by rw [ih, pow_succ']
      _ = p * (padicValNat p (Nat.factorial (p ^ i)) + p ^ i) + 1 := by ring
      _ = p * padicValNat p (Nat.factorial (p ^ (i + 1))) + 1 := by rw [← h2]

end OMA.P_arxiv_2307_03037

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03037.main := by
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hvp : padicValNat p (Nat.factorial p) = 1 := by
    simpa using padicValNat_factorial_mul (p := p) 1
  constructor
  · intro i
    have hdvd : (Nat.factorial (p ^ i)) ^ p * Nat.factorial p ∣ Nat.factorial (p ^ (i + 1)) := by
      rw [pow_succ]
      exact OMA.P_arxiv_2307_03037.factorial_pow_mul_factorial_dvd (p ^ i) p (pow_pos hp.pos i)
    refine ⟨hdvd, ?_⟩
    have hQ_ne :
        Nat.factorial (p ^ (i + 1)) / ((Nat.factorial (p ^ i)) ^ p * Nat.factorial p) ≠ 0 := by
      intro h0
      have hmul := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at hmul
      exact Nat.factorial_ne_zero _ hmul.symm
    have hvQ :
        padicValNat p
          (Nat.factorial (p ^ (i + 1)) / ((Nat.factorial (p ^ i)) ^ p * Nat.factorial p)) = 0 := by
      rw [padicValNat.div_of_dvd hdvd,
        padicValNat.mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
        padicValNat.pow, hvp, OMA.P_arxiv_2307_03037.padicValNat_factorial_pow_succ]
      omega
    rw [dvd_iff_padicValNat_ne_zero hQ_ne, not_not]
    exact hvQ
  · intro j hj2 hjp
    have hdvd : (Nat.factorial j) ^ p * Nat.factorial p ∣ Nat.factorial (j * p) :=
      OMA.P_arxiv_2307_03037.factorial_pow_mul_factorial_dvd j p (by omega)
    have hvj : padicValNat p (Nat.factorial j) = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rw [hp.dvd_factorial]
      omega
    have hvjp : padicValNat p (Nat.factorial (j * p)) = j := by
      rw [mul_comm j p, padicValNat_factorial_mul, hvj, zero_add]
    have hvQ :
        padicValNat p (Nat.factorial (j * p) / ((Nat.factorial j) ^ p * Nat.factorial p)) =
          j - 1 := by
      rw [padicValNat.div_of_dvd hdvd,
        padicValNat.mul (pow_ne_zero _ (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
        padicValNat.pow, hvjp, hvj, hvp]
      omega
    exact ⟨hdvd, hvQ, dvd_of_one_le_padicValNat (by rw [hvQ]; omega)⟩
