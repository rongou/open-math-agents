import OMAReductions.R_Erdos396_erdos_396_R4_H2_R5_H3_R2

/-! The carry count for doubling after removing the lowest base-p digit. -/

private lemma factorial_block {p : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p) :
    (p*q+r).factorial.factorization p = q.factorial.factorization p + q := by
  induction r with
  | zero => simpa using Nat.factorization_factorial_mul (n := q) hp
  | succ r ih =>
    have hnd : ¬ p ∣ p*q+r+1 := Nat.not_dvd_of_lt_of_lt_mul_succ
      (by omega : p*q < p*q+r+1) (by rw [Nat.mul_add]; omega : p*q+r+1 < p*(q+1))
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.factorization_mul (by omega)
      (Nat.factorial_ne_zero _), Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd,
      zero_add, ih (by omega)]

private lemma binom_balance (p n : ℕ) :
    n.centralBinom.factorization p + 2*n.factorial.factorization p =
      (2*n).factorial.factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at h
  have hv := congrArg (fun x : ℕ => x.factorization p) h
  have hc := (Nat.choose_pos (show n ≤ 2*n by omega)).ne'
  rw [Nat.factorization_mul (mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul hc (Nat.factorial_ne_zero _)] at hv
  simpa only [Nat.centralBinom_eq_two_mul_choose, Finsupp.add_apply, two_mul,
    Nat.add_assoc] using hv


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R5_H3_R2.H1 := by
  intro p n hp
  dsimp only
  have hc := Nat.factorization_choose' (n := n) (k := n) hp (Nat.lt_succ_self _)
  have he : ((Finset.Icc 1 (Nat.log p (2*n))).filter
      (fun j => p^j ≤ 2*(n % p^j))).card = n.centralBinom.factorization p := by
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul, Finset.Ico_add_one_right_eq_Icc] using hc.symm
  rw [he]
  let q := n / p
  let r := n % p
  change _ = q.centralBinom.factorization p + (if p ≤ 2*r then 1+(2*q+1).factorization p else 0)
  have hn : p*q+r = n := Nat.div_add_mod n p
  have hr : r < p := Nat.mod_lt n hp.pos
  have hf := factorial_block hp q r hr
  rw [hn] at hf
  have hb := binom_balance p n
  have hq := binom_balance p q
  split
  next h =>
    have ht := factorial_block hp (2*q+1) (2*r-p) (by omega)
    have hd : 2*n = p*(2*q+1)+(2*r-p) := by rw [← hn]; ring_nf; omega
    rw [← hd, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
      Finsupp.add_apply] at ht
    omega
  next h =>
    have ht := factorial_block hp (2*q) (2*r) (by omega)
    rw [show p*(2*q)+2*r = 2*n by rw [← hn]; ring] at ht
    omega
