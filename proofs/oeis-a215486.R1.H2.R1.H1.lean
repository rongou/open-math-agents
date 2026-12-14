import OMAReductions.R_oeis_a215486_R1_H2_R1

-- Step oeis-a215486.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a215486.R1.H2.R1
-- Credit: @58trgrgy2s-oss
-- Odd squarefree composites with at most 3 prime factors are not Lehmer numbers: phi(n) | n-1 forces
-- k*phi = n-1 with k in {1,2} by size, and k=2 only allows n = 3*5*15 (15 not prime).

namespace OMA.P_oeis_a215486_R1_H2_R1_H1

theorem core2 (p q k : ℤ) (hp : 3 ≤ p) (hq : 3 ≤ q) (hpq : p ≠ q)
    (h : k * ((p - 1) * (q - 1)) = p * q - 1) : False := by
  have hφ : 0 < (p - 1) * (q - 1) := by nlinarith
  have h2 : 2 ≤ (p - 2) * (q - 2) := by
    rcases lt_or_gt_of_ne hpq with h' | h' <;> nlinarith
  rcases (show k ≤ 0 ∨ k = 1 ∨ 2 ≤ k by omega) with hk | hk | hk
  · nlinarith
  · subst hk; nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hk hφ.le]

theorem core3o (p q r k : ℤ) (hp : 3 ≤ p) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) (hr15 : r ≠ 15)
    (h : k * ((p - 1) * (q - 1) * (r - 1)) = p * q * r - 1) : False := by
  have a1 : 2 * p ≤ 3 * (p - 1) := by linarith
  have a2 : 4 * q ≤ 5 * (q - 1) := by linarith
  have a3 : 6 * r ≤ 7 * (r - 1) := by linarith
  have A := mul_le_mul (mul_le_mul a1 a2 (by linarith) (by linarith)) a3 (by linarith)
    (by nlinarith)
  have hφ : 0 < (p - 1) * (q - 1) * (r - 1) := by
    have : 0 < (p - 1) * (q - 1) := by nlinarith
    nlinarith
  have hpq0 : 0 < p * q := by nlinarith
  have hn : 0 < p * q * r := by nlinarith
  rcases (show k ≤ 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with hk | hk | hk | hk
  · nlinarith
  · subst hk
    have : p ≤ p * q := by nlinarith
    have : p * q ≤ p * q * r := by nlinarith
    nlinarith
  · subst hk
    rcases (show p = 3 ∨ 5 ≤ p by omega) with hp3 | hp5
    · subst hp3
      have e : (q - 4) * (r - 4) = 11 := by linarith
      rcases (show q = 5 ∨ 7 ≤ q by omega) with hq5 | hq7
      · subst hq5; omega
      · nlinarith
    · have b1 : 4 * p ≤ 5 * (p - 1) := by linarith
      have b2 : 6 * q ≤ 7 * (q - 1) := by linarith
      have b3 : 8 * r ≤ 9 * (r - 1) := by linarith
      have B := mul_le_mul (mul_le_mul b1 b2 (by linarith) (by linarith)) b3 (by linarith)
        (by nlinarith)
      nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hk hφ.le]

theorem core3 (p q r k : ℤ) (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (hpo : p % 2 = 1) (hqo : q % 2 = 1) (hro : r % 2 = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hp15 : p ≠ 15) (hq15 : q ≠ 15) (hr15 : r ≠ 15)
    (h : k * ((p - 1) * (q - 1) * (r - 1)) = p * q * r - 1) : False := by
  rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hpr with h2 | h2 <;>
    rcases lt_or_gt_of_ne hqr with h3 | h3
  · exact core3o p q r k hp (by omega) (by omega) hpo hqo hr15 h
  · exact core3o p r q k hp (by omega) (by omega) hpo hro hq15 (by linear_combination h)
  · omega
  · exact core3o r p q k hr (by omega) (by omega) hro hpo hq15 (by linear_combination h)
  · exact core3o q p r k hq (by omega) (by omega) hqo hpo hr15 (by linear_combination h)
  · omega
  · exact core3o q r p k hq (by omega) (by omega) hqo hro hp15 (by linear_combination h)
  · exact core3o r q p k hr (by omega) (by omega) hro hqo hp15 (by linear_combination h)

theorem odd_factor {n p : ℕ} (hodd : Odd n) (hp : p ∈ n.primeFactors) :
    p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  have := hpp.two_le
  have ho := hpp.eq_one_or_self_of_dvd 2
  refine ⟨hpp, by omega, ?_⟩
  rcases hpp.eq_two_or_odd with h | h
  · exact absurd h h2
  · exact h

theorem lehmer3 (n : ℕ) (h1 : 1 < n) (hodd : Odd n) (hsq : Squarefree n) (hnp : ¬ n.Prime)
    (hc : n.primeFactors.card ≤ 3) (hd : Nat.totient n ∣ n - 1) : False := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  obtain ⟨k, hk⟩ := hd
  rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨
      n.primeFactors.card = 3 by omega) with hc | hc | hc | hc
  · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hc
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    rw [hp, Finset.prod_singleton] at hprod
    have : p ∈ n.primeFactors := by rw [hp]; simp
    exact hnp (hprod ▸ Nat.prime_of_mem_primeFactors this)
  · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hc
    obtain ⟨pp, p3, -⟩ := odd_factor hodd (show p ∈ n.primeFactors by rw [hs]; simp)
    obtain ⟨qp, q3, -⟩ := odd_factor hodd (show q ∈ n.primeFactors by rw [hs]; simp)
    rw [hs, Finset.prod_pair hpq] at hprod
    subst hprod
    rw [Nat.totient_mul ((Nat.coprime_primes pp qp).mpr hpq), Nat.totient_prime pp,
      Nat.totient_prime qp] at hk
    have hz : ((p * q - 1 : ℕ) : ℤ) = (((p - 1) * (q - 1) * k : ℕ) : ℤ) := by rw [hk]
    push_cast [Nat.one_le_iff_ne_zero.mpr (show p ≠ 0 by omega),
      Nat.one_le_iff_ne_zero.mpr (show q ≠ 0 by omega),
      Nat.one_le_iff_ne_zero.mpr (show p * q ≠ 0 by positivity)] at hz
    exact core2 p q k (by exact_mod_cast p3) (by exact_mod_cast q3) (by exact_mod_cast hpq)
      (by linear_combination -hz)
  · obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := Finset.card_eq_three.mp hc
    obtain ⟨pp, p3, po⟩ := odd_factor hodd (show p ∈ n.primeFactors by rw [hs]; simp)
    obtain ⟨qp, q3, qo⟩ := odd_factor hodd (show q ∈ n.primeFactors by rw [hs]; simp)
    obtain ⟨rp, r3, ro⟩ := odd_factor hodd (show r ∈ n.primeFactors by rw [hs]; simp)
    rw [hs, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr] at hprod
    subst hprod
    have c1 : Nat.Coprime p (q * r) :=
      Nat.Coprime.mul_right ((Nat.coprime_primes pp qp).mpr hpq) ((Nat.coprime_primes pp rp).mpr hpr)
    rw [Nat.totient_mul c1, Nat.totient_mul ((Nat.coprime_primes qp rp).mpr hqr),
      Nat.totient_prime pp, Nat.totient_prime qp, Nat.totient_prime rp] at hk
    have hz : ((p * (q * r) - 1 : ℕ) : ℤ) = (((p - 1) * ((q - 1) * (r - 1)) * k : ℕ) : ℤ) := by
      rw [hk]
    push_cast [Nat.one_le_iff_ne_zero.mpr (show p ≠ 0 by omega),
      Nat.one_le_iff_ne_zero.mpr (show q ≠ 0 by omega),
      Nat.one_le_iff_ne_zero.mpr (show r ≠ 0 by omega),
      Nat.one_le_iff_ne_zero.mpr (show p * (q * r) ≠ 0 by positivity)] at hz
    have n15 : ∀ x : ℕ, x.Prime → x ≠ 15 := by rintro x hx rfl; norm_num at hx
    exact core3 p q r k (by exact_mod_cast p3) (by exact_mod_cast q3) (by exact_mod_cast r3)
      (by exact_mod_cast po) (by exact_mod_cast qo) (by exact_mod_cast ro)
      (by exact_mod_cast hpq) (by exact_mod_cast hpr) (by exact_mod_cast hqr)
      (by exact_mod_cast n15 p pp) (by exact_mod_cast n15 q qp) (by exact_mod_cast n15 r rp)
      (by linear_combination -hz)

end OMA.P_oeis_a215486_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a215486_R1_H2_R1.H1 := by
  intro n h3 hodd hnp hsq hc hm
  exact OMA.P_oeis_a215486_R1_H2_R1_H1.lehmer3 n (by omega) hodd hsq hnp hc (Nat.dvd_of_mod_eq_zero hm)
