import OMAReductions.R_oeis_a190786_R1
import Mathlib

/-!
# Excluding two-prime squares from the odd divisor-sum equation

The parent step asks about odd m with 2m−1 an odd square. If an odd n
satisfies 2σ(n)=3(n+1) and has two prime factors, its smaller prime has
to be 3: otherwise σ(n)/n < (5/4)(7/6) < 3/2.

For n=3^e q^f, the geometric sums give
(3^(e+1)−q)(q^f−1)=4(q−1). This forces f=1 and q+4=3^(e+1).
It eliminates every two-prime odd square, without any size cutoff.

If n has at least three prime factors and 3^e exactly divides n, write
n=3^e N. The equation gives (3^(e+1)−1)(σ(N)−N)=N+3.
For every prime q|N the proper divisors 1 and N/q are distinct, so this
identity forces q ≥ 3^(e+1).

If 3 does not divide n and there are exactly three prime factors,
abundancy forces them to be 5, 7, and a prime r ≤ 31. For r ≤ 23
the ratio exceeds 1.501 already at exponent two. For r = 29 or 31,
exponent two at 5 forces the ratio below 1.5, and larger even
exponents force it above 1.501. This excludes every case.

The remaining steps assume at least three prime factors including 3,
or at least four prime factors excluding 3.

Sources: OEIS A190786 and A063906. A063906 records the family with f=1;
the argument here shows its necessity in the two-prime case.
-/

namespace OMA.R_oeis_a190786_R1_H2_R1
open ArithmeticFunction Finset

private theorem geom_sigma {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p^e) : ℤ) * ((p : ℤ)-1) = (p : ℤ)^(e+1)-1 := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_of_one_le hp.one_lt.le (e+1)
  have hpw : 1 ≤ p^(e+1) := Nat.one_le_pow _ _ hp.pos
  have hz := congrArg (fun n : ℕ => (n : ℤ)) h
  change ((∑ i ∈ range (e+1), p^i)*(p-1) : ℕ) = ((p^(e+1)-1 : ℕ) : ℤ) at hz
  simpa only [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub hpw, Nat.cast_pow,
    Nat.cast_one, Nat.cast_sum] using hz

private theorem sigma_lt {p e : ℕ} (hp : p.Prime) :
    (sigma 1 (p^e) : ℚ) / ((p : ℚ)^e) < (p : ℚ) / ((p : ℚ)-1) := by
  have h : (sigma 1 (p^e) : ℚ) * ((p : ℚ)-1) = (p : ℚ)^(e+1)-1 := by
    exact_mod_cast geom_sigma (e:=e) hp
  have h1 : (0 : ℚ) < (p : ℚ)-1 := by
    have h : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    linarith
  have h2 : (0 : ℚ) < (p : ℚ)^e := by
    exact pow_pos (by exact_mod_cast hp.pos) _
  apply (div_lt_div_iff₀ h2 h1).2
  rw [h, pow_succ]
  linarith

private theorem ratio (n : ℕ) (hn : 0 < n) (hs : 2 * sigma 1 n = 3 * (n+1)) :
    (3/2 : ℚ) < (sigma 1 n : ℚ)/(n : ℚ) := by
  have h : 2 * (sigma 1 n : ℚ) = 3 * ((n : ℚ)+1) := by exact_mod_cast hs
  apply (lt_div_iff₀ (by exact_mod_cast hn)).2
  linarith

private theorem no_large_pair (p q e f : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp5 : 5 ≤ p) (hq7 : 7 ≤ q) :
    2 * sigma 1 (p^e*q^f) ≠ 3 * (p^e*q^f+1) := by
  intro h
  have ht := ratio _ (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) h
  rw [isMultiplicative_sigma.2 (Nat.coprime_pow_primes _ _ hp hq hpq), Nat.cast_mul,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_div_mul_comm] at ht
  have hpp : (5:ℚ) ≤ p := by exact_mod_cast hp5
  have hqq : (7:ℚ) ≤ q := by exact_mod_cast hq7
  have hpU : (sigma 1 (p^e) : ℚ) / ((p : ℚ)^e) < (5/4 : ℚ) := by
    apply (sigma_lt (e:=e) hp).trans_le
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have hqV : (sigma 1 (q^f) : ℚ) / ((q : ℚ)^f) < (7/6 : ℚ) := by
    apply (sigma_lt (e:=f) hq).trans_le
    apply (div_le_iff₀ (by linarith)).2
    linarith
  have hqpos : (0:ℚ) ≤ (sigma 1 (q^f) : ℚ) / ((q : ℚ)^f) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have hb₁ := mul_le_mul_of_nonneg_right (le_of_lt hpU) hqpos
  have hb₂ := mul_lt_mul_of_pos_left hqV (show (0:ℚ) < 5/4 by norm_num)
  have hb := lt_of_le_of_lt hb₁ hb₂
  linarith

private theorem pair_with_three (q e f : ℕ) (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 0 < f)
    (hs : 2 * sigma 1 (3^e*q^f) = 3 * (3^e*q^f+1)) :
    f = 1 ∧ q + 4 = 3^(e+1) := by
  have hq3 : 3 ≠ q := by omega
  rw [isMultiplicative_sigma.2 (Nat.coprime_pow_primes _ _ Nat.prime_three hq hq3)] at hs
  let A := (3:ℤ)^(e+1)
  let R := (q:ℤ)^f
  let U := (sigma 1 (3^e) : ℤ)
  let V := (sigma 1 (q^f) : ℤ)
  have hU : U*2=A-1 := by simpa [U, A] using geom_sigma (e:=e) Nat.prime_three
  have hV : V*((q:ℤ)-1)=(q:ℤ)*R-1 := by
    simpa [V, R, pow_succ, mul_comm] using geom_sigma (e:=f) hq
  have hS : 2*U*V=A*R+3 := by
    have ho : (2:ℤ) * ((sigma 1 (3^e) : ℤ) * (sigma 1 (q^f) : ℤ)) =
        3 * ((3:ℤ)^e * (q:ℤ)^f + 1) := by exact_mod_cast hs
    dsimp [U, V, A, R]
    rw [pow_succ]
    linear_combination ho
  have heq : (A - (q:ℤ))*(R-1) = 4*((q:ℤ)-1) := by
    have hcal : (A-1)*((q:ℤ)*R-1)=(A*R+3)*((q:ℤ)-1) := calc
      _ = (U*2)*(V*((q:ℤ)-1)) := by rw [hU,hV]
      _ = _ := by rw [← hS]; ring
    linear_combination hcal
  have hQ : (5:ℤ) ≤ q := by exact_mod_cast hq5
  have hRq : (q:ℤ) ≤ R := by
    dsimp [R]
    simpa using (pow_le_pow_right₀ (show (1:ℤ) ≤ q by omega) (show 1 ≤ f by omega))
  have hA : 1 ≤ A - (q:ℤ) := by
    by_contra hc
    have hm := mul_nonpos_of_nonpos_of_nonneg (show A - (q:ℤ) ≤ 0 by omega)
      (show (0:ℤ) ≤ R-1 by omega)
    linarith
  have hR : R-1 ≤ 4*((q:ℤ)-1) := by
    have hb := mul_le_mul_of_nonneg_right hA (show (0:ℤ) ≤ R-1 by omega)
    rw [one_mul, heq] at hb
    exact hb
  have hf1 : f = 1 := by
    by_contra hnf
    have hr2 : (q:ℤ)^2 ≤ R :=
      pow_le_pow_right₀ (by omega) (by omega)
    have hsq := mul_nonneg (show (0:ℤ) ≤ q-5 by omega) (show (0:ℤ) ≤ q-5 by omega)
    nlinarith
  subst f
  simp only [R, pow_one] at heq
  have hd : A-(q:ℤ)=4 := by
    apply mul_right_cancel₀ (show (q:ℤ)-1 ≠ 0 by omega)
    exact heq
  have hz : (q:ℤ)+4 = (3:ℤ)^(e+1) := by
    change (3:ℤ)^(e+1)-(q:ℤ)=4 at hd
    omega
  exact ⟨rfl, by exact_mod_cast hz⟩


/-- The odd two-factor solutions all have the form recorded in A063906.
This does not assume that the factors start with 3. -/
theorem classify_two_factors (n : ℕ) (hn : 0 < n) (ho : Odd n)
    (hcard : n.primeFactors.card = 2) (hs : 2*sigma 1 n = 3*(n+1)) :
    ∃ e q : ℕ, 0 < e ∧ q.Prime ∧ 5 ≤ q ∧ n = 3^e*q ∧ q+4=3^(e+1) := by
  obtain ⟨p,q,hne,heq⟩ := Finset.card_eq_two.mp hcard
  wlog hpq : p < q generalizing p q
  · exact this q p hne.symm (by simpa [Finset.pair_comm] using heq) (by omega)
  have hpm : p ∈ n.primeFactors := by simp [heq]
  have hqm : q ∈ n.primeFactors := by simp [heq]
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hop := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hpm)
  have hoq := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hqm)
  let e := n.factorization p
  let f := n.factorization q
  have he : 0 < e := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hpm))
  have hf : 0 < f := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hqm))
  have hnfac : n = p^e*q^f := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    rw [heq, Finset.prod_pair hne]
  have hpo := Nat.odd_iff.mp hop
  have hqo := Nat.odd_iff.mp hoq
  have hp2 := hp.two_le
  by_cases hp3 : p = 3
  · subst p
    have hq5 : 5 ≤ q := by omega
    rw [hnfac] at hs
    obtain ⟨hf1,hform⟩ := pair_with_three q e f hq hq5 hf hs
    exact ⟨e,q,he,hq,hq5,by simpa [hf1] using hnfac,hform⟩
  have hp5 : 5 ≤ p := by omega
  have hq7 : 7 ≤ q := by omega
  rw [hnfac] at hs
  exact (no_large_pair p q e f hp hq hne hp5 hq7 hs).elim

theorem needs_three_factors (n : ℕ) (hn : 0 < n) (ho : Odd n)
    (hpow : ¬ IsPrimePow n) (heven : ∀ p, Even (n.factorization p))
    (hs : 2*sigma 1 n = 3*(n+1)) : 3 ≤ n.primeFactors.card := by
  have h0 : n.primeFactors.card ≠ 0 := by
    intro he
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at he
    rcases he with rfl | rfl
    · omega
    · norm_num at hs
  have h1 : n.primeFactors.card ≠ 1 := by
    simpa only [isPrimePow_iff_card_primeFactors_eq_one] using hpow
  by_contra h3
  have h2 : n.primeFactors.card = 2 := by omega
  obtain ⟨e,q,he,hq,hq5,hnq,_⟩ := classify_two_factors n hn ho h2 hs
  have q3 : q ≠ 3 := by omega
  have hcop : Nat.Coprime (3^e) q := by
    simpa using Nat.coprime_pow_primes e 1 Nat.prime_three hq q3.symm
  have hfact : n.factorization q = 1 := by
    rw [hnq, Nat.factorization_mul_of_coprime hcop, Finsupp.add_apply, hq.factorization_self]
    have h3q : (3^e : ℕ).factorization q = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply,
        Nat.factorization_eq_zero_of_not_dvd (by
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).not.mpr q3)]
      simp
    omega
  have hqev := heven q
  rw [hfact] at hqev
  norm_num at hqev


theorem cofactor_prime_lower_bound (e N q : ℕ) (he : 1 ≤ e) (hq : q.Prime)
    (hqN : q ∣ N) (hproper : q < N) (hc : Nat.Coprime (3^e) N)
    (hs : 2 * sigma 1 (3^e*N) = 3*(3^e*N+1)) :
    3^(e+1) ≤ q := by
  obtain ⟨a,ha,haN⟩ := (Nat.mem_properDivisors_iff_exists (by omega)).mp
    (Nat.mem_properDivisors.mpr ⟨hqN,hproper⟩)
  have hqa : N = q*a := haN
  have hapos : 0 < a := by omega
  have hasmall : a < N := by
    rw [hqa]
    exact lt_mul_of_one_lt_left hapos hq.one_lt
  have haD : a ∣ N := ⟨q, by rw [hqa, mul_comm]⟩
  have hsum : N + a + 1 ≤ sigma 1 N := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hsub : ({a,1} : Finset ℕ) ⊆ N.properDivisors := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨haD,hasmall⟩
      · exact Nat.one_mem_properDivisors_iff_one_lt.mpr (by have := hq.one_lt; omega)
    have hb := Finset.sum_le_sum_of_subset hsub (f := id)
    simp [show a ≠ 1 by omega] at hb
    omega
  rw [isMultiplicative_sigma.2 hc] at hs
  let A := (3:ℤ)^(e+1)
  let S := (sigma 1 N : ℤ)
  have hA : (9:ℤ) ≤ A := by
    dsimp [A]
    norm_num
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 2 ≤ e+1)
  have hSigma : (A-1) * (S-(N:ℤ)) = (N:ℤ)+3 := by
    have hU : (sigma 1 (3^e) : ℤ)*2 = A-1 := by
      simpa [A] using geom_sigma (e:=e) Nat.prime_three
    have hS : (2:ℤ) * ((sigma 1 (3^e) : ℤ)*S) =
        3*((3:ℤ)^e*(N:ℤ)+1) := by
      dsimp [S]
      exact_mod_cast hs
    have hT : (A-1)*S = A*(N:ℤ)+3 := by
      rw [← hU]
      change (sigma 1 (3^e) : ℤ)*2*S=(3:ℤ)^(e+1)*(N:ℤ)+3
      rw [pow_succ]
      linear_combination hS
    linear_combination hT
  by_contra hqsmall
  have hqle : (q:ℤ) ≤ A-1 := by
    dsimp [A]
    have hh : q < 3^(e+1) := by omega
    exact Int.le_sub_one_of_lt (by exact_mod_cast hh)
  have hS : (a:ℤ)+1 ≤ S-(N:ℤ) := by
    have hh : (N:ℤ)+(a:ℤ)+1 ≤ S := by
      dsimp [S]
      exact_mod_cast hsum
    omega
  have hprod := mul_le_mul_of_nonneg_left hS (show (0:ℤ) ≤ A-1 by omega)
  have haGe := mul_le_mul_of_nonneg_right hqle (show (0:ℤ) ≤ a by exact_mod_cast Nat.zero_le a)
  have heq : (N:ℤ) = (q:ℤ)*a := by exact_mod_cast hqa
  rw [hSigma, mul_add, mul_one] at hprod
  omega


theorem prime_lower_bound (n : ℕ) (hn : 0 < n) (hcard : 3 ≤ n.primeFactors.card)
    (h3 : 3 ∣ n) (hEq : 2*sigma 1 n = 3*(n+1))
    (q : ℕ) (hq : q.Prime) (hq3 : q ≠ 3) (hqD : q ∣ n) :
    3^(n.factorization 3 + 1) ≤ q := by
  let e := n.factorization 3
  let N := ordCompl[3] n
  have hfac : 3^e * N = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have he : 1 ≤ e := (Nat.prime_three.dvd_iff_one_le_factorization hn.ne').mp h3
  have hcop : Nat.Coprime (3^e) N :=
    (Nat.coprime_ordCompl Nat.prime_three hn.ne').pow_left _
  have hqd : q ∣ N :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hqD
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).not.mpr hq3.symm)
  have hN : 0 < N := Nat.ordCompl_pos 3 hn.ne'
  have hproper : q < N := by
    have hle := Nat.le_of_dvd hN hqd
    by_contra hh
    have hqN : N = q := by omega
    rw [← hfac, hqN, Nat.primeFactors_mul (pow_ne_zero _ (by decide)) hq.ne_zero,
      Nat.primeFactors_pow _ (by omega), Nat.prime_three.primeFactors, hq.primeFactors] at hcard
    simp [hq3.symm] at hcard
  exact cofactor_prime_lower_bound e N q he hq hqd hproper hcop (by simpa only [hfac] using hEq)


private def abund (p e : ℕ) : ℚ := (sigma 1 (p^e) : ℚ) / (p:ℚ)^e

private theorem abund_nn (p e : ℕ) : 0 ≤ abund p e :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem abund_cap (p e s : ℕ) (hp : p.Prime) (hs : 2 ≤ s) (hsp : s ≤ p) :
    abund p e ≤ (s:ℚ)/((s:ℚ)-1) := by
  have hsQ : (2:ℚ) ≤ s := by exact_mod_cast hs
  have hpQ : (s:ℚ) ≤ p := by exact_mod_cast hsp
  exact (sigma_lt (e:=e) hp).le.trans ((div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith))

private theorem abund_formula {p e : ℕ} (hp : p.Prime) :
    abund p e = (p:ℚ)/((p:ℚ)-1) - 1/((p:ℚ)^e*((p:ℚ)-1)) := by
  have h : (sigma 1 (p^e) : ℚ) * ((p : ℚ)-1) = (p : ℚ)^(e+1)-1 := by
    exact_mod_cast geom_sigma (e:=e) hp
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hden : (p:ℚ)-1 ≠ 0 := by linarith
  have hval := (eq_div_iff hden).2 h
  unfold abund
  rw [hval, pow_succ]
  field_simp [ne_of_gt hp0, hden]

private theorem abund_mono {p e f : ℕ} (hp : p.Prime) (hef : e ≤ f) :
    abund p e ≤ abund p f := by
  rw [abund_formula hp, abund_formula hp]
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  apply sub_le_sub_left
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le hef) (by linarith))

private theorem abund_small (p e : ℕ) (hp : p.Prime) (he : 2 ≤ e) (h23 : p ≤ 23) :
    (553/529 : ℚ) ≤ abund p e := by
  apply le_trans _ (abund_mono hp he)
  have hpQ : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hsQ : (p:ℚ) ≤ 23 := by exact_mod_cast h23
  have hq2 : (p:ℚ)^2 ≤ 529 := by nlinarith [mul_nonneg hpQ.le (sub_nonneg.mpr hsQ)]
  have hm1 : (1/23:ℚ) ≤ 1/(p:ℚ) :=
    div_le_div_of_nonneg_left zero_le_one hpQ hsQ
  have hm2 : (1/529:ℚ) ≤ 1/(p:ℚ)^2 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hpQ _) hq2
  unfold abund
  rw [sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  calc
    _ ≤ (1:ℚ) + 1/(p:ℚ) + 1/(p:ℚ)^2 := by linarith
    _ = _ := by field_simp; ring

private theorem mul3_le {x y z A B C : ℚ} (hx : x ≤ A) (hy : y ≤ B) (hz : z ≤ C)
    (hY : 0 ≤ y) (hZ : 0 ≤ z) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    x*y*z ≤ A*B*C :=
  mul_le_mul (mul_le_mul hx hy hY hA) hz hZ (mul_nonneg hA hB)

private theorem abundance_three_large (p q r a b c : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p < q) (hqr : q < r)
    (hp5 : 5 ≤ p) (hoq : Odd q) (hor : Odd r)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hea : Even a) :
    2*sigma 1 (p^a*q^b*r^c) ≠ 3*(p^a*q^b*r^c+1) := by
  intro h
  let N := p^a*q^b*r^c
  have hR : (3/2 : ℚ) < (sigma 1 N : ℚ)/(N:ℚ) :=
    ratio _ (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _)) h
  have hProduct : (sigma 1 N : ℚ)/(N:ℚ) = abund p a * abund q b * abund r c := by
    have hpqC := Nat.coprime_pow_primes a b hp hq hpq.ne
    have hprC := Nat.coprime_pow_primes a c hp hr (hpq.trans hqr).ne
    have hqrC := Nat.coprime_pow_primes b c hq hr hqr.ne
    dsimp [N, abund]
    rw [isMultiplicative_sigma.2 (hprC.mul_left hqrC), isMultiplicative_sigma.2 hpqC]
    push_cast
    ring
  rw [hProduct] at hR
  have hqmod := Nat.odd_iff.mp hoq
  have hrmod := Nat.odd_iff.mp hor
  have hq11 : q < 11 := by
    by_contra hq11
    have hr13 : 13 ≤ r := by omega
    have hUpper := mul3_le (abund_cap p a 5 hp (by decide) hp5)
      (abund_cap q b 11 hq (by decide) (by omega))
      (abund_cap r c 13 hr (by decide) hr13)
      (abund_nn q b) (abund_nn r c) (by norm_num) (by norm_num)
    norm_num at hUpper
    linarith
  have hq9 : q ≠ 9 := by rintro rfl; norm_num at hq
  have hq7 : q = 7 := by omega
  have hpmod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hpEq : p = 5 := by omega
  subst p; subst q
  have hr9 : r ≠ 9 := by rintro rfl; norm_num at hr
  have hr11 : 11 ≤ r := by omega
  have hr37 : r < 37 := by
    by_contra hr37
    have hUpper := mul3_le (abund_cap 5 a 5 hp (by decide) (by decide))
      (abund_cap 7 b 7 hq (by decide) (by decide))
      (abund_cap r c 37 hr (by decide) (by omega))
      (abund_nn 7 b) (abund_nn r c) (by norm_num) (by norm_num)
    norm_num at hUpper
    linarith
  have hN : 2000 ≤ N := by
    have h5 : 25 ≤ (5:ℕ)^a := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) ha
    have h7 : 49 ≤ (7:ℕ)^b := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (7:ℕ)) hb
    have hR2 : 121 ≤ r^c := by
      have hh := (Nat.pow_le_pow_left hr11 2).trans (Nat.pow_le_pow_right hr.pos hc)
      simpa using hh
    exact (show 2000 ≤ 25*49*121 by decide).trans (Nat.mul_le_mul (Nat.mul_le_mul h5 h7) hR2)
  have hRhat : abund 5 a * abund 7 b * abund r c < 1501/1000 := by
    rw [← hProduct]
    have hpN : (0:ℚ) < N := by exact_mod_cast (show 0 < N by omega)
    apply (div_lt_iff₀ hpN).2
    have hh : (2:ℚ) * (sigma 1 N : ℚ) = 3*((N:ℚ)+1) := by
      exact_mod_cast (show 2*sigma 1 N = 3*(N+1) from h)
    have hqN : (2000:ℚ) ≤ N := by exact_mod_cast hN
    linarith
  by_cases h23 : r ≤ 23
  · have h5 : (31/25:ℚ) ≤ abund 5 a := by
      exact (by norm_num [abund_formula hp] :
        (31/25:ℚ) ≤ abund 5 2).trans (abund_mono hp ha)
    have h7 : (57/49:ℚ) ≤ abund 7 b := by
      exact (by norm_num [abund_formula hq] :
        (57/49:ℚ) ≤ abund 7 2).trans (abund_mono hq hb)
    have hLower := mul3_le h5 h7 (abund_small r c hr hc h23)
      (by norm_num) (by norm_num) (abund_nn 5 a) (abund_nn 7 b)
    linarith
  have hrLarge : r = 29 ∨ r = 31 := by
    interval_cases r <;> norm_num at hr
    all_goals decide
  have hr29 : 29 ≤ r := by omega
  by_cases htwo : a = 2
  · subst a
    have h5 : abund 5 2 ≤ (31/25:ℚ) := by
      norm_num [abund_formula hp]
    have hUpper := mul3_le h5
      (abund_cap 7 b 7 hq (by decide) (by decide)) (abund_cap r c 29 hr (by decide) hr29)
      (abund_nn 7 b) (abund_nn r c) (by norm_num) (by norm_num)
    norm_num at hUpper
    linarith
  have ha4 : 4 ≤ a := by obtain ⟨t,ht⟩ := hea; omega
  have h5 : (781/625:ℚ) ≤ abund 5 a := by
    exact (by norm_num [abund_formula hp] :
      (781/625:ℚ) ≤ abund 5 4).trans (abund_mono hp ha4)
  have h7 : (57/49:ℚ) ≤ abund 7 b := by
    exact (by norm_num [abund_formula hq] :
      (57/49:ℚ) ≤ abund 7 2).trans (abund_mono hq hb)
  have hrmin : (993/961:ℚ) ≤ abund r c := by
    refine le_trans ?_ (abund_mono hr hc)
    rcases hrLarge with rfl | rfl <;>
      norm_num [abund_formula hr]
  have hLower := mul3_le h5 h7 hrmin (by norm_num) (by norm_num)
    (abund_nn 5 a) (abund_nn 7 b)
  linarith


theorem needs_four_factors_without_three (n : ℕ) (hn : 0 < n) (ho : Odd n) (h3 : ¬ 3∣n)
    (hpow : ¬ IsPrimePow n) (heven : ∀ p, Even (n.factorization p))
    (hs : 2*sigma 1 n = 3*(n+1)) : 4 ≤ n.primeFactors.card := by
  have hcard3 := needs_three_factors n hn ho hpow heven hs
  by_contra hcard4
  have hcard : n.primeFactors.card = 3 := by omega
  let F := n.primeFactors.orderEmbOfFin hcard
  have hpq : F 0 < F 1 := F.strictMono (by decide)
  have hqr : F 1 < F 2 := F.strictMono (by decide)
  have hmem (i : Fin 3) : F i ∈ n.primeFactors := n.primeFactors.orderEmbOfFin_mem hcard i
  have hprime (i : Fin 3) : (F i).Prime := Nat.prime_of_mem_primeFactors (hmem i)
  have hdiv (i : Fin 3) : F i ∣ n := Nat.dvd_of_mem_primeFactors (hmem i)
  have hodd (i : Fin 3) : Odd (F i) := Odd.of_dvd_nat ho (hdiv i)
  have hn3 (i : Fin 3) : F i ≠ 3 := by
    intro hi
    exact h3 (hi ▸ hdiv i)
  have hp5 : 5 ≤ F 0 := by
    have hp2 := (hprime 0).two_le
    have hpo := Nat.odd_iff.mp (hodd 0)
    have hp3 := hn3 0
    omega
  have hE (i : Fin 3) : 2 ≤ n.factorization (F i) := by
    have hpos : 0 < n.factorization (F i) := Nat.pos_of_ne_zero
      (Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hmem i))
    obtain ⟨u,hu⟩ := heven (F i)
    omega
  have hfac : n = (F 0)^(n.factorization (F 0)) * (F 1)^(n.factorization (F 1)) *
      (F 2)^(n.factorization (F 2)) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    nth_rw 1 [← n.primeFactors.map_orderEmbOfFin_univ hcard, Finset.prod_map, Fin.prod_univ_three]
    rfl
  have hh := abundance_three_large (F 0) (F 1) (F 2) _ _ _
    (hprime 0) (hprime 1) (hprime 2) hpq hqr hp5 (hodd 1) (hodd 2) (hE 0) (hE 1) (hE 2)
    (heven (F 0))
  exact hh ((congrArg (fun x : ℕ => 2*sigma 1 x) hfac).symm.trans
    (hs.trans (congrArg (fun x : ℕ => 3*(x+1)) hfac)))


/-- The remaining odd-square problem when 3 divides the square. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Odd m →
  let n := 2*m-1
  (∀ p, Even (n.factorization p)) → 3 ≤ n.primeFactors.card → 3 ∣ n →
  (∀ q : ℕ, q.Prime → q ≠ 3 → q ∣ n → 3^(n.factorization 3+1) ≤ q) →
  sigma 1 n ≠ 3*m

/-- The remaining odd-square problem when 3 does not divide the square. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Odd m →
  let n := 2*m-1
  (∀ p, Even (n.factorization p)) → 4 ≤ n.primeFactors.card → ¬ 3 ∣ n →
  sigma 1 n ≠ 3*m

theorem main : H1 → H2 → OMA.R_oeis_a190786_R1.H2 := by
  intro h₁ h₂ m hm ho he hpow hs
  let n := 2*m-1
  have hn : 0 < n := by dsimp [n]; omega
  have hodd : Odd n := ⟨m-1, by dsimp [n]; omega⟩
  have hEq : 2*sigma 1 n = 3*(n+1) := by
    dsimp [n]
    omega
  have hcard := needs_three_factors n hn hodd hpow he hEq
  by_cases h3 : 3 ∣ n
  · exact h₁ m hm ho he hcard h3 (prime_lower_bound n hn hcard h3 hEq) hs
  · exact h₂ m hm ho he (needs_four_factors_without_three n hn hodd h3 hpow he hEq) h3 hs

end OMA.R_oeis_a190786_R1_H2_R1
