import OMAStatements.S_oeis_a367708
import Mathlib

/-!
# Cofinitely many highly composite numbers lie in A367708

Let `P` be the largest prime dividing a highly composite `n`, and choose a
prime `Q` with `P < Q ≤ 2P`. Elementary prime exchanges at a divisor-count
record yield initial prime support and the exponent bound
`p^((v_p(n)+1)/2) ≤ Q`. Replacing one copy of each of two repeated primes
by `Q` implies that primes above `2P/11` occur only once when `P` is large.
Primes contributing a third or subsequent copy are at most `sqrt(2P)`.
Chebyshev's elementary estimates show that the logarithms of the singly
occurring large primes exceed the excess contribution from those small
primes. Thus `n < rad(n)^2` eventually.

Other prime exchanges show that the extra copies of 2 and 3 already give
`n / rad(n) ≥ Q`. Bounded largest prime implies bounded `n`, proving
the stated finite-exception result.

The classical least-number prime exchange method goes back to Ramanujan,
*Highly Composite Numbers* (1915), DOI 10.1112/plms/s2_14.1.347.
-/

namespace A367708

open Finset
open scoped Nat

private def Highly (n : ℕ) : Prop :=
  0 < n ∧ ∀ j : ℕ, 0 < j → j < n → j.divisors.card < n.divisors.card

private theorem count_pow {p a : ℕ} (hp : p.Prime) :
    (p^a).divisors.card = a+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private theorem count_two {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpx : ¬ p ∣ x) (hqx : ¬ q ∣ x) (a b : ℕ) :
    (p^a * (q^b*x)).divisors.card = (a+1)*(b+1)*x.divisors.card := by
  have hpq := (Nat.coprime_primes hp hq).mpr hne
  have hpx' := hp.coprime_iff_not_dvd.mpr hpx
  have hqx' := hq.coprime_iff_not_dvd.mpr hqx
  rw [((hpq.pow_right b).mul_right hpx').pow_left a |>.card_divisors_mul,
    (hqx'.pow_left b).card_divisors_mul, count_pow hp, count_pow hq, mul_assoc]

/-- Peel two distinct prime powers off the same integer. -/
private theorem split_two {n p q : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ∃ x : ℕ, 0 < x ∧ ¬ p ∣ x ∧ ¬ q ∣ x ∧
      n = p^(n.factorization p) * (q^(n.factorization q)*x) := by
  let r := ordCompl[p] n
  let x := ordCompl[q] r
  have hr : 0 < r := Nat.ordCompl_pos p hn
  have hx : 0 < x := Nat.ordCompl_pos q hr.ne'
  have hrq : r.factorization q = n.factorization q := by
    dsimp [r]
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne hne.symm]
  have hprod : q^(n.factorization q)*x = r := by
    rw [←hrq]
    exact Nat.ordProj_mul_ordCompl_eq_self r q
  refine ⟨x, hx, ?_, Nat.not_dvd_ordCompl hq hr.ne', ?_⟩
  · exact fun h => Nat.not_dvd_ordCompl hp hn (h.trans (Nat.ordCompl_dvd r q))
  · rw [hprod]
    exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

private theorem no_swap_two {n p q a b : ℕ} (hn : Highly n)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hsize : p^a * q^b < p^(n.factorization p) * q^(n.factorization q))
    (hcount : (n.factorization p+1)*(n.factorization q+1) ≤ (a+1)*(b+1)) :
    False := by
  obtain ⟨x, hx, hpx, hqx, he⟩ := split_two hn.1.ne' hp hq hne
  let m := p^a * (q^b*x)
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) (Nat.mul_pos (pow_pos hq.pos _) hx)
  have hmn : m < n := by
    rw [he]
    dsimp [m]
    simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right hsize hx
  have hc := hn.2 m hm hmn
  have h1 := count_two hp hq hne hpx hqx a b
  have h2 := count_two hp hq hne hpx hqx (n.factorization p) (n.factorization q)
  change m.divisors.card = _ at h1
  rw [h1] at hc
  nth_rw 1 [he] at hc
  rw [h2] at hc
  exact (not_lt_of_ge (Nat.mul_le_mul_right _ hcount)) hc

private theorem has_initial_primes {n p q : ℕ} (hn : Highly n)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hqn : q ∣ n) : p ∣ n := by
  by_cases hpn : p ∣ n
  · exact hpn
  have h0 : n.factorization p = 0 := (Nat.factorization_eq_zero_iff _ _).2 (Or.inr (Or.inl hpn))
  have hq0 := hq.factorization_pos_of_dvd hn.1.ne' hqn
  let e := n.factorization q - 1
  have he : n.factorization q = e+1 := by dsimp [e]; omega
  apply False.elim
  apply no_swap_two (a:=1) (b:=e) hn hp hq hpq.ne
  · rw [h0, he, pow_zero, one_mul, pow_one, pow_succ]
    simpa only [mul_comm p] using Nat.mul_lt_mul_of_pos_left hpq (pow_pos hq.pos e)
  · rw [h0, he]
    nlinarith only [show 0 ≤ e by omega]

private theorem power_exchange {n p Q : ℕ} (hn : Highly n)
    (hp : p.Prime) (hQ : Q.Prime) (hneq : p ≠ Q) (hQn : ¬ Q ∣ n) :
    p ^ ((n.factorization p+1)/2) ≤ Q := by
  let e := n.factorization p
  let k := (e+1)/2
  have hk : k ≤ e := by dsimp [k]; omega
  by_contra! hlarge
  have h0 : n.factorization Q = 0 := (Nat.factorization_eq_zero_iff _ _).2 (Or.inr (Or.inl hQn))
  refine no_swap_two (a:=e-k) (b:=1) hn hp hQ hneq ?_ ?_
  · rw [h0, pow_zero, mul_one, pow_one]
    change p^(e-k)*Q < p^e
    calc
      p^(e-k)*Q < p^(e-k)*p^k := Nat.mul_lt_mul_of_pos_left hlarge (pow_pos hp.pos _)
      _ = p^e := by rw [←pow_add, Nat.sub_add_cancel hk]
  · rw [h0]
    change (e+1)*1 ≤ (e-k+1)*2
    dsimp [k]
    omega

private theorem replace_largest {n p P k : ℕ} (hn : Highly n)
    (hp : p.Prime) (hP : P.Prime) (hne : p ≠ P) (hPn : P ∣ n)
    (hk : n.factorization p+1 ≤ k) :
    P ≤ p^k := by
  let a := n.factorization p
  let b := n.factorization P - 1
  have hP0 := hP.factorization_pos_of_dvd hn.1.ne' hPn
  have hb : n.factorization P = b+1 := by dsimp [b]; omega
  by_contra! hsmall
  refine no_swap_two (a:=a+k) (b:=b) hn hp hP hne ?_ ?_
  · rw [hb, pow_add, pow_succ]
    change p^a*p^k*P^b < p^a*(P^b*P)
    rw [mul_comm (P^b) P, ←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hsmall (pow_pos hp.pos a)) (pow_pos hP.pos b)
  · rw [hb]
    change (a+1)*(b+2) ≤ (a+k+1)*(b+1)
    have hka : 2*(a+1) ≤ a+k+1 := by change a+1 ≤ k at hk; omega
    calc
      (a+1)*(b+2) ≤ (a+1)*(2*(b+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*(a+1))*(b+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hka

/-- Swapping one copy of each repeated prime for an absent prime cannot improve the record. -/
private theorem repeated_exchange {n p q Q : ℕ} (hn : Highly n)
    (hp : p.Prime) (hq : q.Prime) (hQ : Q.Prime)
    (hne : p ≠ q) (hpQ : p ≠ Q) (hqQ : q ≠ Q)
    (hQn : ¬ Q ∣ n) (ha : 2 ≤ n.factorization p) (hb : 3 ≤ n.factorization q) :
    p*q ≤ Q := by
  by_contra! hsize
  obtain ⟨x, hx, hpx, hqx, he⟩ := split_two hn.1.ne' hp hq hne
  have hQx : ¬ Q ∣ x := by
    intro hd
    apply hQn
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  have hpQx : ¬ p ∣ Q*x := by
    intro hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact hpQ ((Nat.prime_dvd_prime_iff_eq hp hQ).mp hd)
    · exact hpx hd
  have hqQx : ¬ q ∣ Q*x := by
    intro hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · exact hqQ ((Nat.prime_dvd_prime_iff_eq hq hQ).mp hd)
    · exact hqx hd
  let a := n.factorization p - 1
  let b := n.factorization q - 1
  have ea : n.factorization p = a+1 := by dsimp [a]; omega
  have eb : n.factorization q = b+1 := by dsimp [b]; omega
  let m := p^a * (q^b*(Q*x))
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _)
    (Nat.mul_pos (pow_pos hq.pos _) (Nat.mul_pos hQ.pos hx))
  have hmn : m < n := by
    have hh := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left hsize
        (Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b))) hx
    calc
      m = (p^a*q^b*Q)*x := by dsimp [m]; ring
      _ < (p^a*q^b*(p*q))*x := hh
      _ = p^(a+1) * (q^(b+1)*x) := by simp only [pow_succ]; ring
      _ = n := by rw [← ea, ← eb, ← he]
  have hc := hn.2 m hm hmn
  have h1 := count_two hp hq hne hpQx hqQx a b
  have h2 := count_two hp hq hne hpx hqx (n.factorization p) (n.factorization q)
  change m.divisors.card = _ at h1
  rw [h1, (hQ.coprime_iff_not_dvd.mpr hQx).card_divisors_mul,
    hQ.divisors, Finset.card_pair hQ.ne_one.symm] at hc
  nth_rw 1 [he] at hc
  rw [h2, ea, eb] at hc
  have hcount : (a+1+1)*(b+1+1) ≤ (a+1)*(b+1)*2 := by
    have ha' : 1 ≤ a := by dsimp [a]; omega
    have hb' : 2 ≤ b := by dsimp [b]; omega
    have hab : 2 ≤ a*b := by simpa using Nat.mul_le_mul ha' hb'
    nlinarith only [hab]
  exact not_lt_of_ge (Nat.mul_le_mul_right x.divisors.card hcount)
    (by simpa only [mul_assoc] using hc)

private theorem primeSupport {n P : ℕ} (hn : Highly n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ p ∈ n.primeFactors, p ≤ P) :
    n.primeFactors = Nat.primesLE P := by
  ext p
  rw [Nat.mem_primesLE]
  constructor
  · intro hp
    exact ⟨hmax p hp, Nat.prime_of_mem_primeFactors hp⟩
  · rintro ⟨hple, hp⟩
    rcases hple.eq_or_lt with rfl | hlt
    · exact hP
    · exact Nat.mem_primeFactors.mpr
        ⟨hp, has_initial_primes hn hp (Nat.prime_of_mem_primeFactors hP) hlt
          (Nat.dvd_of_mem_primeFactors hP), hn.1.ne'⟩

open Filter Asymptotics

/-- The logarithmic weight of primes in the top portion eventually dominates the
weight that can come from third and subsequent copies of primes below sqrt(2P). -/
private theorem theta_margin :
    ∃ K : ℕ, ∀ P : ℕ, K ≤ P → 2 ≤ P →
      2*√(2*(P:ℝ))*Real.log (2*P) <
        Chebyshev.theta P - Chebyshev.theta (2*(P:ℝ)/11) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)
  obtain ⟨z, hz⟩ := eventually_atTop.1 (ho.bound (show 0 < Real.log 2 / 64 by positivity))
  obtain ⟨K, hK⟩ := exists_nat_ge z
  refine ⟨K, fun P hKP hP => ?_⟩
  let x : ℝ := P
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hP
  have hKx : z ≤ 2*x := by
    have hKx' : (K:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hKP
    linarith
  have hb := hz (2*x) hKx
  have hx2 : 0 ≤ 2*x := by positivity
  have hL : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hs : 1 ≤ √(2*x) := (Real.le_sqrt (by norm_num) hx2).2 (by linarith)
  have hs2 : (√(2*x))^2 = 2*x := Real.sq_sqrt hx2
  have hb' : Real.log (2*x) ≤ (Real.log 2/64)*√(2*x) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hL, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hb
  have hm := mul_le_mul_of_nonneg_left hb' (Real.sqrt_nonneg (2*x))
  have hprod : √(2*x) * Real.log (2*x) ≤ Real.log 2/64*(2*x) := by
    calc
      _ ≤ √(2*x)*(Real.log 2/64*√(2*x)) := hm
      _ = Real.log 2/64*(√(2*x))^2 := by ring
      _ = _ := by rw [hs2]
  have hlog : Real.log x ≤ Real.log (2*x) := Real.log_le_log (by linarith) (by linarith)
  have hsqrt : √x ≤ √(2*x) := Real.sqrt_le_sqrt (by linarith)
  have hsmall1 : √x*Real.log x ≤ √(2*x)*Real.log (2*x) :=
    mul_le_mul hsqrt hlog (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
  have hsmall2 : Real.log (x+1) ≤ √(2*x)*Real.log (2*x) :=
    (Real.log_le_log (by linarith) (by linarith)).trans (le_mul_of_one_le_left hL hs)
  have hlow := Chebyshev.theta_ge P
  have hup := Chebyshev.theta_le_log4_mul_x (x:=2*x/11) (by positivity)
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog4] at hup
  change 2*√(2*x)*Real.log (2*x) < Chebyshev.theta x - Chebyshev.theta (2*x/11)
  change x * Real.log 2 - Real.log (x+1) - 2*√x*Real.log x ≤ Chebyshev.theta x at hlow
  nlinarith only [hprod, hsmall1, hsmall2, hlow, hup, mul_pos (show 0 < x by linarith) hl]

private theorem term_growth {n p Q : ℕ} (hp : p.Prime)
    (h : p^((n.factorization p+1)/2) ≤ Q) :
    p^(n.factorization p) ≤ Q^2 := by
  let k := (n.factorization p+1)/2
  have he : n.factorization p ≤ k*2 := by dsimp [k]; omega
  calc
    p^(n.factorization p) ≤ p^(k*2) := Nat.pow_le_pow_right hp.pos he
    _ = (p^k)^2 := pow_mul _ _ _
    _ ≤ Q^2 := Nat.pow_le_pow_left h _

private theorem prime_log_sum {n : ℕ} :
    Real.log (n:ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*Real.log (p:ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private theorem radical_upper {n P Q K : ℕ} (hn : Highly n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ p ∈ n.primeFactors, p ≤ P)
    (hQ : Q.Prime) (hPQ : P < Q) (hQb : Q ≤ 2*P)
    (hcut : K ≤ P) (hbig : 11^3 < P)
    (hK : ∀ P : ℕ, K ≤ P → 2 ≤ P →
      2*√(2*(P:ℝ))*Real.log (2*P) <
        Chebyshev.theta P - Chebyshev.theta (2*(P:ℝ)/11)) :
    n < (∏ p ∈ n.primeFactors, p)^2 := by
  have hPP : P.Prime := Nat.prime_of_mem_primeFactors hP
  have hQn : ¬ Q ∣ n := by
    intro hd
    have := hmax Q (Nat.mem_primeFactors.mpr ⟨hQ, hd, hn.1.ne'⟩)
    omega
  have hS := primeSupport hn hP hmax
  have h11 : Nat.Prime 11 := by decide
  have h11e : 3 ≤ n.factorization 11 := by
    by_contra! hh
    exact (not_le_of_gt hbig) (replace_largest hn h11 hPP (by omega)
      (Nat.dvd_of_mem_primeFactors hP) (k:=3) (by omega))
  let B : ℝ := 2*(P:ℝ)
  have hB : 2 ≤ B := by dsimp [B]; exact_mod_cast (show 2 ≤ 2*P by omega)
  let T := n.primeFactors.filter (fun p => p^2 ≤ 2*P)
  let U := n.primeFactors.filter (fun p : ℕ => B/11 < (p:ℝ))
  have hpow (p : ℕ) (hp : p ∈ n.primeFactors) :
      p^((n.factorization p+1)/2) ≤ Q :=
    power_exchange hn (Nat.prime_of_mem_primeFactors hp) hQ
      (by have := hmax p hp; omega) hQn
  have hU (p : ℕ) (hp : p ∈ U) : n.factorization p = 1 := by
    obtain ⟨hpm, hpl⟩ := Finset.mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hs := hpp.factorization_pos_of_dvd hn.1.ne' (Nat.dvd_of_mem_primeFactors hpm)
    have hp11 : p ≠ 11 := by
      rintro rfl
      have hP' : (1331:ℝ) < P := by exact_mod_cast hbig
      dsimp [B] at hpl
      norm_num at hpl
      linarith
    by_contra! hnot
    have hf := repeated_exchange hn hpp h11 hQ hp11
      (by have := hmax p hpm; omega) (by omega) hQn (by omega) h11e
    have hf' : (p:ℝ)*11 ≤ B := by
      dsimp [B]
      exact_mod_cast (hf.trans hQb)
    linarith
  have hT (p : ℕ) (hp : p ∈ n.primeFactors) (h : 3 ≤ n.factorization p) : p ∈ T := by
    refine Finset.mem_filter.mpr ⟨hp, ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ((Nat.pow_le_pow_right hpp.pos (show 2 ≤ (n.factorization p+1)/2 by omega)).trans
      (hpow p hp)).trans hQb
  have hweight (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p:ℝ)*Real.log p - 2*Real.log p ≤
        (if p ∈ T then 2*Real.log B else 0) - (if p ∈ U then Real.log p else 0) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hl : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hLB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    by_cases hu : p ∈ U
    · simp only [if_pos hu, hU p hu, Nat.cast_one, one_mul]
      split <;> linarith
    · simp only [if_neg hu, sub_zero]
      by_cases ht : p ∈ T
      · rw [if_pos ht]
        have hw := (term_growth hpp (hpow p hp)).trans (Nat.pow_le_pow_left hQb 2)
        have hw' : (p:ℝ)^(n.factorization p) ≤ B^2 := by dsimp [B]; exact_mod_cast hw
        have hpR : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
        have hh := Real.log_le_log (pow_pos hpR (n.factorization p)) hw'
        rw [Real.log_pow, Real.log_pow] at hh
        push_cast at hh
        linarith
      · rw [if_neg ht]
        have he : n.factorization p ≤ 2 := by
          by_contra! hh
          exact ht (hT p hp (by omega))
        have he' : (n.factorization p:ℝ) ≤ 2 := by exact_mod_cast he
        linarith [mul_le_mul_of_nonneg_right he' hl]
  have htSub : T ⊆ Finset.Icc 1 (Nat.sqrt (2*P)) := by
    intro p hp
    obtain ⟨hpm, hpp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpm).one_lt.le, Nat.le_sqrt'.mpr hpp⟩
  have htCard : (T.card:ℝ) ≤ √B := by
    have hc := Finset.card_le_card htSub
    rw [Nat.card_Icc] at hc
    have hc' : T.card ≤ Nat.sqrt (2*P) := by omega
    have hc2 : T.card^2 ≤ 2*P := Nat.le_sqrt'.mp hc'
    apply (Real.le_sqrt (by positivity) (by linarith)).mpr
    dsimp [B]
    exact_mod_cast hc2
  have htWeight : ∑ p ∈ T, 2*Real.log B ≤ 2*√B*Real.log B := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (T.card:ℝ)*(2*Real.log B) ≤ √B*(2*Real.log B) :=
        mul_le_mul_of_nonneg_right htCard (by have := Real.log_nonneg (show 1 ≤ B by linarith); positivity)
      _ = 2*√B*Real.log B := by ring
  have hUWeight : ∑ p ∈ U, Real.log (p:ℝ) =
      Chebyshev.theta P - Chebyshev.theta (B/11) := by
    classical
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    have hfloor : Nat.floor (B/11) ≤ P := Nat.floor_le_of_le (by dsimp [B]; linarith)
    have hsmall : Nat.primesLE (Nat.floor (B/11)) ⊆ Nat.primesLE P := by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans hfloor, hp.2⟩
    have he : U = Nat.primesLE P \ Nat.primesLE (Nat.floor (B/11)) := by
      ext p
      rw [Finset.mem_sdiff]
      change (p ∈ n.primeFactors.filter (fun p : ℕ => B/11 < (p:ℝ))) ↔ _
      rw [Finset.mem_filter, hS]
      constructor
      · rintro ⟨hp, hh⟩
        refine ⟨hp, ?_⟩
        rw [Nat.mem_primesLE]
        exact fun h => not_le_of_gt hh ((Nat.le_floor_iff (by positivity : 0 ≤ B/11)).mp h.1)
      · rintro ⟨hp, hh⟩
        refine ⟨hp, ?_⟩
        by_contra! h
        exact hh (Nat.mem_primesLE.mpr
          ⟨(Nat.le_floor_iff (by positivity : 0 ≤ B/11)).mpr h, (Nat.mem_primesLE.mp hp).2⟩)
    rw [he, Finset.sum_sdiff_eq_sub hsmall, Nat.floor_natCast]
  have hradLog : Real.log ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) = Chebyshev.theta P := by
    rw [hS, ← primorial_eq_prod_primesLE, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hposR : 0 < ∏ p ∈ n.primeFactors, p := by
    exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hsum := Finset.sum_le_sum hweight
  rw [Finset.sum_sub_distrib, ←prime_log_sum, ←Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have hTf : n.primeFactors.filter (fun p => p ∈ T) = T := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_of_mem_filter p h, h⟩⟩
  have hUf : n.primeFactors.filter (fun p => p ∈ U) = U := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_of_mem_filter p h, h⟩⟩
  rw [←Finset.sum_filter, hTf, ←Finset.sum_filter, hUf, hUWeight] at hsum
  have hθ : ∑ p ∈ n.primeFactors, Real.log (p:ℝ) = Chebyshev.theta P := by
    rw [hS, Chebyshev.theta_eq_sum_primesLE_log]
  rw [hθ] at hsum
  have hm := hK P hcut hPP.two_le
  change 2*√B*Real.log B < _ at hm
  have hFinal : Real.log (n:ℝ) < Real.log (((∏ p ∈ n.primeFactors, p : ℕ):ℝ)^2) := by
    rw [Real.log_pow, hradLog]
    norm_num
    linarith only [hsum, htWeight, hm]
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hn.1 : 0 < (n:ℝ))
    (by positivity)).mp hFinal

private theorem radical_factor {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p) * (∏ p ∈ n.primeFactors, p^(n.factorization p-1)) = n := by
  rw [← Finset.prod_mul_distrib]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  conv_lhs => congr; rw [←pow_one p]
  rw [←pow_add]
  congr 1
  omega

private theorem radical_lower {n P Q : ℕ} (hn : Highly n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ p ∈ n.primeFactors, p ≤ P)
    (hQb : Q ≤ 2*P) (hbig : 11^3 < P) :
    Q ≤ n / (∏ p ∈ n.primeFactors, p) := by
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have hPP := Nat.prime_of_mem_primeFactors hP
  have hPd := Nat.dvd_of_mem_primeFactors hP
  have hs := primeSupport hn hP hmax
  have h2 : 2 ∈ n.primeFactors := by
    rw [hs, Nat.mem_primesLE]
    exact ⟨by omega, hp2⟩
  have h3 : 3 ∈ n.primeFactors := by
    rw [hs, Nat.mem_primesLE]
    exact ⟨by omega, hp3⟩
  have h2e : 0 < n.factorization 2 :=
    hp2.factorization_pos_of_dvd hn.1.ne' (Nat.dvd_of_mem_primeFactors h2)
  have h3e : 3 ≤ n.factorization 3 := by
    by_contra! he
    have hh := replace_largest hn hp3 hPP (by omega) hPd (k:=3) (by omega)
    omega
  have h2bound := replace_largest hn hp2 hPP (by omega) hPd
    (k:=n.factorization 2 + 1) le_rfl
  have hexp : n.factorization 2 + 1 = (n.factorization 2 - 1) + 2 := by omega
  rw [hexp, pow_add] at h2bound
  have h3bound : 9 ≤ 3^(n.factorization 3-1) :=
    Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 2 ≤ n.factorization 3-1 by omega)
  have hsub : ({2,3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h2
    · exact h3
  have hf := Finset.prod_le_prod_of_subset_of_one_le'
    (f := fun p => p^(n.factorization p - 1)) hsub (fun p hp _ =>
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
  rw [Finset.prod_pair (by decide : (2:ℕ) ≠ 3)] at hf
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hdiv : n / (∏ p ∈ n.primeFactors, p) =
      ∏ p ∈ n.primeFactors, p^(n.factorization p - 1) := by
    nth_rw 1 [← radical_factor hn.1.ne']
    exact Nat.mul_div_cancel_left _ hpos
  rw [hdiv]
  apply le_trans hQb
  apply le_trans _ hf
  have ht : 2*P ≤ 2^(n.factorization 2-1)*8 := by omega
  exact ht.trans ((Nat.mul_le_mul_left _ (show 8 ≤ 9 by decide)).trans
    (Nat.mul_le_mul_left _ h3bound))

private theorem bounded_if_P_bounded {n P Q K : ℕ} (hn : Highly n)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ P)
    (hQ : Q.Prime) (hPQ : P < Q) (hQb : Q ≤ 2*P) (hPK : P ≤ K) (hK : 1 ≤ K) :
    n ≤ ((2*K)^2)^K := by
  have hQn : ¬ Q ∣ n := by
    intro hd
    have := hmax Q (Nat.mem_primeFactors.mpr ⟨hQ, hd, hn.1.ne'⟩)
    omega
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) : p^(n.factorization p) ≤ (2*K)^2 := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpow := power_exchange hn hpp hQ (ne_of_lt ((hmax p hp).trans_lt hPQ)) hQn
    exact (term_growth hpp hpow).trans (Nat.pow_le_pow_left (by omega) 2)
  have hsub : n.primeFactors ⊆ Finset.Icc 1 K := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le, (hmax p hp).trans hPK⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.1.ne']
  exact (Finset.prod_le_pow_card _ _ _ hterm).trans
    (Nat.pow_le_pow_right (by positivity) (by omega))

private def Good (m : ℕ) : Prop :=
  ¬ Squarefree m ∧ ¬ IsPrimePow m ∧
  max (sInf {p : ℕ | p.Prime ∧ p ∣ m ∧ p ≠ m.minFac})
    (sInf {p : ℕ | p.Prime ∧ ¬ p ∣ m}) ≤ m / ∏ p ∈ m.primeFactors, p ∧
  m / ∏ p ∈ m.primeFactors, p < ∏ p ∈ m.primeFactors, p

private theorem large_good {n P Q K : ℕ} (hn : Highly n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ p ∈ n.primeFactors, p ≤ P)
    (hQ : Q.Prime) (hPQ : P < Q) (hQb : Q ≤ 2*P)
    (hcut : K ≤ P) (hbig : 11^3 < P)
    (hK : ∀ P : ℕ, K ≤ P → 2 ≤ P →
      2*√(2*(P:ℝ))*Real.log (2*P) <
        Chebyshev.theta P - Chebyshev.theta (2*(P:ℝ)/11)) :
    Good n := by
  have hPP := Nat.prime_of_mem_primeFactors hP
  have hs := primeSupport hn hP hmax
  have hp2 : Nat.Prime 2 := by decide
  have hp3 : Nat.Prime 3 := by decide
  have h2 : 2 ∈ n.primeFactors := by rw [hs, Nat.mem_primesLE]; exact ⟨by omega, hp2⟩
  have h3 : 3 ∈ n.primeFactors := by rw [hs, Nat.mem_primesLE]; exact ⟨by omega, hp3⟩
  have h3d := Nat.dvd_of_mem_primeFactors h3
  have h2d := Nat.dvd_of_mem_primeFactors h2
  have hQn : ¬ Q ∣ n := by
    intro hd
    have := hmax Q (Nat.mem_primeFactors.mpr ⟨hQ, hd, hn.1.ne'⟩)
    omega
  have hradL := radical_lower hn hP hmax (Q:=Q) hQb hbig
  have hradU := radical_upper hn hP hmax hQ hPQ hQb hcut hbig hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsq
    have h3e := Nat.factorization_eq_one_of_squarefree hsq hp3 h3d
    have hh := replace_largest hn hp3 hPP (by omega) (Nat.dvd_of_mem_primeFactors hP)
      (k:=2) (by omega)
    omega
  · have hn2 : 2 ≤ n := Nat.le_of_dvd hn.1 h2d
    apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hn2).mpr
    exact ⟨2, h2, 3, h3, by decide⟩
  · apply max_le
    · have hm := Nat.minFac_le_of_dvd hp2.two_le h2d
      have h31 : 3 ≠ n.minFac := by omega
      exact (Nat.sInf_le (show 3 ∈ {p : ℕ | p.Prime ∧ p ∣ n ∧ p ≠ n.minFac} from
        ⟨hp3, h3d, h31⟩)).trans ((show 3 ≤ Q by omega).trans hradL)
    · exact (Nat.sInf_le (show Q ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ n} from
        ⟨hQ, hQn⟩)).trans hradL
  · let R := ∏ p ∈ n.primeFactors, p
    change n / R < R
    by_contra! hh
    have h := Nat.mul_le_mul_right R hh
    have h' := Nat.div_mul_le_self n R
    rw [pow_two] at hradU
    exact (not_le_of_gt hradU) (h.trans h')

private theorem finite_exception : {n : ℕ | Highly n ∧ ¬ Good n}.Finite := by
  obtain ⟨K, hK⟩ := theta_margin
  let K' := max K 1332
  let L := ((2*K')^2)^K'
  apply (Set.finite_le_nat L).subset
  intro n hn
  obtain ⟨hn, hbad⟩ := Set.mem_ofPred_eq.mp hn
  change n ≤ L
  by_cases hn1 : n ≤ 1
  · exact hn1.trans (Nat.one_le_pow _ _ (by dsimp [K']; positivity))
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image n.primeFactors id
    (Nat.nonempty_primeFactors.mpr (by omega))
  have hmax' : ∀ p ∈ n.primeFactors, p ≤ P := hmax
  have hpp := Nat.prime_of_mem_primeFactors hP
  obtain ⟨Q, hQ, hPQ, hQb⟩ := Nat.exists_prime_lt_and_le_two_mul P hpp.ne_zero
  have hPK : P ≤ K' := by
    by_contra! hh
    have hup : 1332 ≤ K' := le_max_right _ _
    have hlo : K ≤ K' := le_max_left _ _
    exact hbad (large_good hn hP hmax' hQ hPQ hQb (hlo.trans hh.le) (by omega) hK)
  exact bounded_if_P_bounded hn hmax' hQ hPQ hQb hPK ((by decide : 1 ≤ 1332).trans (le_max_right _ _))

end A367708

theorem OMA.solution : type_of% @OMA.S_oeis_a367708.main := by
  exact A367708.finite_exception
