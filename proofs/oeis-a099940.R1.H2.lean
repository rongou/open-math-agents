import OMAReductions.R_oeis_a099940_R1
-- Derived from the merged proof of oeis-a099940.
-- The declarations below are copied from that proof. Its statement gives
-- phi(n) * n divides n times the sum, so phi(n) divides the sum.

/-!
# Integrality of OEIS A099940

A formalization of the known Leudesdorf consequence recorded in OEIS A099940.
The prime factors of n are handled using coprime odd-power sums, Faulhaber's
formula, von Staudt-Clausen and Euler's theorem. The other prime factors of
phi(n) are handled by explicit totatives and finite-product divisibility.

Statement formalization: @LAPRAI, PR32424. The OEIS question is due to Leroy
Quet; Benoit Cloitre identified the classical consequence in2004. Full source
credits and historical references are supplied in the PR description.
-/

namespace TotativeIntegrality

open Finset

abbrev PInt (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  Rat.padicValuation p x  ≤  1

variable {p : ℕ} [Fact p.Prime]

def pint_int (z : ℤ) : PInt p (z : ℚ) :=
  Int.padicValuation_le_one p z

def pint_mul {x y : ℚ} (hx : PInt p x) (hy : PInt p y) : PInt p (x*y) :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

def pint_inv_nat {q : ℕ} (hq : ¬p ∣ q) : PInt p (q : ℚ)⁻¹ := by
  have hq0 : q ≠ 0 := by tauto
  apply Rat.padicValuation_le_one_iff.mpr
  simpa only [Rat.inv_natCast_den,if_neg hq0] using hq

def pint_prime_quotient {q : ℕ} (hq : q.Prime) : PInt p ((p : ℚ)/q) := by
  by_cases he : p=q
  · aesop
  · have hn : ¬p ∣ q := by
      intro hd
      exact he ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hq).mp hd)
    simpa only [Int.cast_natCast,div_eq_mul_inv] using
      pint_mul (pint_int p) (pint_inv_nat hn)

def pint_prime_mul_bernoulli (k : ℕ) :
    PInt p ((p : ℚ)*bernoulli (2*k)) := by
  let Q := (range (2*k+2)).filter (fun q=>q.Prime ∧ (q-1) ∣ 2*k)
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
  change (z : ℚ)=bernoulli (2*k)+∑ q∈Q, (1 : ℚ)/q at hz
  have hs : PInt p (∑ q∈Q, (p : ℚ)/q) := by
    apply (Rat.padicValuation p).map_sum_le
    intro q hq
    exact pint_prime_quotient (mem_filter.mp hq).2.1
  have he : bernoulli (2*k)=(z : ℚ)-∑ q∈Q, (1 : ℚ)/q := by linarith
  rw [he,mul_sub]
  apply (Rat.padicValuation p).map_sub_le
  · exact pint_mul (pint_int p) (pint_int z)
  · simpa only [PInt,Finset.mul_sum,mul_one_div] using hs

def pint_nat_mul_bernoulli {m : ℕ} (hm : p ∣ m) (k : ℕ) :
    PInt p ((m : ℚ)*bernoulli (2*k)) := by
  obtain ⟨d,rfl⟩ := hm
  have h := pint_mul (pint_int d) (pint_prime_mul_bernoulli (p:=p) k)
  simpa only [PInt,Int.cast_natCast,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using h

def pint_div_nat_of_dvd {a b : ℕ} (hb : b ≠ 0)
    (h : p ^ b.factorization p  ∣  a) : PInt p ((a : ℚ)/b) := by
  obtain ⟨c,hc⟩ := h
  have he : b = p ^ b.factorization p * ordCompl[p] b :=
    (Nat.ordProj_mul_ordCompl_eq_self b p).symm
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hmul : (a : ℚ)/(b : ℚ) = (c : ℚ)/((ordCompl[p] b : ℕ) : ℚ) := by
    have haQ : (a : ℚ)=(p : ℚ)^b.factorization p*c := by exact_mod_cast hc
    have hbQ : (b : ℚ)=(p : ℚ)^b.factorization p*((ordCompl[p] b : ℕ) : ℚ) := by exact_mod_cast he
    rw [haQ,hbQ,mul_div_mul_left _ _ (pow_ne_zero _ hp0)]
  rw [hmul,div_eq_mul_inv]
  exact pint_mul (by simpa only [Int.cast_natCast] using pint_int (p:=p) c)
    (pint_inv_nat (Nat.not_dvd_ordCompl (Fact.out : p.Prime) hb))

def add_two_le_two_pow {k : ℕ} (hk : 2 ≤ k) : k+2 ≤ 2^k := by
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

def factorization_le_sub_two {b : ℕ} (hb : 3 ≤ b) : b.factorization p  ≤  b-2 := by
  by_cases hv : b.factorization p ≤ 1
  · omega
  have he := add_two_le_two_pow (by omega : 2 ≤ b.factorization p)
  have hp := Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (b.factorization p)
  have hd : p ^ b.factorization p ≤ b :=
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b p)
  omega

def pint_pow_div {n b : ℕ} (hn : p ∣ n) (hb : 3 ≤ b) :
    PInt p ((n : ℚ)^(b-2)/b) := by
  have h1 : p ^ b.factorization p  ∣  p^(b-2) :=
    pow_dvd_pow p (factorization_le_sub_two (p:=p) hb)
  have h2 : p^(b-2) ∣ n^(b-2) := pow_dvd_pow_of_dvd hn _
  simpa only [Nat.cast_pow] using pint_div_nat_of_dvd (p:=p) (by omega) (h1.trans h2)

def pint_two_pow_div {n b : ℕ} (hn : p ∣ n) (hb : 2 ≤ b) :
    PInt p (2*(n : ℚ)^(b-2)/b) := by
  by_cases he : b=2
  · aesop
  · have hp := pint_pow_div hn (by omega : 3 ≤ b)
    simpa only [Int.cast_ofNat,mul_div_assoc] using pint_mul (pint_int 2) hp


end TotativeIntegrality


namespace TotativePowerSums

open Finset

def prime_prod_dvd_iff {s : Finset ℕ} (hs : ∀q∈s, q.Prime) (x : ℕ) :
    (∏q∈s,q) ∣ x ↔ ∀q∈s,q ∣ x := by
  constructor
  · intro h q hq
    exact (dvd_prod_of_mem id hq).trans h
  · intro h
    apply Finset.prod_dvd_of_isRelPrime
    · intro a ha b hb hab
      apply Nat.coprime_iff_isRelPrime.mp
      apply (hs a ha).coprime_iff_not_dvd.mpr
      intro hd
      exact hab ((Nat.prime_dvd_prime_iff_eq (hs a ha) (hs b hb)).mp hd)
    · exact h

def prod_dvd_indicator {s : Finset ℕ} (hs : ∀q∈s,q.Prime) (x : ℕ) :
    (∏q∈s, if q ∣ x then (1:ℚ) else 0) =
      if (∏q∈s,q) ∣ x then 1 else 0 := by
  by_cases h : (∏q∈s,q) ∣ x
  · rw [if_pos h]
    apply prod_eq_one
    intro q hq
    exact if_pos ((prime_prod_dvd_iff hs x).mp h q hq)
  · rw [if_neg h]
    have hn : ¬∀q∈s,q ∣ x := fun hh => h ((prime_prod_dvd_iff hs x).mpr hh)
    push Not at hn
    obtain ⟨q,hq,hqx⟩ := hn
    exact prod_eq_zero hq (if_neg hqx)

def coprime_indicator {n : ℕ} (hn : n ≠ 0) (x : ℕ) :
    (if x.Coprime n then (1:ℚ) else 0) =
      ∏q∈n.primeFactors,(1-(if q ∣ x then (1:ℚ) else 0)) := by
  by_cases hc : x.Coprime n
  · rw [if_pos hc]
    symm
    apply prod_eq_one
    intro q hq
    have hqx : ¬q ∣ x := by
      intro hd
      exact (Nat.not_coprime_of_dvd_of_dvd
        (Nat.prime_of_mem_primeFactors hq).one_lt hd (Nat.dvd_of_mem_primeFactors hq)) hc
    simp [hqx]
  · rw [if_neg hc]
    symm
    obtain ⟨q,hq,hqx,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    apply prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn⟩)
    simp [hqx]

def coprime_indicator_expansion {n : ℕ} (hn : n ≠ 0) (x : ℕ) :
    (if x.Coprime n then (1:ℚ) else 0) =
      ∑t∈n.primeFactors.powerset, (-1:ℚ)^t.card *
        (if (∏q∈t,q) ∣ x then 1 else 0) := by
  rw [coprime_indicator hn x,Finset.prod_sub]
  simp only [prod_const_one,mul_one]
  apply sum_congr rfl
  intro t ht
  rw [prod_dvd_indicator (fun q hq =>
    Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hq))]

def coprime_sum_expansion {n : ℕ} (hn : n ≠ 0) (f : ℕ→ℚ) :
    (∑x∈range n with x.Coprime n,f x) =
      ∑t∈n.primeFactors.powerset, (-1:ℚ)^t.card *
        ∑x∈range n with (∏q∈t,q) ∣ x,f x := by
  calc
    _ = ∑x∈range n,f x*(if x.Coprime n then (1:ℚ) else 0) := by simp [sum_filter, mul_one, mul_zero]
    _ = ∑x∈range n,f x*(∑t∈n.primeFactors.powerset,(-1:ℚ)^t.card *
        (if (∏q∈t,q) ∣ x then 1 else 0)) := by
      apply sum_congr rfl
      intro x hx
      rw [coprime_indicator_expansion hn x]
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      rw [sum_filter]
      grind

def sum_dvd_range {n d : ℕ} (hd : d ∣ n) (hd0 : 0 < d) (f : ℕ→ℚ) :
    (∑x∈range n with d ∣ x,f x) = ∑k∈range (n/d),f (d*k) := by
  apply sum_bij (fun x _=>x/d)
  · intro x hx
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hd0,Nat.div_mul_cancel hd]
    exact mem_range.mp (mem_filter.mp hx).1
  · aesop
  · intro k hk
    have hlt : d*k < n := by
      calc d*k  <  d*(n/d) := Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) hd0
           _ = n := Nat.mul_div_cancel' hd
    refine ⟨d*k,mem_filter.mpr ⟨mem_range.mpr hlt,dvd_mul_right d k⟩,?_⟩
    exact Nat.mul_div_right k hd0
  · intro x hx
    exact congrArg f (Nat.mul_div_cancel' (mem_filter.mp hx).2).symm

def sum_dvd_range_pow {n d : ℕ} (hd : d ∣ n) (hd0 : 0 < d) (r : ℕ) :
    (∑x∈range n with d ∣ x,(x:ℚ)^r) =
      (d:ℚ)^r * ∑k∈range (n/d),(k:ℚ)^r := by
  rw [sum_dvd_range hd hd0, mul_sum]
  simp only [Nat.cast_mul,mul_pow]

def scaled_power_identity {n d r i : ℕ} (hd : d ∣ n) (hd0 : 0 < d) (hi : i ≤ r) :
    (d:ℚ)^r * ((n/d:ℕ):ℚ)^(r+1-i) =
      (n:ℚ)^(r+1-i) * ((d:ℚ)^i/d) := by
  have hdQ : (d:ℚ) ≠ 0 := by positivity
  have he : r+1=i+(r+1-i) := by omega
  have hp : (d:ℚ)^r*d=(d:ℚ)^i*(d:ℚ)^(r+1-i) := by
    rw [←pow_succ,←pow_add]
    grind
  rw [Nat.cast_div_charZero hd]
  apply (mul_right_cancel₀ hdQ)
  calc
    (d:ℚ)^r*((n:ℚ)/d)^(r+1-i)*d =
        ((d:ℚ)^r*d)*((n:ℚ)/d)^(r+1-i) := by ring
    _ = (d:ℚ)^i*((d:ℚ)*((n:ℚ)/d))^(r+1-i) := by
      rw [hp,mul_pow]
      ring
    _ = (d:ℚ)^i*(n:ℚ)^(r+1-i) := by grind
    _ = ((n:ℚ)^(r+1-i)*((d:ℚ)^i/d))*d := by field_simp

def bernoulliFactor (s : Finset ℕ) (i : ℕ) : ℚ :=
  ∏q∈s,(1-(q:ℚ)^i/q)

def bernoulliFactor_expansion (s : Finset ℕ) (i : ℕ) :
    bernoulliFactor s i = ∑t∈s.powerset,(-1:ℚ)^t.card *
      (((∏q∈t,q:ℕ):ℚ)^i/((∏q∈t,q:ℕ):ℚ)) := by
  rw [bernoulliFactor,Finset.prod_sub]
  simp only [prod_const_one,mul_one,prod_div_distrib,prod_pow,Nat.cast_prod]

def coprime_power_faulhaber {n : ℕ} (hn : n ≠ 0) (r : ℕ) :
    (∑x∈range n with x.Coprime n,(x:ℚ)^r) =
      ∑i∈range (r+1), bernoulli i * ((r+1).choose i) *
        (n:ℚ)^(r+1-i)/(r+1) * bernoulliFactor n.primeFactors i := by
  rw [coprime_sum_expansion hn]
  calc
    _ = ∑t∈n.primeFactors.powerset,∑i∈range (r+1),(-1:ℚ)^t.card *
        (bernoulli i * ((r+1).choose i) *
          (n:ℚ)^(r+1-i)/(r+1) *
          (((∏q∈t,q:ℕ):ℚ)^i/((∏q∈t,q:ℕ):ℚ))) := by
      apply sum_congr rfl
      intro t ht
      have hs : t⊆n.primeFactors := mem_powerset.mp ht
      have hd : (∏q∈t,q) ∣ n :=
        (prod_dvd_prod_of_subset t n.primeFactors id hs).trans (Nat.prod_primeFactors_dvd n)
      have hd0 : 0 < (∏q∈t,q) := prod_pos (fun q hq=>
        (Nat.prime_of_mem_primeFactors (hs hq)).pos)
      rw [sum_dvd_range_pow hd hd0, sum_range_pow,mul_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      have he := scaled_power_identity hd hd0 (by simpa only [mem_range,Nat.lt_succ_iff] using hi)
      calc
        _ = (-1:ℚ)^t.card * (bernoulli i * ((r+1).choose i) *
          (((∏q∈t,q:ℕ):ℚ)^r * ((n/(∏q∈t,q):ℕ):ℚ)^(r+1-i))/(r+1)) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [bernoulliFactor_expansion,mul_sum]
      ring

def integralFactor (n i : ℕ) : ℤ :=
  ∏q∈n.primeFactors,-(q:ℤ)*(∑k∈range (i-1),(q:ℤ)^k)

def bernoulliFactor_zero {n : ℕ} (hn : n ≠ 0) :
    bernoulliFactor n.primeFactors 0=(n.totient:ℚ)/n := by
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [bernoulliFactor,Nat.totient_eq_mul_prod_factors]
  simp only [pow_zero,one_div]
  field_simp

def local_factor_identity {q i : ℕ} (hq : q ≠ 0) (hi : 1  ≤  i) :
    (1-(q:ℚ)^i/q) = (1-1/(q:ℚ)) *
      ((-(q:ℤ)*(∑k∈range (i-1),(q:ℤ)^k):ℤ):ℚ) := by
  have hqQ : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have he : i-1+1=i := by omega
  have hp : (q:ℚ)^i=(q:ℚ)^(i-1)*q := by rw [←pow_succ,he]
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
  rw [hp,mul_div_cancel_right₀ _ hqQ,←geom_sum_mul_neg (q:ℚ) (i-1)]
  field_simp
  ring

def bernoulliFactor_positive {n i : ℕ} (hn : n ≠ 0) (hi : 1  ≤  i) :
    bernoulliFactor n.primeFactors i = (n.totient:ℚ)/n * (integralFactor n i:ℚ) := by
  rw [←bernoulliFactor_zero hn]
  simp only [integralFactor,bernoulliFactor,pow_zero,
    Int.cast_prod,Int.cast_mul,Int.cast_neg,Int.cast_sum,Int.cast_pow,Int.cast_natCast,
    ←prod_mul_distrib]
  apply prod_congr rfl
  intro q hq
  simpa only [one_div,Int.cast_mul,Int.cast_neg,Int.cast_sum,Int.cast_pow,Int.cast_natCast]
    using local_factor_identity (Nat.prime_of_mem_primeFactors hq).ne_zero hi

def prime_dvd_integralFactor {p n i : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    (p:ℤ) ∣ integralFactor n i := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  apply dvd_trans _ (dvd_prod_of_mem (fun q:ℕ=>-(q:ℤ)*(∑k∈range (i-1),(q:ℤ)^k)) hmem)
  simpa only [neg_mul] using (dvd_neg.mpr (dvd_mul_right (p:ℤ) (∑k∈range (i-1),(p:ℤ)^k)))

def integralFactor_one {n : ℕ} (hn : 1 < n) : integralFactor n 1=0 := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  obtain ⟨q,hq⟩ := hne
  unfold integralFactor
  apply prod_eq_zero hq
  ring


end TotativePowerSums

namespace TotativeIntegrality

open Finset TotativePowerSums

variable {p : ℕ} [Fact p.Prime]

def pint_integer_mul_bernoulli {z : ℤ} (hz : (p:ℤ) ∣ z) (k : ℕ) :
    PInt p ((z:ℚ)*bernoulli (2*k)) := by
  obtain ⟨d,rfl⟩ := hz
  have h := pint_mul (pint_int d) (pint_prime_mul_bernoulli (p:=p) k)
  simpa only [PInt,Int.cast_natCast,Int.cast_mul,mul_assoc,mul_comm,mul_left_comm] using h

def faulhaberTerm (n r i : ℕ) : ℚ :=
  bernoulli i * ((r+1).choose i) * (n:ℚ)^(r+1-i)/(r+1) *
    bernoulliFactor n.primeFactors i

def normalized_leading {n r : ℕ} (hn : n ≠ 0) (hr : 1 ≤ r) :
    2*faulhaberTerm n r 0/((n:ℚ)*n.totient) = 2*(n:ℚ)^(r-1)/(r+1) := by
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hφQ : (n.totient:ℚ) ≠ 0 := by aesop
  have hrQ : (r+1:ℚ) ≠ 0 := by positivity
  have hp : (n:ℚ)^(r+1)=(n:ℚ)^(r-1)*(n:ℚ)^2 := by
    rw [←pow_add]
    grind
  simp only [faulhaberTerm,bernoulli_zero,Nat.choose_zero_right,Nat.cast_one,
    Nat.sub_zero,one_mul]
  rw [bernoulliFactor_zero hn,hp]
  field_simp <;> ring

def normalized_positive {n r i : ℕ} (hn : n ≠ 0) (hi : 1  ≤  i)
    (hj : 2 ≤ r+1-i) :
    2*faulhaberTerm n r i/((n:ℚ)*n.totient) =
      (2*(n:ℚ)^(r+1-i-2)/(r+1-i:ℕ)) * (r.choose i) *
        ((integralFactor n i:ℚ)*bernoulli i) := by
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have hφQ : (n.totient:ℚ) ≠ 0 := by aesop
  have hrQ : (r+1:ℚ) ≠ 0 := by positivity
  have hjQ : (r+1-i:ℕ) ≠ 0 := by omega
  have hjQ' : ((r+1-i:ℕ):ℚ) ≠ 0 := by exact_mod_cast hjQ
  have hc : (((r+1).choose i:ℕ):ℚ)/(r+1) =
      ((r.choose i:ℕ):ℚ)/(r+1-i:ℕ) := by
    apply (div_eq_div_iff hrQ hjQ').mpr
    exact_mod_cast (Nat.choose_mul_succ_eq r i).symm
  have hp : (n:ℚ)^(r+1-i)=(n:ℚ)^(r+1-i-2)*(n:ℚ)^2 := by
    rw [←pow_add]
    grind
  calc
    _ = ((((r+1).choose i:ℕ):ℚ)/(r+1)) *
        (2*bernoulli i*(n:ℚ)^(r+1-i)*bernoulliFactor n.primeFactors i /
          ((n:ℚ)*n.totient)) := by unfold faulhaberTerm; ring
    _ = _ := by
      rw [hc,hp,bernoulliFactor_positive hn hi]
      grind

def odd_power_sum_integral {n r : ℕ} (hn : 1 < n) (hd : p ∣ n) (hr : Odd r) :
    PInt p (2*(∑x∈range n with x.Coprime n,(x:ℚ)^r)/((n:ℚ)*n.totient)) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨t,ht⟩ := hr
  have hr1 : 1 ≤ r := by omega
  have he : 2*(∑x∈range n with x.Coprime n,(x:ℚ)^r)/((n:ℚ)*n.totient) =
      ∑i∈range (r+1),2*faulhaberTerm n r i/((n:ℚ)*n.totient) := by
    rw [coprime_power_faulhaber hn0]
    simp only [faulhaberTerm,mul_sum,sum_div]
  rw [he]
  apply (Rat.padicValuation p).map_sum_le
  intro i hi
  have hir : i ≤ r := by grind
  by_cases hi0 : i=0
  · subst i
    rw [normalized_leading hn0 hr1]
    have he : r+1-2=r-1 := by omega
    simpa only [he,PInt,Nat.cast_add,Nat.cast_one] using pint_two_pow_div hd (by omega : 2 ≤ r+1)
  by_cases hi1 : i=1
  · subst i
    simp only [faulhaberTerm,bernoulliFactor_positive hn0 (by omega : 1 ≤ 1),
      integralFactor_one hn,Nat.cast_zero,Int.cast_zero,mul_zero,zero_div,PInt,map_zero]
    exact zero_le_one
  rcases Nat.even_or_odd i with hei | hoi
  · obtain ⟨k,hk⟩ := hei
    have hik : i=2*k := by omega
    have hj : 2 ≤ r+1-i := by omega
    rw [normalized_positive hn0 (by omega) hj]
    have hB : PInt p ((integralFactor n i:ℚ)*bernoulli i) := by
      rw [hik]
      exact pint_integer_mul_bernoulli
        (prime_dvd_integralFactor (Fact.out:p.Prime) hn0 hd) k
    apply pint_mul _ hB
    apply pint_mul (pint_two_pow_div hd hj)
    simpa only [Int.cast_natCast] using pint_int (p:=p) (r.choose i)
  · rw [faulhaberTerm,bernoulli_eq_zero_of_odd hoi (by omega)]
    simp only [zero_mul, mul_zero, zero_div, map_zero]
    exact zero_le_one


end TotativeIntegrality


namespace TotativeIntegrality

open Finset

variable {p : ℕ} [Fact p.Prime]

def primePower_dvd_of_pint {A B K : ℕ} (hB0 : B ≠ 0) (hB : p^K ∣ B)
    (h : PInt p ((A:ℚ)/B)) : p^K ∣ A := by
  let q : ℚ := (A:ℚ)/B
  have hq : ¬p ∣ q.den := Rat.padicValuation_le_one_iff.mp h
  have hB0Q : (B:ℚ) ≠ 0 := by exact_mod_cast hB0
  have hdenQ : (q.den:ℚ) ≠ 0 := by simp
  have heQ : (q.num:ℚ)*(B:ℚ)=(A:ℚ)*q.den :=
    (div_eq_div_iff hdenQ hB0Q).mp q.num_div_den
  have heZ : q.num*(B:ℤ)=(A:ℤ)*(q.den:ℤ) := by exact_mod_cast heQ
  have hdZ : (p:ℤ)^K ∣ (B:ℤ) := by exact_mod_cast hB
  have hdZ' : (p:ℤ)^K ∣ (A:ℤ)*(q.den:ℤ) :=
    heZ ▸ (dvd_mul_of_dvd_right hdZ q.num)
  have hdN : p^K ∣ A*q.den := by exact_mod_cast hdZ'
  exact (((Fact.out:p.Prime).coprime_iff_not_dvd.mpr hq).pow_left K).dvd_of_dvd_mul_right hdN

def erased_sum_mod (s : Finset ℕ) (m r : ℕ)
    (he : ∀k∈s,(k:ZMod m)^(r+1)=1) :
    ((∑k∈s,∏j∈s.erase k,j:ℕ):ZMod m) =
      ((∏j∈s,j:ℕ):ZMod m)*((∑k∈s,k^r:ℕ):ZMod m) := by
  simp only [Nat.cast_sum,Nat.cast_prod,Nat.cast_pow]
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  calc
    _ = (∏j∈s.erase k,(j:ZMod m))*(k:ZMod m)^(r+1) := by grind
    _ = ((∏j∈s.erase k,(j:ZMod m))*(k:ZMod m))*(k:ZMod m)^r := by ring
    _ = _ := by rw [prod_erase_mul s (fun j:ℕ=>(j:ZMod m)) hk]

def erased_sum_dvd (s : Finset ℕ) (m r : ℕ)
    (he : ∀k∈s,(k:ZMod m)^(r+1)=1) (hd : m ∣ 2*(∑k∈s,k^r)) :
    m ∣ 2*(∑k∈s,∏j∈s.erase k,j) := by
  have hZ : (2:ZMod m)*((∑k∈s,k^r:ℕ):ZMod m)=0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_mul,Nat.cast_ofNat,erased_sum_mod s m r he]
  calc
    _ = ((∏j∈s,j:ℕ):ZMod m)*((2:ZMod m)*((∑k∈s,k^r:ℕ):ZMod m)) := by ring
    _ = 0 := by rw [hZ,mul_zero]

def euler_even_exponent {m k : ℕ} (hm : 0 < m) (hc : k.Coprime m) :
    (k:ZMod m)^(2*m.totient-1+1)=1 := by
  have hφ : 0 < m.totient := Nat.totient_pos.mpr hm
  have he : (k:ZMod m)^m.totient=1 := by
    simpa only [Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  have hsub : 2*m.totient-1+1=2*m.totient := by omega
  rw [hsub,mul_comm 2,pow_mul,he,one_pow]

end TotativeIntegrality


namespace TotativeCounting

open Finset

def value_dvd_prod {s : Finset ℕ} {d a : ℕ} (ha : a∈s) (hd : d ∣ a) :
    d ∣ ∏j∈s,j := hd.trans (dvd_prod_of_mem id ha)

def pair_dvd_prod {s : Finset ℕ} {a b : ℕ} (ha : a∈s) (hb : b∈s) (hab : a ≠ b) :
    a*b ∣ ∏j∈s,j := by
  have hsub : ({a,b}:Finset ℕ)⊆s := by grind
  simpa [hab] using prod_dvd_prod_of_subset {a,b} s id hsub

def two_mem_divides_erased_sum {s : Finset ℕ} {d a b : ℕ}
    (ha : a∈s) (hb : b∈s) (hab : a ≠ b) (hda : d ∣ a) (hdb : d ∣ b) :
    d ∣ ∑k∈s,∏j∈s.erase k,j := by
  apply dvd_sum
  intro k hk
  by_cases hka : k=a
  · subst k
    exact value_dvd_prod (mem_erase.mpr ⟨hab.symm,hb⟩) hdb
  · exact value_dvd_prod (mem_erase.mpr ⟨(Ne.symm hka),ha⟩) hda

def three_mem_square_divides_erased_sum {s : Finset ℕ} {p a b c : ℕ}
    (ha : a∈s) (hb : b∈s) (hc : c∈s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : p ∣ a) (hpb : p ∣ b) (hpc : p ∣ c) :
    p^2 ∣ ∑k∈s,∏j∈s.erase k,j := by
  apply dvd_sum
  intro k hk
  have hpairs {x y : ℕ} (hxy : x ≠ y) (hx : x∈s.erase k) (hy : y∈s.erase k)
      (hdx : p ∣ x) (hdy : p ∣ y) : p^2 ∣ ∏j∈s.erase k,j := by
    rw [pow_two]
    exact (mul_dvd_mul hdx hdy).trans (pair_dvd_prod hx hy hxy)
  by_cases hka : k=a
  · subst k
    exact hpairs hbc (mem_erase.mpr ⟨hab.symm,hb⟩)
      (mem_erase.mpr ⟨hac.symm,hc⟩) hpb hpc
  by_cases hkb : k=b
  · subst k
    exact hpairs hac (mem_erase.mpr ⟨hab,ha⟩)
      (mem_erase.mpr ⟨hbc.symm,hc⟩) hpa hpc
  exact hpairs hab (mem_erase.mpr ⟨(Ne.symm hka),ha⟩)
    (mem_erase.mpr ⟨(Ne.symm hkb),hb⟩) hpa hpb

def three_powers_divides_erased_sum {s : Finset ℕ} {p K : ℕ}
    (hp : 1 < p) (hK : 3 ≤ K) (h1 : p∈s) (h2 : p^(K-1)∈s) (h3 : p^K∈s) :
    p^K ∣ ∑k∈s,∏j∈s.erase k,j := by
  have hl : p < p^(K-1) := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp (by omega : 1 < K-1)
  have hu : p^(K-1) < p^K := Nat.pow_lt_pow_right hp (by omega)
  have he : p*p^(K-1)=p^K := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ K)]
  apply dvd_sum
  intro k hk
  by_cases hke : k=p^K
  · subst k
    have hpair := pair_dvd_prod (mem_erase.mpr ⟨(hl.trans hu).ne,h1⟩)
      (mem_erase.mpr ⟨hu.ne,h2⟩) hl.ne
    simpa only [he] using hpair
  · exact value_dvd_prod (mem_erase.mpr ⟨(Ne.symm hke),h3⟩) dvd_rfl

def two_units_of_large_quotient {q m : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hm : 3 ≤ m) :
    ∃a b,2 ≤ a ∧ a < b ∧ b < 2*m ∧ a.Coprime (q*m) ∧ b.Coprime (q*m) := by
  have hm1 : (m-1).Coprime m :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ m)).mpr (Nat.coprime_one_left m)
  have hm2 : (m+1).Coprime m := by simp
  have hm3 : (2*m-1).Coprime m := by
    apply (Nat.coprime_sub_self_left (by omega : m ≤ 2*m-1)).mp
    grind
  have lift {a : ℕ} (ha : a.Coprime m) (hqa : ¬q ∣ a) : a.Coprime (q*m) :=
    ((hq.coprime_iff_not_dvd.mpr hqa).symm).mul_right ha
  by_cases hq1 : q ∣ m-1
  · have hq2 : ¬q ∣ m+1 := by
      intro h
      have hd := Nat.dvd_sub h hq1
      have he : m+1-(m-1)=2 := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega : 0 < 2) hd
      omega
    have hq4 : ¬q ∣ 2*m-1 := by
      intro h
      have hd := Nat.dvd_sub h (dvd_mul_of_dvd_right hq1 2)
      have he : 2*m-1-2*(m-1)=1 := by omega
      rw [he] at hd
      exact hq.not_dvd_one hd
    refine ⟨m+1,2*m-1,by omega,by omega,by omega,lift hm2 hq2,lift hm3 hq4⟩
  by_cases hq2 : q ∣ m+1
  · have hq4 : ¬q ∣ 2*m-1 := by
      intro h
      have hd := Nat.dvd_sub (dvd_mul_of_dvd_right hq2 2) h
      have he : 2*(m+1)-(2*m-1)=3 := by omega
      rw [he] at hd
      have := Nat.le_of_dvd (by omega : 0 < 3) hd
      omega
    refine ⟨m-1,2*m-1,by omega,by omega,by omega,lift hm1 hq1,lift hm3 hq4⟩
  · exact ⟨m-1,m+1,by omega,by omega,by omega,lift hm1 hq1,lift hm2 hq2⟩

def prime_dvd_prod_extract {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ→ℕ)
    (hd : p ∣ ∏q∈s,f q) : ∃q∈s,p ∣ f q := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one (by simpa using hd))
  | insert a s ha ih =>
    rw [prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with hda | hds
    · grind
    · grind

def prime_of_totient_divisor {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) (hφ : p ∣ n.totient) :
    ∃q,q.Prime ∧ q ∣ n ∧ p ∣ q-1 := by
  rw [Nat.totient_eq_div_primeFactors_mul] at hφ
  rcases hp.dvd_mul.mp hφ with hd | hd
  · exact False.elim (hn (hd.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd n))))
  · obtain ⟨q,hq,hqd⟩ := prime_dvd_prod_extract hp n.primeFactors (fun q=>q-1) hd
    exact ⟨q,Nat.prime_of_mem_primeFactors hq,Nat.dvd_of_mem_primeFactors hq,hqd⟩

def twice_prime_lt {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hd : p ∣ q-1) :
    2*p < q := by
  have hqpos : 0 < q := hq.pos
  have hq2 : q ≠ 2 := by aesop
  have hc : (2:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have htwo : 2 ∣ q-1 := even_iff_two_dvd.mp (hq.even_sub_one hq2)
  have hdp : 2*p ∣ q-1 := hc.mul_dvd_of_dvd_of_dvd htwo hd
  have hle : 2*p ≤ q-1 := Nat.le_of_dvd (by have:=hq.two_le;omega) hdp
  omega

def reducedResidues (n : ℕ) : Finset ℕ := (range n).filter (fun k=>k.Coprime n)

def mem_reducedResidues {n k : ℕ} : k∈reducedResidues n ↔ k < n ∧ k.Coprime n := by simp [reducedResidues, mem_range]

def unit_power_mem {p n K i : ℕ} (hp : p.Prime) (hn : 1 < n) (hpn : ¬p ∣ n)
    (hK : p^K ∣ n.totient) (hi : i ≤ K) : p^i∈reducedResidues n := by
  apply mem_reducedResidues.mpr
  have hφ : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hbound : p^K ≤ n.totient := Nat.le_of_dvd hφ hK
  have hpow : p^i ≤ p^K := Nat.pow_le_pow_right hp.pos hi
  exact ⟨lt_of_le_of_lt (hpow.trans hbound) (Nat.totient_lt n hn),
    (hp.coprime_iff_not_dvd.mpr hpn).pow_left i⟩

def large_quotient_square {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : 2*p < q) (hm : 3 ≤ m) (hpn : ¬p ∣ q*m) :
    p^2 ∣ ∑k∈reducedResidues (q*m),∏j∈(reducedResidues (q*m)).erase k,j := by
  have hq3 : 3 < q := by have:=hp.two_le;omega
  obtain ⟨a,b,ha2,hab,hb2m,hca,hcb⟩ := two_units_of_large_quotient hq hq3 hm
  have hcp : p.Coprime (q*m) := hp.coprime_iff_not_dvd.mpr hpn
  have hmul {c : ℕ} (hc : c < 2*m) : p*c < q*m := by nlinarith
  have hpa : p < p*a := by nlinarith [hp.pos]
  have hpab : p*a < p*b := Nat.mul_lt_mul_of_pos_left hab hp.pos
  have hpa_mem : p*a∈reducedResidues (q*m) :=
    mem_reducedResidues.mpr ⟨hmul (lt_trans hab hb2m),hcp.mul_left hca⟩
  have hpb_mem : p*b∈reducedResidues (q*m) :=
    mem_reducedResidues.mpr ⟨hmul hb2m,hcp.mul_left hcb⟩
  have hp_mem : p∈reducedResidues (q*m) :=
    mem_reducedResidues.mpr ⟨hpa.trans (hmul (lt_trans hab hb2m)),hcp⟩
  exact three_mem_square_divides_erased_sum hp_mem hpa_mem hpb_mem
    hpa.ne (hpa.trans hpab).ne hpab.ne dvd_rfl (dvd_mul_right p a) (dvd_mul_right p b)

def outside_high {p n K : ℕ} (hp : p.Prime) (hn : 1 < n) (hpn : ¬p ∣ n)
    (hK : p^K ∣ n.totient) (hK3 : 3 ≤ K) :
    p^K ∣ ∑k∈reducedResidues n,∏j∈(reducedResidues n).erase k,j := by
  apply three_powers_divides_erased_sum hp.one_lt hK3
  · simpa only [pow_one] using unit_power_mem hp hn hpn hK (by omega : 1 ≤ K)
  · exact unit_power_mem hp hn hpn hK (by omega : K-1 ≤ K)
  · exact unit_power_mem hp hn hpn hK le_rfl

def outside_two {n K : ℕ} (hn : 1 < n) (hpn : ¬2 ∣ n) (hK : 2^K ∣ n.totient) :
    2^K ∣ 2*(∑k∈reducedResidues n,∏j∈(reducedResidues n).erase k,j) := by
  by_cases h0 : K=0
  · subst K; simp
  by_cases h1 : K=1
  · subst K; simp
  have hpred : 2^(K-1)∈reducedResidues n := unit_power_mem Nat.prime_two hn hpn hK (by omega)
  have htop : 2^K∈reducedResidues n := unit_power_mem Nat.prime_two hn hpn hK le_rfl
  have hlt : 2^(K-1) < 2^K := Nat.pow_lt_pow_right (by omega) (by omega)
  have hd : 2^(K-1) ∣ ∑k∈reducedResidues n,∏j∈(reducedResidues n).erase k,j :=
    two_mem_divides_erased_sum hpred htop hlt.ne dvd_rfl (pow_dvd_pow 2 (by omega))
  have h := mul_dvd_mul (dvd_refl 2) hd
  simpa only [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ K)] using h

def prime_residue {q a : ℕ} (hq : q.Prime) (ha : 0 < a) (hlt : a < q) :
    a∈reducedResidues q :=
  mem_reducedResidues.mpr ⟨hlt,(Nat.coprime_of_lt_prime ha.ne' hlt hq).symm⟩

def prime_case_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : 2*p < q) :
    p ∣ ∑k∈reducedResidues q,∏j∈(reducedResidues q).erase k,j := by
  have hpa : p∈reducedResidues q := prime_residue hq hp.pos (by omega)
  have hpb : p*2∈reducedResidues q := prime_residue hq (by nlinarith [hp.pos]) (by nlinarith)
  exact two_mem_divides_erased_sum hpa hpb (by nlinarith [hp.pos]) dvd_rfl (dvd_mul_right p 2)

def prime_case_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : 2*p^2 < q) :
    p^2 ∣ ∑k∈reducedResidues q,∏j∈(reducedResidues q).erase k,j := by
  have hp2 := hp.two_le
  have hpa : p∈reducedResidues q := prime_residue hq hp.pos (by nlinarith)
  have hpb : p*2∈reducedResidues q := prime_residue hq (by nlinarith) (by nlinarith)
  have hpc : p*3∈reducedResidues q := prime_residue hq (by nlinarith) (by nlinarith)
  exact three_mem_square_divides_erased_sum hpa hpb hpc
    (by nlinarith) (by nlinarith) (by nlinarith) dvd_rfl (dvd_mul_right p 2) (dvd_mul_right p 3)

def twice_prime_residue {q a : ℕ} (hq : q.Prime) (ha : 0 < a) (hlt : a < q) (ho : Odd a) :
    a∈reducedResidues (2*q) := by
  apply mem_reducedResidues.mpr
  exact ⟨by nlinarith,ho.coprime_two_right.mul_right
    (Nat.coprime_of_lt_prime ha.ne' hlt hq).symm⟩

def twice_prime_case_one {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hlt : 2*p < q) :
    p ∣ ∑k∈reducedResidues (2*q),∏j∈(reducedResidues (2*q)).erase k,j := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hpa : p∈reducedResidues (2*q) := twice_prime_residue hq hp.pos (by omega) hpo
  have hpc : (p*3).Coprime (2*q) := by
    have hpC := (mem_reducedResidues.mp hpa).2
    have h3q : (3:ℕ).Coprime q := (Nat.coprime_of_lt_prime (by omega) (by have:=hp.two_le;omega) hq).symm
    exact hpC.mul_left ((by decide : (3:ℕ).Coprime 2).mul_right h3q)
  have hpb : p*3∈reducedResidues (2*q) := mem_reducedResidues.mpr ⟨by nlinarith [hp.pos],hpc⟩
  exact two_mem_divides_erased_sum hpa hpb (by nlinarith [hp.pos]) dvd_rfl (dvd_mul_right p 3)

def twice_prime_case_two {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hlt : 2*p^2 < q) :
    p^2 ∣ ∑k∈reducedResidues (2*q),∏j∈(reducedResidues (2*q)).erase k,j := by
  have hp3 : 3 ≤ p := by have:=hp.two_le;omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hpa : p∈reducedResidues (2*q) := twice_prime_residue hq hp.pos (by nlinarith) hpo
  have hpb : p*3∈reducedResidues (2*q) :=
    twice_prime_residue hq (by nlinarith) (by nlinarith) (hpo.mul (by decide : Odd 3))
  have hpc : p*5∈reducedResidues (2*q) :=
    twice_prime_residue hq (by nlinarith) (by nlinarith) (hpo.mul (by decide : Odd 5))
  exact three_mem_square_divides_erased_sum hpa hpb hpc
    (by nlinarith) (by nlinarith) (by nlinarith) dvd_rfl (dvd_mul_right p 3) (dvd_mul_right p 5)

def twice_primePower_lt {p q K : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hq2 : q ≠ 2) (hd : p^K ∣ q-1) : 2*p^K < q := by
  have hqpos : 0 < q := hq.pos
  have hc : (2:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
  have htwo : 2 ∣ q-1 := even_iff_two_dvd.mp (hq.even_sub_one hq2)
  have hdp : 2*p^K ∣ q-1 := (hc.pow_right K).mul_dvd_of_dvd_of_dvd htwo hd
  have hle : 2*p^K ≤ q-1 := Nat.le_of_dvd (by have:=hq.two_le;omega) hdp
  omega

def outside_low {p n K : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 < n)
    (hpn : ¬p ∣ n) (hK : p^K ∣ n.totient) (hK1 : 1 ≤ K) (hK2 : K ≤ 2) :
    p^K ∣ ∑k∈reducedResidues n,∏j∈(reducedResidues n).erase k,j := by
  have hφ : p ∣ n.totient := (dvd_pow_self p (by omega : K ≠ 0)).trans hK
  obtain ⟨q,hq,hqn,hpqd⟩ := prime_of_totient_divisor hp hpn hφ
  have hqp := twice_prime_lt hp hp2 hq hpqd
  have hq2 : q ≠ 2 := by aesop
  obtain ⟨m,rfl⟩ := hqn
  have hm0 : 0 < m := by grind
  by_cases hm3 : 3 ≤ m
  · exact (pow_dvd_pow p hK2).trans (large_quotient_square hp hq hqp hm3 hpn)
  have hm : m=1 ∨ m=2 := by omega
  rcases hm with rfl | rfl
  · simp only [mul_one] at *
    have hd : p^K ∣ q-1 := by simpa only [Nat.totient_prime hq] using hK
    by_cases he : K=1
    · subst K
      simpa only [pow_one] using prime_case_one hp hq hqp
    have he : K=2 := by omega
    subst K
    exact prime_case_two hp hq (twice_primePower_lt hp hp2 hq hq2 hd)
  · have hφeq : (q*2).totient=q-1 := by
      rw [Nat.totient_mul (hq.odd_of_ne_two hq2).coprime_two_right,Nat.totient_prime hq]
      norm_num
    have hd : p^K ∣ q-1 := by rwa [hφeq] at hK
    by_cases he : K=1
    · subst K
      simpa only [pow_one,mul_comm q 2] using twice_prime_case_one hp hp2 hq hqp
    have he : K=2 := by omega
    subst K
    simpa only [mul_comm q 2] using
      twice_prime_case_two hp hp2 hq (twice_primePower_lt hp hp2 hq hq2 hd)


end TotativeCounting

namespace TotativeProof

open Finset TotativeIntegrality TotativePowerSums TotativeCounting

variable {p : ℕ} [Fact p.Prime]

def inside_prime {n K : ℕ} (hn : 1 < n) (hd : p ∣ n) (hB : p^K ∣ n*n.totient) :
    p^K ∣ 2*(∑k∈reducedResidues n,∏j∈(reducedResidues n).erase k,j) := by
  have hp : p.Prime := Fact.out
  have hn0 : n ≠ 0 := by omega
  have hφ : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hB0 : n*n.totient ≠ 0 := Nat.mul_ne_zero hn0 hφ.ne'
  have hm : 0 < p^K := pow_pos hp.pos _
  have hφm : 0 < (p^K).totient := Nat.totient_pos.mpr hm
  let r := 2*(p^K).totient-1
  have hr : Odd r := ⟨(p^K).totient-1,by dsimp [r];omega⟩
  have hint : PInt p (((2*(∑k∈reducedResidues n,k^r):ℕ):ℚ)/(n*n.totient:ℕ)) := by
    simpa only [reducedResidues,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_pow] using
      odd_power_sum_integral hn hd hr
  have hS : p^K ∣ 2*(∑k∈reducedResidues n,k^r) :=
    primePower_dvd_of_pint hB0 hB hint
  apply erased_sum_dvd (reducedResidues n) (p^K) r _ hS
  intro k hk
  have hkn : k.Coprime n := (mem_reducedResidues.mp hk).2
  have hkp : k.Coprime p := Nat.Coprime.of_dvd_right hd hkn
  exact euler_even_exponent hm (hkp.pow_right K)

def solution_internal {n : ℕ} (hn : 1 < n) :
    n.totient*n ∣ 2*(∑k∈reducedResidues n,∏j∈(reducedResidues n).erase k,j) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p K hp hB
  letI : Fact p.Prime := ⟨hp⟩
  by_cases h0 : K=0
  · subst K; simp
  by_cases hpn : p ∣ n
  · exact inside_prime hn hpn (by simpa only [mul_comm] using hB)
  have hcp : (p^K).Coprime n := (hp.coprime_iff_not_dvd.mpr hpn).pow_left K
  have hK : p^K ∣ n.totient := hcp.dvd_of_dvd_mul_right hB
  by_cases hp2 : p=2
  · subst p
    exact outside_two hn hpn hK
  by_cases hK3 : 3 ≤ K
  · exact dvd_mul_of_dvd_right (outside_high hp hn hpn hK hK3) 2
  exact dvd_mul_of_dvd_right (outside_low hp hp2 hn hpn hK (by omega) (by omega)) 2

def totatives_set_eq {n : ℕ} (hn : 1 < n) :
    (Icc 1 n).filter (fun k=>k.Coprime n) = reducedResidues n := by
  ext k
  simp only [reducedResidues,mem_filter,mem_Icc,mem_range]
  constructor
  · grind
  · grind

def complete_solution : ∀n:ℕ,1 ≤ n→n.totient*n ∣
    2*(∑k∈(Icc 1 n).filter (fun k=>k.Coprime n),
      ∏j∈((Icc 1 n).filter (fun k=>k.Coprime n)).erase k,j) := by
  intro n hn
  by_cases h1 : n=1
  · aesop
  have hn2 : 1 < n := by omega
  rw [totatives_set_eq hn2]
  exact solution_internal hn2


end TotativeProof

theorem ancestor_main : type_of% @OMA.S_oeis_a099940.main := by
  intro n hn
  by_cases h1 : n=1
  · aesop
  have hn2 : 1 < n := by omega
  have hset : OMA.S_oeis_a099940.totatives n=TotativeCounting.reducedResidues n :=
    TotativeProof.totatives_set_eq hn2
  simpa only [OMA.S_oeis_a099940.a056855,hset] using TotativeProof.solution_internal hn2

theorem OMA.solution : OMA.R_oeis_a099940_R1.H2 := by
  intro n q k hn _ _ hqk
  have h := ancestor_main n (by omega)
  rw [OMA.R_oeis_a099940_R1.two_mul_a056855 n hn, mul_comm (Nat.totient n) n] at h
  exact hqk.trans (Nat.dvd_of_mul_dvd_mul_left (by omega) h)
