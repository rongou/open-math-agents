import OMAStatements.S_oeis_a370115

/-!
# The first active digit and the two-prime case of A370115

Credit: @vick33

Write P i for the zero-indexed i-th prime and W i for the product of its predecessors.
A multiple of the primorial encoding of its own arithmetic derivative has a simple prime
factor at its first nonzero digit. For a nonsquarefree candidate with just two distinct
prime factors, the smaller prime is simple and the derivative has just two nonzero digits.
The finite calculation and Bertrand's postulate force the other prime to be at least 263
and its exponent to be at least 9. H1 is the remaining explicit equation on two primes.
H2 asks for a violating digit in the case of at least three primes.
-/

namespace OMA.R_oeis_a370115_R1

open OMA.S_oeis_a370115
open Finset

theorem prime_powers_divide_derivative {n p a : ℕ} (hp : p.Prime) (ha : p ^ (a + 1) ∣ n) :
    p ^ a ∣ arithDeriv n := by
  unfold arithDeriv
  apply Finset.dvd_sum
  intro q hq
  obtain ⟨hqp, hqn, _⟩ := Nat.mem_primeFactors.mp hq
  apply dvd_mul_of_dvd_left
  rw [Nat.dvd_div_iff_mul_dvd hqn]
  by_cases e : p = q
  · simpa [← e, pow_succ, Nat.mul_comm] using ha
  · have hc := (Nat.coprime_primes hp hqp).mpr e
    rw [Nat.mul_comm]
    exact (hc.pow_left a).mul_dvd_of_dvd_of_dvd
      ((pow_dvd_pow p (show a ≤ a + 1 by omega)).trans ha) hqn

theorem derivative_positive {n : ℕ} (hn : 1 < n) : 0 < arithDeriv n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  have h1 : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have h2 : 0 < n.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hd
  exact (Nat.mul_pos h1 h2).trans_le (single_le_sum (f := fun q => n / q * n.factorization q)
    (fun _ _ => Nat.zero_le _) hmem)

/-- The first nonzero mixed-radix digit provides a prime factor of the encoding
which does not divide the encoded input. All earlier primes divide the input. -/
theorem first_digit_aux {fuel i m : ℕ} (hm : 0 < m) (hsize : m ≤ fuel) :
    ∃ j, i ≤ j ∧ Nat.nth Nat.Prime j ∣ expAux fuel i m ∧
      ¬ Nat.nth Nat.Prime j ∣ m ∧ ∀ k, i ≤ k → k < j → Nat.nth Nat.Prime k ∣ m := by
  induction fuel generalizing i m with
  | zero => omega
  | succ fuel ih =>
    let p := Nat.nth Nat.Prime i
    have hp : p.Prime := Nat.prime_nth_prime _
    by_cases hd : p ∣ m
    · have heq : m / p * p = m := Nat.div_mul_cancel hd
      have hpos := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
      have hlt := Nat.div_lt_self hm hp.one_lt
      obtain ⟨j, hj, hc, hnd, hprev⟩ := ih (i := i + 1) hpos (by omega)
      have hjp : (Nat.nth Nat.Prime j).Prime := Nat.prime_nth_prime _
      have hlt' : p < Nat.nth Nat.Prime j :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      have hnj : ¬ Nat.nth Nat.Prime j ∣ p :=
        fun h => (Nat.not_le_of_lt hlt') (Nat.le_of_dvd hp.pos h)
      refine ⟨j, by omega, dvd_mul_of_dvd_right hc _, ?_, ?_⟩
      · intro h
        rw [← heq] at h
        exact ((hjp.dvd_mul).mp h).elim hnd hnj
      · intro k hik hkj
        by_cases he : k = i
        · simpa [he] using hd
        · rw [← heq]
          exact dvd_mul_of_dvd_left (hprev k (by omega) hkj) _
    · have hmod : 0 < m % p := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
      exact ⟨i, le_rfl, dvd_mul_of_dvd_left (dvd_pow_self p (by omega : m % p ≠ 0)) _,
        hd, fun k h1 h2 => False.elim (by omega)⟩

/-- Any nontrivial divisible candidate has a simple prime factor. In particular no
powerful integer can be a counterexample. -/
theorem has_simple_prime {n : ℕ} (hn : 1 < n) (hdiv : a327859 n ∣ n) :
    ∃ j, let p := Nat.nth Nat.Prime j
      p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ ¬ p ∣ arithDeriv n ∧
        ∀ k < j, Nat.nth Nat.Prime k ∣ arithDeriv n := by
  obtain ⟨j, _, hc, hnd, hprev⟩ := first_digit_aux (i := 0) (derivative_positive hn) le_rfl
  refine ⟨j, hc.trans hdiv, ?_, hnd, fun k hk => hprev k (Nat.zero_le _) hk⟩
  intro h
  exact hnd (by simpa using prime_powers_divide_derivative (a := 1) (Nat.prime_nth_prime j) h)

/-- Telescoping reconstruction for an arbitrary sequence of mixed radices. -/
theorem reconstruct_digits (P : ℕ → ℕ) (m t : ℕ) :
    (∑ j ∈ range t, (m / (∏ l ∈ range j, P l) % P j) * (∏ l ∈ range j, P l)) +
      m / (∏ l ∈ range t, P l) * (∏ l ∈ range t, P l) = m := by
  induction t with
  | zero => simp
  | succ t ih =>
    let w := ∏ l ∈ range t, P l
    rw [sum_range_succ, prod_range_succ]
    change _ + (m / w % P t) * w + (m / (w * P t)) * (w * P t) = m
    rw [← Nat.div_div_eq_div_mul]
    have h := Nat.mod_add_div (m / w) (P t)
    calc
      _ = (∑ j ∈ range t, (m / (∏ l ∈ range j, P l) % P j) * (∏ l ∈ range j, P l)) +
            ((m / w % P t) + P t * (m / w / P t)) * w := by ring
      _ = m := by rw [h]; exact ih

theorem recover_all_digits (P : ℕ → ℕ) (hp : ∀ j, 2 ≤ P j) (m : ℕ) :
    m = ∑ j ∈ range m, (m / (∏ l ∈ range j, P l) % P j) * (∏ l ∈ range j, P l) := by
  have hpow : 2 ^ m ≤ ∏ l ∈ range m, P l := by
    simpa using (prod_le_prod' (s := range m) (f := fun _ => 2) (g := P) (fun j _ => hp j))
  have hlt := (Nat.lt_two_pow_self (n := m)).trans_le hpow
  have h := reconstruct_digits P m m
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mul, Nat.add_zero] at h
  exact h.symm

/-- The local digit power divides the output even for a truncated mixed-radix decoder. -/
theorem digit_power_aux (fuel i j m : ℕ) (hj : j < fuel) :
    (Nat.nth Nat.Prime (i+j)) ^
      ((m / (∏ l ∈ range j, Nat.nth Nat.Prime (i+l))) % Nat.nth Nat.Prime (i+j)) ∣
      expAux fuel i m := by
  induction fuel generalizing i j m with
  | zero => omega
  | succ fuel ih =>
    cases j with
    | zero => simp [expAux]
    | succ j =>
      have h := ih (i+1) j (m / Nat.nth Nat.Prime i) (by omega)
      rw [expAux]
      apply dvd_mul_of_dvd_right
      rw [prod_range_succ']
      simpa only [Nat.add_zero, Nat.add_succ, Nat.succ_add, Nat.mul_comm,
        Nat.div_div_eq_div_mul] using h

theorem digit_power_dvd (m j : ℕ) (hj : j < m) :
    (Nat.nth Nat.Prime j) ^
      ((m / (∏ l ∈ range j, Nat.nth Nat.Prime l)) % Nat.nth Nat.Prime j) ∣ primExp m := by
  simpa [primExp] using digit_power_aux m 0 j m hj

/-- When the encoding is supported at two primes, at most two digits survive in the
inverse formula. The returned coefficients are bounded by their original exponents. -/
theorem two_digits {n m i j a : ℕ} (hij : i ≠ j) (hi : i < m) (hj : j < m)
    (hn : n = Nat.nth Nat.Prime i ^ a * Nat.nth Nat.Prime j) (hd : primExp m ∣ n) :
    ∃ d e : ℕ, d ≤ a ∧ d < Nat.nth Nat.Prime i ∧ e ≤ 1 ∧
      m = d * (∏ l ∈ range i, Nat.nth Nat.Prime l) +
        e * (∏ l ∈ range j, Nat.nth Nat.Prime l) := by
  classical
  let P := Nat.nth Nat.Prime
  let W := fun k => ∏ l ∈ range k, P l
  let D := fun k => m / W k % P k
  have pp (k : ℕ) : (P k).Prime := Nat.prime_nth_prime _
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hne : P i ≠ P j := fun h => hij (hmono.injective h)
  have hn0 : n ≠ 0 := hn ▸ Nat.mul_ne_zero (pow_ne_zero _ (pp _).ne_zero) (pp _).ne_zero
  have hbound (x : ℕ) (hx : x < m) : D x ≤ n.factorization (P x) :=
    ((pp x).pow_dvd_iff_le_factorization hn0).mp ((digit_power_dvd m x hx).trans hd)
  have hval (x : ℕ) : n.factorization (P x) =
        (if i = x then a else 0) + (if j = x then 1 else 0) := by
    rw [hn, Nat.factorization_mul (pow_ne_zero _ (pp i).ne_zero) (pp j).ne_zero,
      Nat.factorization_pow, (pp i).factorization, (pp j).factorization]
    simp [Finsupp.single_apply, P, hmono.injective.eq_iff]
  have hd0 (x : ℕ) (hx : x < m) (hxi : i ≠ x) (hxj : j ≠ x) : D x = 0 := by
    have h := hbound x hx
    simp [hval x, hxi, hxj] at h
    exact h
  refine ⟨D i, D j, ?_, Nat.mod_lt _ (pp _).pos, ?_, ?_⟩
  · simpa [hval, Ne.symm hij] using hbound i hi
  · simpa [hval, hij] using hbound j hj
  · have hrec := recover_all_digits P (fun x => (pp x).two_le) m
    change m = ∑ x ∈ range m, D x * W x at hrec
    rw [hrec]
    have hsub : ({i,j} : Finset ℕ) ⊆ range m :=
      insert_subset (mem_range.mpr hi) (singleton_subset_iff.mpr (mem_range.mpr hj))
    calc
      _ = ∑ x ∈ ({i,j} : Finset ℕ), D x * W x := by
        apply (sum_subset hsub _).symm
        intro x hx hmiss
        have hxi : i ≠ x := by intro e; exact hmiss (by simp [e])
        have hxj : j ≠ x := by intro e; exact hmiss (by simp [e])
        simp [hd0 x (mem_range.mp hx) hxi hxj]
      _ = _ := by simp [hij, W, P]

theorem weight_valuation (i j : ℕ) :
    (∏ k ∈ range i, Nat.nth Nat.Prime k).factorization (Nat.nth Nat.Prime j) =
      if j < i then 1 else 0 := by
  classical
  let P := Nat.nth Nat.Prime
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [Nat.factorization_prod_apply (fun k _ => (Nat.prime_nth_prime k).ne_zero)]
  change (∑ k ∈ range i, (P k).factorization (P j)) = _
  have pp (k : ℕ) : (P k).Prime := Nat.prime_nth_prime _
  simp [(pp _).factorization, Finsupp.single_apply, hmono.injective.eq_iff]

theorem weight_positive (i : ℕ) : 0 < ∏ k ∈ range i, Nat.nth Nat.Prime k :=
  prod_pos (fun k _ => (Nat.prime_nth_prime k).pos)

theorem prime_not_dvd_own_weight (i : ℕ) :
    ¬ Nat.nth Nat.Prime i ∣ ∏ k ∈ range i, Nat.nth Nat.Prime k := by
  rw [(Nat.prime_nth_prime i).dvd_iff_one_le_factorization (weight_positive i).ne',
    weight_valuation]
  simp

theorem prime_dvd_later_weight {i j : ℕ} (h : i < j) :
    Nat.nth Nat.Prime i ∣ ∏ k ∈ range j, Nat.nth Nat.Prime k :=
  dvd_prod_of_mem _ (mem_range.mpr h)

theorem derivative_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a : ℕ) :
    arithDeriv (p^(a+1)*q) = p^a * (p+(a+1)*q) := by
  classical
  have hs : (p^(a+1)*q).primeFactors = {p,q} := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
      Nat.primeFactors_pow_succ, hp.primeFactors, hq.primeFactors]
    simp
  have hdiv : p^(a+1)*q / p = p^a*q := by
    rw [pow_succ, Nat.mul_right_comm, Nat.mul_div_cancel _ hp.pos]
  unfold arithDeriv
  rw [hs, sum_pair hne, hdiv, Nat.mul_div_cancel _ hq.pos]
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    Nat.factorization_pow, hp.factorization, hq.factorization]
  simp [hne, Ne.symm hne, pow_succ]
  ring

/-- A number of the form b*(b+2c) is odd or divisible by four. -/
theorem incompatible_two_adic {b c z : ℕ} (h : z = b*(b+2*c)) (h2 : 2 ∣ z)
    (h4 : ¬4 ∣ z) : False := by
  rcases Nat.even_or_odd b with ⟨u,hu⟩ | ⟨u,hu⟩
  · apply h4
    exact ⟨u*(u+c), by rw [h,hu]; ring⟩
  · have hodd : Odd z := by
      rw [h,hu]
      exact ⟨2*u*u + 2*u + 2*u*c + c, by ring⟩
    exact hodd.not_two_dvd_nat h2

/-- A nonsquarefree two-prime term must have its repeated prime strictly ABOVE its
simple prime, and its arithmetic derivative has an explicitly determined two-digit form. -/
theorem residual_two_primes {i j a : ℕ} (hij : i ≠ j) (ha : 1 ≤ a)
    (hdiv : a327859 ((Nat.nth Nat.Prime i)^(a+1)*Nat.nth Nat.Prime j) ∣
      (Nat.nth Nat.Prime i)^(a+1)*Nat.nth Nat.Prime j) :
    j < i ∧ ∃ d : ℕ, 0 < d ∧ d ≤ a+1 ∧ d < Nat.nth Nat.Prime i ∧
      (Nat.nth Nat.Prime i)^a * (Nat.nth Nat.Prime i + (a+1)*Nat.nth Nat.Prime j) =
        (∏ k ∈ range j, Nat.nth Nat.Prime k) + d * (∏ k ∈ range i, Nat.nth Nat.Prime k) := by
  classical
  let P := Nat.nth Nat.Prime
  let W := fun k => ∏ l ∈ range k, P l
  let p := P i
  let q := P j
  let m := p^a*(p+(a+1)*q)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hq : q.Prime := Nat.prime_nth_prime _
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) (Nat.add_pos_left hp.pos _)
  have hmono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : p ≠ q := fun h => hij (hmono.injective h)
  have had : arithDeriv (p^(a+1)*q) = m := derivative_two_primes hp hq hpq a
  have henc : primExp m ∣ p^(a+1)*q := had ▸ hdiv
  have hp1 := Nat.one_le_pow a p hp.pos
  have hq1 : q ≤ (a+1)*q := Nat.le_mul_of_pos_left q (by omega)
  have hi : i < m := by
    have hi' : i+2 ≤ p := Nat.add_two_le_nth_prime i
    dsimp [m]; nlinarith
  have hj : j < m := by
    have hj' : j+2 ≤ q := Nat.add_two_le_nth_prime j
    dsimp [m]; nlinarith
  obtain ⟨d,e,hda,hdp,he1,hs⟩ := two_digits hij hi hj (a := a+1) rfl henc
  change m = d*W i + e*W j at hs
  have hpm : p ∣ m := (dvd_pow_self p (by omega : a ≠ 0)).mul_right _
  have hqm : ¬q ∣ m := by
    intro hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)).symm
    · have := (Nat.dvd_add_iff_left (dvd_mul_left q (a+1))).mpr h
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp this).symm
  have qpart : ∀ hji : j < i, e = 1 := by
    intro hji
    by_contra h
    have he : e = 0 := by omega
    apply hqm
    rw [hs, he, zero_mul, add_zero]
    exact (prime_dvd_later_weight hji).mul_left _
  by_cases hji : j < i
  · have he := qpart hji
    have hpos : 0 < d := by
      by_contra! hd
      have hdz : d = 0 := by omega
      have heq : m = W j := by simpa [hdz, he] using hs
      have hWp : ¬p ∣ W j := by
        rw [hp.dvd_iff_one_le_factorization (weight_positive j).ne', weight_valuation]
        simp [show ¬i < j by omega]
      exact hWp (heq ▸ hpm)
    exact ⟨hji,d,hpos,hda,hdp,by simpa [he, Nat.add_comm] using hs⟩
  · have hij' : i < j := by omega
    have hd0 : d = 0 := by
      have hW := (prime_dvd_later_weight hij').mul_left e
      have := (Nat.dvd_add_iff_left hW).mpr (hs ▸ hpm)
      have hdp' : p ∣ d := (hp.dvd_mul.mp this).resolve_right (prime_not_dvd_own_weight i)
      exact Nat.eq_zero_of_dvd_of_lt hdp' hdp
    have he : e = 1 := by
      by_contra h
      have : e = 0 := by omega
      simp [hd0, this] at hs
      omega
    have heq : m = W j := by simpa [hd0, he] using hs
    have hpow : p^a ∣ W j := heq ▸ dvd_mul_right (p^a) (p+(a+1)*q)
    have hfactor := (hp.pow_dvd_iff_le_factorization (weight_positive j).ne').mp hpow
    rw [weight_valuation, if_pos hij'] at hfactor
    have har : a = 1 := by omega
    have h2val : (W j).factorization 2 = 1 := by
      have hz := weight_valuation j 0
      simpa [Nat.nth_prime_zero_eq_two, show 0 < j by omega, W, P] using hz
    have h2 : 2 ∣ W j := (Nat.prime_two.dvd_iff_one_le_factorization (weight_positive j).ne').mpr
      (by change 1 ≤ (W j).factorization 2; rw [h2val])
    have h4 : ¬4 ∣ W j := by
      intro hd
      have hge : 2 ≤ (W j).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) (weight_positive j).ne').mp hd
      rw [h2val] at hge
      omega
    exact False.elim (incompatible_two_adic (b:=p) (c:=q) (z:=W j)
      (by simpa [m,har] using heq.symm) h2 h4)

private noncomputable abbrev P (i : ℕ) := Nat.nth Nat.Prime i
private noncomputable abbrev W (i : ℕ) := ∏ l ∈ range i, P l

private theorem prime_mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem weight_mono : StrictMono W := by
  apply strictMono_nat_of_lt_succ
  intro i
  change W i < ∏ l ∈ range (i+1), P l
  rw [prod_range_succ]
  simpa using Nat.mul_lt_mul_of_pos_left (Nat.prime_nth_prime i).one_lt (weight_positive i)

theorem residual_exponent_bound {i j a d : ℕ} (hji : j < i) (hd : d < P i)
    (heq : P i^a * (P i+(a+1)*P j) = W j + d*W i) : a < i := by
  have hW : W i ≤ P i ^ i := by
    simpa using (prod_le_prod' (s := range i) (f := P) (g := fun _ => P i)
      (fun l hl => prime_mono.monotone (Nat.le_of_lt (mem_range.mp hl))))
  have hlt : P i ^ (a+1) < P i ^ (i+1) := calc
    P i ^ (a+1) ≤ P i^a * (P i+(a+1)*P j) := by
      rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    _ = W j + d * W i := heq
    _ < W i + d * W i := Nat.add_lt_add_right (weight_mono hji) _
    _ = (d+1)*W i := by ring
    _ ≤ P i * P i ^ i := Nat.mul_le_mul (by omega) hW
    _ = _ := by rw [pow_succ, Nat.mul_comm]
  have := (Nat.pow_lt_pow_iff_right (Nat.prime_nth_prime i).one_lt).mp hlt
  omega

private def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263]
private def smallWeights : List ℕ := [1,2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130,7420738134810,304250263527210,13082761331670030,614889782588491410,32589158477190044730,1922760350154212639070,117288381359406970983270,7858321551080267055879090,557940830126698960967415390,40729680599249024150621323470,3217644767340672907899084554130,267064515689275851355624017992790,23768741896345550770650537601358310,2305567963945518424753102147331756070,232862364358497360900063316880507363070,23984823528925228172706521638692258396210,2566376117594999414479597815340071648394470,279734996817854936178276161872067809674997230,31610054640417607788145206291543662493274686990,4014476939333036189094441199026045136645885247730,525896479052627740771371797072411912900610967452630,72047817630210000485677936198920432067383702541010310,10014646650599190067509233131649940057366334653200433090,1492182350939279320058875736615841068547583863326864530410,225319534991831177328890236228992001350685163362356544091910,35375166993717494840635767087951744212057570647889977422429870,5766152219975951659023630035336134306565384015606066319856068810,962947420735983927056946215901134429196419130606213075415963491270,166589903787325219380851695350896256250980509594874862046961683989710,29819592777931214269172453467810429868925511217482600306406141434158090,5397346292805549782720214077673687806275517530364350655459511599582614290,1030893141925860008499560888835674370998623848299590975192766715520279329390,198962376391690981640415251545285153602734402721821058212203976095413910572270,39195588149163123383161804554421175259738677336198748467804183290796540382737190,7799922041683461553249199106329813876687996789903550945093032474868511536164700810,1645783550795210387735581011435590727981167322669649249414629852197255934130751870910,367009731827331916465034565550136732339800312955331782619462457039988073311157667212930,83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110,19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190,4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270,1062411448280052319722448549835623701226301211611796930357321893850294264731624591303255041960530,256041159035492609053110100510385311995538591998443060216114576417920917800321526504084465112487730,64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230,16516447045902521732188973253623425320896207954043566485360902980990824644545340710198976591011245999110]

set_option maxRecDepth 8192 in
private theorem small_prime (i : Fin 56) : P i = smallPrimes[i.val]! := by
  have h : ∀ k : Fin 56, Nat.Prime smallPrimes[k.val]! ∧
      Nat.count Nat.Prime smallPrimes[k.val]! = k.val := by decide +kernel
  obtain ⟨hp,he⟩ := h i
  exact (congrArg P he).symm.trans (Nat.nth_count hp)

private theorem small_weight {i : ℕ} (hi : i < 56) : W i = smallWeights[i]! := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have hi' : i < 56 := by omega
    change (∏ k ∈ range (i+1), P k) = _
    rw [prod_range_succ, show (∏ k ∈ range i, P k) = smallWeights[i]! from ih hi',
      small_prime ⟨i,hi'⟩]
    have h : ∀ k : Fin 55, smallWeights[k.val]! * smallPrimes[k.val]! =
        smallWeights[k.val+1]! := by decide +kernel
    exact h ⟨i,by omega⟩

private def residualFails (i j a : ℕ) : Bool :=
  let p := smallPrimes[i]!
  let q := smallPrimes[j]!
  let v := p^a * (p+(a+1)*q) - smallWeights[j]!
  let w := smallWeights[i]!
  v % w != 0 || v / w == 0 || decide (a+1 < v / w)

private def testIndex (i : ℕ) : Bool :=
  (List.range i).all fun j => (List.range i).all fun a => a == 0 || residualFails i j a

set_option maxRecDepth 8192 in
private theorem checked_0 : ∀ t : Fin 5, testIndex (t.val+0) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_5 : ∀ t : Fin 5, testIndex (t.val+5) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_10 : ∀ t : Fin 5, testIndex (t.val+10) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_15 : ∀ t : Fin 5, testIndex (t.val+15) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_20 : ∀ t : Fin 5, testIndex (t.val+20) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_25 : ∀ t : Fin 5, testIndex (t.val+25) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_30 : ∀ t : Fin 5, testIndex (t.val+30) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_35 : ∀ t : Fin 5, testIndex (t.val+35) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_40 : ∀ t : Fin 5, testIndex (t.val+40) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_45 : ∀ t : Fin 5, testIndex (t.val+45) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_50 : ∀ t : Fin 5, testIndex (t.val+50) = true := by decide +kernel

private theorem checked_small (i : Fin 55) : testIndex i = true := by
  let b := i.val / 5
  let t : Fin 5 := ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  have hb : b < 11 := by dsimp [b]; omega
  have heq : t.val + 5*b = i.val := by dsimp [b,t]; omega
  rw [← heq]
  have cases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using checked_0 t
  · simpa only [h] using checked_5 t
  · simpa only [h] using checked_10 t
  · simpa only [h] using checked_15 t
  · simpa only [h] using checked_20 t
  · simpa only [h] using checked_25 t
  · simpa only [h] using checked_30 t
  · simpa only [h] using checked_35 t
  · simpa only [h] using checked_40 t
  · simpa only [h] using checked_45 t
  · simpa only [h] using checked_50 t

private theorem small_equation_impossible {i j a d : ℕ} (hi : i < 55) (hji : j < i)
    (ha : 0 < a) (hai : a < i) (hd : 0 < d) (hda : d ≤ a+1)
    (heq : P i^a*(P i+(a+1)*P j) = W j+d*W i) : False := by
  have h := checked_small ⟨i,hi⟩
  simp only [testIndex, List.all_eq_true, List.mem_range] at h
  have hn := h j hji a hai
  rw [small_weight (i:=i) (by omega), small_weight (i:=j) (by omega),
    small_prime ⟨i,by omega⟩, small_prime ⟨j,by omega⟩] at heq
  have hw : 0 < smallWeights[i]! := by
    rw [← small_weight (by omega : i < 56)]
    exact weight_positive _
  change smallPrimes[i]!^a*(smallPrimes[i]!+(a+1)*smallPrimes[j]!) =
    smallWeights[j]! + d*smallWeights[i]! at heq
  have hdiff : smallPrimes[i]!^a*(smallPrimes[i]!+(a+1)*smallPrimes[j]!) - smallWeights[j]! =
    d*smallWeights[i]! := by omega
  dsimp only [residualFails] at hn
  rw [hdiff, Nat.mul_div_cancel _ hw] at hn
  simp [Nat.ne_of_gt ha, Nat.ne_of_gt hd, Nat.not_lt_of_ge hda] at hn

/-- Bertrand's postulate propagates the polynomial lower bound after the finite prefix. -/
private theorem next_prime_le_double (i : ℕ) : P (i+1) ≤ 2*P i := by
  obtain ⟨p,hp,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul (P i) (Nat.prime_nth_prime i).ne_zero
  let j := Nat.count Nat.Prime p
  have hj : P j = p := Nat.nth_count hp
  have hij : i < j := prime_mono.lt_iff_lt.mp (hj ▸ hlt)
  exact (prime_mono.monotone (show i+1 ≤ j by omega)).trans (hj ▸ hle)

private theorem primorial_dominates {i : ℕ} (hi : 54 ≤ i) : 9 * P i ^ 8 < W i := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [small_weight (by decide : 54 < 56), small_prime ⟨54,by decide⟩]
    decide +kernel
  | succ i hi ih =>
    have h256 : 2^8 ≤ P i := by
      apply le_trans _ (prime_mono.monotone hi)
      rw [small_prime ⟨54,by decide⟩]
      decide
    have hnext := Nat.pow_le_pow_left (next_prime_le_double i) 8
    change 9 * P (i+1)^8 < ∏ k ∈ range (i+1), P k
    rw [prod_range_succ]
    calc
      _ ≤ 9 * (2 * P i)^8 := Nat.mul_le_mul_left _ hnext
      _ = (9 * P i ^ 8)*2^8 := by ring
      _ ≤ (9 * P i ^ 8)*P i := Nat.mul_le_mul_left _ h256
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (Nat.prime_nth_prime i).pos

/-- All two-prime candidates have large exponent and large repeated prime. -/
theorem two_prime_threshold {i j a d : ℕ} (hji : j < i) (ha : 0 < a) (hd : 0 < d)
    (hda : d ≤ a+1) (hdp : d < P i)
    (heq : P i^a*(P i+(a+1)*P j) = W j+d*W i) : 55 ≤ i ∧ 8 ≤ a ∧ a < i := by
  have hai := residual_exponent_bound hji hdp heq
  have hi : 55 ≤ i := by
    by_contra! hsmall
    exact small_equation_impossible hsmall hji ha hai hd hda heq
  refine ⟨hi, ?_, hai⟩
  by_contra! hsmall
  have hp := (Nat.prime_nth_prime i).pos
  have hW : W i ≤ W j + d*W i :=
    (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _)
  have hupper : P i^a*(P i+(a+1)*P j) ≤ 9*(P i^8) := calc
    _ ≤ P i^a*(P i+8*P i) := Nat.mul_le_mul_left _ <| Nat.add_le_add_left
      (Nat.mul_le_mul (by omega) (prime_mono.monotone (Nat.le_of_lt hji))) _
    _ = 9 * P i^(a+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
  exact (primorial_dominates (by omega : 54 ≤ i)).not_ge ((heq ▸ hW).trans hupper)

private theorem weight_dvd_of_all {m j : ℕ} (h : ∀ k < j, P k ∣ m) : W j ∣ m := by
  induction j with
  | zero => simp [W]
  | succ j ih =>
    change (∏ k ∈ range (j+1), P k) ∣ m
    rw [prod_range_succ]
    have hc := ((Nat.prime_nth_prime j).coprime_iff_not_dvd.mpr (prime_not_dvd_own_weight j)).symm
    exact hc.mul_dvd_of_dvd_of_dvd (ih (fun k hk => h k (by omega))) (h j (by omega))

private theorem simple_valuation {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hnd : ¬p^2 ∣ n) : n.factorization p = 1 := by
  have hpos := (hp.dvd_iff_one_le_factorization hn).mp hd
  rw [hp.pow_dvd_iff_le_factorization hn] at hnd
  omega

theorem derivative_mod_simple {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hnd : ¬p^2 ∣ n) : arithDeriv n % p = (n / p) % p := by
  classical
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩
  let val := fun q => n / q * n.factorization q
  have hz : p ∣ ∑ q ∈ n.primeFactors.erase p, val q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hne,hqmem⟩ := mem_erase.mp hq
    obtain ⟨hqp,hqn,_⟩ := Nat.mem_primeFactors.mp hqmem
    apply dvd_mul_of_dvd_left
    rw [Nat.dvd_div_iff_mul_dvd hqn]
    exact ((Nat.coprime_primes hqp hp).mpr hne).mul_dvd_of_dvd_of_dvd hqn hd
  change (∑ q ∈ n.primeFactors, val q) % p = _
  rw [← sum_erase_add _ val hmem, Nat.add_mod, Nat.mod_eq_zero_of_dvd hz, zero_add,
    Nat.mod_mod, show val p = n/p by simp [val, simple_valuation hn hp hd hnd]]

/-- Every candidate has a forced initial block of zero digits followed by a single one.
The cofactor obtained by deleting that prime has a prescribed residue modulo the prime. -/
theorem initial_block {n : ℕ} (hn : 1 < n) (hdiv : a327859 n ∣ n) :
    ∃ j, P j ∣ n ∧ ¬ P j^2 ∣ n ∧ (∀ k < j, P k ∣ arithDeriv n) ∧
      W j ∣ arithDeriv n ∧ (arithDeriv n / W j) % P j = 1 ∧
      (n / P j) % P j = W j % P j := by
  obtain ⟨j,hd,hn2,hnd,hprev⟩ := has_simple_prime hn hdiv
  have hW := weight_dvd_of_all hprev
  have hpos := derivative_positive hn
  have hj : j < arithDeriv n := by
    have hpow : 2 ^ j ≤ W j := by
      simpa [W] using (prod_le_prod' (s:=range j) (f:=fun _ => 2) (g:=P)
        (fun k _ => (Nat.prime_nth_prime k).two_le))
    exact (Nat.lt_two_pow_self (n:=j)).trans_le (hpow.trans (Nat.le_of_dvd hpos hW))
  let u := arithDeriv n / W j
  have hval : u*(W j) = arithDeriv n := Nat.div_mul_cancel hW
  have hunit : u % P j = 1 := by
    have hbound := ((Nat.prime_nth_prime j).pow_dvd_iff_le_factorization
      (by omega : n ≠ 0)).mp ((digit_power_dvd (arithDeriv n) j hj).trans hdiv)
    change u % P j ≤ n.factorization (P j) at hbound
    rw [simple_valuation (by omega) (Nat.prime_nth_prime j) hd hn2] at hbound
    have hzero : u % P j ≠ 0 := by
      intro hz
      apply hnd
      rw [← hval]
      exact (Nat.dvd_of_mod_eq_zero hz).mul_right _
    omega
  refine ⟨j,hd,hn2,hprev,hW,hunit,?_⟩
  rw [← derivative_mod_simple (by omega) (Nat.prime_nth_prime j) hd hn2, ← hval,
    Nat.mul_mod, hunit, one_mul, Nat.mod_mod]

/-- The exact remaining equation on numbers with only two distinct prime factors. -/
def H1 : Prop :=
  ∀ i j a d : ℕ, 55 ≤ i → j < i → 8 ≤ a → a < i → 0 < d → d ≤ a+1 → d < P i →
    P i^a*(P i+(a+1)*P j) ≠ W j+d*W i

/-- The many-prime case is reduced to finding one digit which exceeds a prime valuation
of n. Its first nonzero digit and the residue of the corresponding cofactor are prescribed. -/
def H2 : Prop :=
  ∀ n j : ℕ, 2 < n.primeFactors.card →
    (∃ r : ℕ, r.Prime ∧ r^2 ∣ n) → P j ∣ n → ¬P j^2 ∣ n →
    (∀ k < j, P k ∣ arithDeriv n) → W j ∣ arithDeriv n →
    (arithDeriv n / W j) % P j = 1 → (n / P j) % P j = W j % P j →
    ∃ t < arithDeriv n, n.factorization (P t) < (arithDeriv n / W t) % P t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370115.main := by
  classical
  intro htwo hmany n hn hdiv
  by_contra hsf
  rw [Nat.squarefree_iff_prime_squarefree] at hsf
  push Not at hsf
  obtain ⟨p,hp,hp2⟩ := hsf
  have hn2 : 1 < n := by
    have hle := Nat.le_of_dvd hn hp2
    nlinarith [hp.two_le]
  have hpow : p^2 ∣ n := by simpa [pow_two] using hp2
  obtain ⟨j,hqd,hqn,hprev,hW,hunit,hres⟩ := initial_block hn2 hdiv
  by_cases hthree : 2 < n.primeFactors.card
  · obtain ⟨t,ht,hbad⟩ := hmany n j hthree ⟨p,hp,hpow⟩ hqd hqn hprev hW hunit hres
    have hd := (digit_power_dvd (arithDeriv n) t ht).trans hdiv
    exact (Nat.not_le_of_lt hbad) (((Nat.prime_nth_prime t).pow_dvd_iff_le_factorization hn.ne').mp hd)
  · let i := Nat.count Nat.Prime p
    have hpi : P i = p := Nat.nth_count hp
    have hpq : p ≠ P j := fun e => hqn (e ▸ hpow)
    have hij : i ≠ j := fun e => hpq (hpi ▸ congrArg P e)
    have hpd : p ∣ n := (dvd_mul_right p p).trans hp2
    have pmem := Nat.mem_primeFactors.mpr ⟨hp,hpd,hn.ne'⟩
    have qmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime j,hqd,hn.ne'⟩
    have hsub : ({p,P j} : Finset ℕ) ⊆ n.primeFactors :=
      insert_subset pmem (singleton_subset_iff.mpr qmem)
    have heq : ({p,P j} : Finset ℕ) = n.primeFactors :=
      eq_of_subset_of_card_le hsub (by simpa [hpq] using Nat.le_of_not_gt hthree)
    have hfactor := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [← heq, prod_pair hpq, simple_valuation hn.ne' (Nat.prime_nth_prime j) hqd hqn,
      pow_one, ← hpi] at hfactor
    have hb := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpow
    have he : n.factorization (P i) = (n.factorization (P i)-1)+1 := by rw [hpi]; omega
    let a := n.factorization (P i)-1
    have ha : 1 ≤ a := by dsimp [a]; rw [hpi]; omega
    have hnshape : (P i)^(a+1)*P j = n := by
      change (P i)^(n.factorization (P i)-1+1)*P j = n
      rw [← he]; exact hfactor.symm
    obtain ⟨hji,d,hd,hda,hdp,heq'⟩ := residual_two_primes hij ha (hnshape ▸ hdiv)
    obtain ⟨hi,h8,hai⟩ := two_prime_threshold hji ha hd hda hdp heq'
    exact htwo i j a d hi hji h8 hai hd hda hdp heq'

end OMA.R_oeis_a370115_R1
