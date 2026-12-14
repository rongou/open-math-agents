import OMAReductions.R_oeis_a347391_R1_H2_R1_H1_R1

/-
Source: https://oeis.org/A347391

Branch with 5^2 and 29^4 exactly dividing the odd number m. Removing these
powers leaves d with 732541 σ(d) = 625611 A003961(d), where 732541 = σ(29^4)
is prime and 625611 = 3 * 7 * 31^3. The prime 732541 must divide A003961(d),
so the preceding prime 732533 divides d, with an even exponent e.

Proved here:
* e is even, 4 ≤ e and e ≤ 15650 (Bernoulli bound with the prime gap 8);
* e + 1 is not divisible by 3, 11 or 29. Otherwise 13, 23 or 59 divides
  σ(732533^e), hence A003961(d), which forces 11^2, 19^2 or 53^2 into d, and
  the local ratio of that square is too small for the equation.

Left open: the two exponent bands 4..100 (H1) and 101..15650 (H2).

The helper lemmas on divisor sums and the prime shift are copied from merged
files (sources at each lemma), due to `pRizz`, building on the Doudna tree
lemmas of `Air-crypto`. The lemmas split_prime, consecutive, prohibited_order,
local_obstruction and the Bernoulli bound follow open-math-agents pull request
262847 by `thehalvo`, adapted to the constants of this branch.
-/

namespace OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a347391 OMA.R_oeis_a347391_R1
open ArithmeticFunction Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L15-L26 (via LTS Wiki)
private theorem geom_succ_le (p e : ℕ) :
    (∑ i ∈ range (e + 1 + 1), p ^ i) ≤ (p + 1) * (∑ i ∈ range (e + 1), p ^ i) := by
  let s := ∑ i ∈ range (e + 1), p ^ i
  have hs : 1 ≤ s := by
    simpa [s] using (single_le_sum (f := fun i : ℕ => p ^ i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.succ_pos e) : 0 ∈ range (e + 1)))
  calc
    (∑ i ∈ range (e + 1 + 1), p ^ i) = p * s + 1 := by
      rw [sum_range_succ', mul_sum]
      simp [pow_succ']
    _ ≤ p * s + s := Nat.add_le_add_left hs _
    _ = (p + 1) * s := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L28-L33 (via LTS Wiki)
private theorem geom_le_shifted_pow (p e : ℕ) :
    (∑ i ∈ range (e + 1), p ^ i) ≤ (p + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    exact (geom_succ_le p e).trans ((Nat.mul_le_mul_left _ ih).trans_eq (pow_succ' _ _).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L35-L40 (via LTS Wiki)
private theorem sigma_le_shift {m : ℕ} (hm : m ≠ 0) : sigma 1 m ≤ A003961 m := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm, shift_prod]
  refine prod_le_prod' fun p hp => ?_
  simp only [Nat.mul_one]
  exact (geom_le_shifted_pow p _).trans
    (Nat.pow_le_pow_left (lt_nextPrime (Nat.prime_of_mem_primeFactors hp)) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L75-L79 (via LTS Wiki)
private theorem primeShift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  unfold A003961
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L81-L85 (via LTS Wiki)
private theorem primeShift_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    A003961 (p^e) = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^e := by
  unfold A003961
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L96-L98 (via LTS Wiki)
private theorem next_thirty_one : Nat.nth Nat.Prime (Nat.count Nat.Prime 29 + 1) = 31 := by
  have hc : Nat.count Nat.Prime 29 + 1 = Nat.count Nat.Prime 31 := by decide
  rw [hc, Nat.nth_count (by decide : Nat.Prime 31)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L166-L173 (via LTS Wiki)
private theorem shift_is_odd (m : ℕ) : ¬2 ∣ A003961 m := by
  rw [shift_prod]
  intro h
  obtain ⟨q, hq, hdiv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hnext := lt_nextPrime hqprime
  have htwo := hqprime.two_le
  rcases (Nat.dvd_prime (nextPrime_prime q)).mp (Nat.prime_two.dvd_of_dvd_pow hdiv) with h | h <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L175-L183 (via LTS Wiki)
private theorem sigma_mod_two_prime_pow {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (a : ℕ) :
    sigma 1 (p^a) % 2 = (a+1) % 2 := by
  rw [sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, ho, one_pow]
    simp [Nat.add_mod]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L185-L191 (via LTS Wiki)
private theorem sigma_power_dvd {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 (p ^ m.factorization p) ∣ sigma 1 m := by
  have hs : sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)]
  rw [hs]
  exact dvd_mul_right _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L193-L197 (via LTS Wiki)
private theorem even_exponent_of_odd_sigma {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (ho : p % 2 = 1) (hs : ¬2 ∣ sigma 1 m) : Even (m.factorization p) := by
  have hc : ¬2 ∣ sigma 1 (p ^ m.factorization p) := fun h => hs (h.trans (sigma_power_dvd hm hp))
  rw [Nat.dvd_iff_mod_eq_zero, sigma_mod_two_prime_pow hp ho] at hc
  exact Nat.even_iff.mpr (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L199-L217 (via LTS Wiki)
private theorem local_ratio_bound {m p C M : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hratio : M * sigma 1 m = C * A003961 m) :
    C * (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^m.factorization p ≤
      M * sigma 1 (p ^ m.factorization p) := by
  let core := ordCompl[p] m
  let x := p^m.factorization p
  have hcore : core ≠ 0 := (Nat.ordCompl_pos p hm).ne'
  have hx : x ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hs : sigma 1 m = sigma 1 x * sigma 1 core := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)]
  have ht : A003961 m = A003961 x * A003961 core := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [primeShift_mul hx hcore]
  rw [hs, ht, ← mul_assoc, ← mul_assoc] at hratio
  have hle := hratio.symm.le.trans (Nat.mul_le_mul_left _ (sigma_le_shift hcore))
  have hc := Nat.le_of_mul_le_mul_right hle (shift_pos core)
  rwa [show A003961 x = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^m.factorization p
    from primeShift_prime_pow hp _] at hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L219-L233 (via LTS Wiki)
private theorem ratio_obstruction {p r C M b a : ℕ} (hp : p.Prime) (hr : p+1 ≤ r) (hb : b ≤ a)
    (hbad : M * sigma 1 (p^b) < C * r^b) : M * sigma 1 (p^a) < C * r^a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction k with
  | zero => simpa using hbad
  | succ k ih =>
    have hstep : sigma 1 (p^(b+k+1)) ≤ r * sigma 1 (p^(b+k)) := by
      simp only [sigma_apply_prime_pow hp, Nat.mul_one]
      exact (geom_succ_le p (b+k)).trans (Nat.mul_le_mul_right _ hr)
    calc
      M * sigma 1 (p^(b+(k+1))) ≤ M * (r * sigma 1 (p^(b+k))) := Nat.mul_le_mul_left _ hstep
      _ = r * (M * sigma 1 (p^(b+k))) := by ring
      _ < r * (C * r^(b+k)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = C * r^(b+(k+1)) := by rw [← Nat.add_assoc, pow_succ']; ring


-- Adapted from open-math-agents pull request 262847 (`thehalvo`).
private theorem split_prime {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) ∧
    A003961 m = A003961 (p ^ m.factorization p) * A003961 (ordCompl[p] m) := by
  constructor
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact primeShift_mul (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos p hm).ne'

-- Adapted from open-math-agents pull request 262847 (`thehalvo`).
private theorem consecutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hgap : ∀ x : ℕ, p < x → x < q → ¬ x.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = q := by
  have hle := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (show Nat.count Nat.Prime p + 1 ≤ Nat.count Nat.Prime q from
      Nat.count_strict_mono hp hlt)
  rw [Nat.nth_count hq] at hle
  exact le_antisymm hle (le_of_not_gt (fun e => hgap _ (lt_nextPrime hp) e (nextPrime_prime p)))

private theorem next_seven : Nat.nth Nat.Prime (Nat.count Nat.Prime 5 + 1) = 7 := by
  rw [show Nat.count Nat.Prime 5 + 1 = Nat.count Nat.Prime 7 by decide,
    Nat.nth_count (by decide : Nat.Prime 7)]

private theorem big_prime : Nat.Prime 732541 := by norm_num

private theorem pred_prime : Nat.Prime 732533 := by norm_num

private theorem next_big : Nat.nth Nat.Prime (Nat.count Nat.Prime 732533 + 1) = 732541 := by
  apply consecutive pred_prime big_prime (by norm_num)
  intro x hx hx'
  interval_cases x <;> norm_num

private theorem next_eleven : Nat.nth Nat.Prime (Nat.count Nat.Prime 11 + 1) = 13 := by
  apply consecutive (by norm_num) (by norm_num) (by norm_num)
  intro x hx hx'
  interval_cases x
  norm_num

private theorem next_nineteen : Nat.nth Nat.Prime (Nat.count Nat.Prime 19 + 1) = 23 := by
  apply consecutive (by norm_num) (by norm_num) (by norm_num)
  intro x hx hx'
  interval_cases x <;> norm_num

private theorem next_fifty_three : Nat.nth Nat.Prime (Nat.count Nat.Prime 53 + 1) = 59 := by
  apply consecutive (by norm_num) (by norm_num) (by norm_num)
  intro x hx hx'
  interval_cases x <;> norm_num

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a347391.R1.H2.R1.H2.lean#L100-L114 (via LTS Wiki)
private theorem shiftPrime_dvd_iff {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) ∣ A003961 m ↔ p ∣ m := by
  let r := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)
  refine ⟨?_, shift_prime_dvd hm hp⟩
  change r ∣ A003961 m → p ∣ m
  rw [shift_prod]
  intro h
  obtain ⟨q, hq, hd⟩ := ((nextPrime_prime p).prime.dvd_finsetProd_iff _).mp h
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hdiv := (nextPrime_prime p).dvd_of_dvd_pow hd
  have he := (Nat.prime_dvd_prime_iff_eq (nextPrime_prime p) (nextPrime_prime q)).mp hdiv
  have hec := Nat.nth_injective Nat.infinite_setOfPred_prime he
  have hqcount : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by omega
  have heq := (Nat.nth_count hp).symm.trans (hqcount ▸ Nat.nth_count hqprime)
  exact heq ▸ Nat.dvd_of_mem_primeFactors hq

/-- Removing 5^2 and 29^4 (template of pull request 262847). -/
private theorem residual {m : ℕ} (ho : Odd m) (h5 : m.factorization 5 = 2)
    (h29 : m.factorization 29 = 4) (h : 7 * sigma 1 m = 3 * A003961 m) :
    ∃ d : ℕ, Odd d ∧ 732541 * sigma 1 d = 625611 * A003961 d ∧
      5^2 * 29^4 * d = m := by
  have hm : m ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have p5 := Nat.prime_five
  have p29 : Nat.Prime 29 := by decide
  let t := ordCompl[5] m
  let d := ordCompl[29] t
  have ht : t ≠ 0 := (Nat.ordCompl_pos 5 hm).ne'
  have he : t.factorization 29 = 4 := by
    unfold t
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : (29 : ℕ) ≠ 5), h29]
  have hod : Odd d := (ho.of_dvd_nat (Nat.ordCompl_dvd m 5)).of_dvd_nat (Nat.ordCompl_dvd t 29)
  refine ⟨d, hod, ?_, ?_⟩
  · obtain ⟨hs₅, ht₅⟩ := split_prime hm p5
    obtain ⟨hs₂₉, ht₂₉⟩ := split_prime ht p29
    rw [hs₅, ht₅, hs₂₉, ht₂₉] at h
    change 7 * (sigma 1 (5 ^ m.factorization 5) *
      (sigma 1 (29 ^ t.factorization 29) * sigma 1 d)) =
      3 * (A003961 (5 ^ m.factorization 5) * (A003961 (29 ^ t.factorization 29) * A003961 d)) at h
    rw [h5, he, primeShift_prime_pow p5, primeShift_prime_pow p29, next_seven,
      next_thirty_one, sigma_apply_prime_pow p5, sigma_apply_prime_pow p29] at h
    norm_num [sum_range_succ] at h
    omega
  · have h₁ : 5 ^ m.factorization 5 * t = m := Nat.ordProj_mul_ordCompl_eq_self m 5
    have h₂ : 29 ^ t.factorization 29 * d = t := Nat.ordProj_mul_ordCompl_eq_self t 29
    rw [mul_assoc, ← he, h₂, ← h5, h₁]

private theorem odd_sigma {d : ℕ} (h : 732541 * sigma 1 d = 625611 * A003961 d) :
    ¬ 2 ∣ sigma 1 d := by
  intro h2
  have hh : 2 ∣ 625611 * A003961 d := by
    rw [← h]
    exact dvd_mul_of_dvd_right h2 _
  exact shift_is_odd d ((Nat.prime_two.dvd_mul.mp hh).resolve_left (by decide))

private theorem even_ge_two {e : ℕ} (hp : 0 < e) (he : Even e) : 2 ≤ e := by
  rw [Nat.even_iff] at he
  omega

-- Adapted from open-math-agents pull request 262847 (`thehalvo`).
private theorem local_obstruction {p e r : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hr : p + 1 ≤ r) (h : 625611 * r ^ e ≤ 732541 * sigma 1 (p ^ e)) :
    625611 * r ^ 2 ≤ 732541 * (p ^ 2 + p + 1) := by
  have hs : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    rw [sigma_apply_prime_pow hp]
    norm_num [sum_range_succ]
    ring
  rw [← hs]
  exact le_of_not_gt fun hbad => (not_lt_of_ge h) (ratio_obstruction hp hr he hbad)

/-- Every prime s dividing d occurs squared at least, so its local ratio bounds the equation. -/
private theorem local_bound {d s : ℕ} (ho : Odd d)
    (h : 732541 * sigma 1 d = 625611 * A003961 d) (hs : s.Prime) (hdvd : s ∣ d) :
    625611 * (Nat.nth Nat.Prime (Nat.count Nat.Prime s + 1)) ^ 2 ≤
      732541 * (s ^ 2 + s + 1) := by
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  have he := even_exponent_of_odd_sigma hd hs (Nat.odd_iff.mp (ho.of_dvd_nat hdvd)) (odd_sigma h)
  have he2 := even_ge_two (hs.factorization_pos_of_dvd hd hdvd) he
  exact local_obstruction hs he2 (lt_nextPrime hs)
    (local_ratio_bound (C := 625611) (M := 732541) hd hs h)

/-- The generic kill: if the successor r of s divided σ(d), then s^2 would divide d. -/
private theorem no_sigma_factor {d s r : ℕ} (ho : Odd d)
    (h : 732541 * sigma 1 d = 625611 * A003961 d) (hs : s.Prime) (hr : r.Prime)
    (hnext : Nat.nth Nat.Prime (Nat.count Nat.Prime s + 1) = r) (hM : ¬ r ∣ 625611)
    (hbig : 732541 * (s ^ 2 + s + 1) < 625611 * r ^ 2) : ¬ r ∣ sigma 1 d := by
  intro hdiv
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  have hv : r ∣ 625611 * A003961 d := by
    rw [← h]
    exact dvd_mul_of_dvd_right hdiv _
  have ht := (hr.dvd_mul.mp hv).resolve_left hM
  rw [← hnext] at ht
  have hb := local_bound ho h hs ((shiftPrime_dvd_iff hd hs).mp ht)
  rw [hnext] at hb
  exact absurd hb (not_le.mpr hbig)

-- Adapted from open-math-agents pull request 262847 (`thehalvo`).
private theorem prohibited_order {d p q k : ℕ} (hd : d ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (h₁ : ¬ q ∣ p - 1)
    (hk : q ∣ p ^ k - 1) (hs : ¬ q ∣ sigma 1 d) : ¬ k ∣ d.factorization p + 1 := by
  intro hdiv
  apply hs
  refine dvd_trans ?_ (sigma_power_dvd hd hp)
  rw [sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  have hmul : q ∣ (∑ i ∈ range (d.factorization p + 1), p ^ i) * (p - 1) := by
    rw [geom_sum_mul_of_one_le hp.one_lt.le]
    exact hk.trans (Nat.pow_sub_one_dvd_pow_sub_one p hdiv)
  exact (hq.dvd_mul.mp hmul).resolve_right h₁

/-- 732533 has order 3, 11 and 29 modulo 13, 23 and 59. -/
private theorem orders {d : ℕ} (ho : Odd d)
    (h : 732541 * sigma 1 d = 625611 * A003961 d) :
    (¬ 3 ∣ d.factorization 732533 + 1) ∧ (¬ 11 ∣ d.factorization 732533 + 1) ∧
    (¬ 29 ∣ d.factorization 732533 + 1) := by
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  refine ⟨?_, ?_, ?_⟩
  · exact prohibited_order hd pred_prime (q := 13) (by norm_num) (by decide) (by decide)
      (no_sigma_factor ho h (by norm_num) (by norm_num) next_eleven (by decide) (by norm_num))
  · exact prohibited_order hd pred_prime (q := 23) (by norm_num) (by decide) (by decide)
      (no_sigma_factor ho h (by norm_num) (by norm_num) next_nineteen (by decide) (by norm_num))
  · exact prohibited_order hd pred_prime (q := 59) (by norm_num) (by decide) (by decide)
      (no_sigma_factor ho h (by norm_num) (by norm_num) next_fifty_three (by decide) (by norm_num))

-- Adapted from open-math-agents pull request 262847 (`thehalvo`), gap 8 here.
private theorem linear_bound (p e : ℕ) : (p + 8 * e) * p ^ e ≤ p * (p + 8) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      _ ≤ (p + 8 * e) * p ^ e * (p + 8) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (64 * e * p ^ e)]
      _ ≤ p * (p + 8) ^ e * (p + 8) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

-- Adapted from open-math-agents pull request 262847 (`thehalvo`), gap 8 here.
private theorem sharp_bound {M C p q e : ℕ} (hp : p.Prime) (hq : p + 8 = q)
    (hr : M * q ^ e ≤ C * sigma 1 (p ^ e)) :
    M * (p - 1) * (p + 8 * e) ≤ C * p ^ 2 := by
  rw [← hq] at hr
  have hs : sigma 1 (p ^ e) * (p - 1) ≤ p ^ (e+1) := by
    rw [sigma_apply_prime_pow hp]
    simp only [Nat.mul_one, geom_sum_mul_of_one_le hp.one_lt.le]
    exact Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos e)
  calc
    _ = M * (p - 1) * ((p + 8 * e) * p ^ e) := mul_assoc _ _ _
    _ ≤ M * (p - 1) * (p * (p + 8) ^ e) := Nat.mul_le_mul_left _ (linear_bound p e)
    _ = (M * (p + 8) ^ e) * ((p - 1) * p) := by ring
    _ ≤ C * sigma 1 (p ^ e) * ((p - 1) * p) := Nat.mul_le_mul_right _ hr
    _ = C * (sigma 1 (p ^ e) * (p - 1)) * p := by ring
    _ ≤ C * p ^ (e + 1) * p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = C * p ^ 2 * p ^ e := by ring

private theorem exponent_bound {e : ℕ}
    (h : 625611 * (732533 - 1) * (732533 + 8 * e) ≤ 732541 * 732533 ^ 2) : e ≤ 15650 := by
  norm_num at h
  omega

/-- What the stripped equation says about the exponent e of 732533. -/
private theorem exponent_facts {d : ℕ} (ho : Odd d)
    (h : 732541 * sigma 1 d = 625611 * A003961 d) :
    Even (d.factorization 732533) ∧ 4 ≤ d.factorization 732533 ∧
    d.factorization 732533 ≤ 15650 ∧ (¬ 3 ∣ d.factorization 732533 + 1) ∧
    (¬ 11 ∣ d.factorization 732533 + 1) ∧ (¬ 29 ∣ d.factorization 732533 + 1) := by
  have hd : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero ho
  have hdv : 732541 ∣ 625611 * A003961 d := by
    rw [← h]
    exact dvd_mul_right _ _
  have ht := (big_prime.dvd_mul.mp hdv).resolve_left (by decide)
  rw [← next_big] at ht
  have hp := (shiftPrime_dvd_iff hd pred_prime).mp ht
  have he := even_exponent_of_odd_sigma hd pred_prime (by norm_num) (odd_sigma h)
  have hpos := pred_prime.factorization_pos_of_dvd hd hp
  have hr := local_ratio_bound (C := 625611) (M := 732541) hd pred_prime h
  rw [next_big] at hr
  obtain ⟨h3, h11, h29⟩ := orders ho h
  have hb := exponent_bound (sharp_bound pred_prime (by norm_num) hr)
  refine ⟨he, ?_, hb, h3, h11, h29⟩
  obtain ⟨k, hk⟩ := he
  omega

private theorem same_val {d : ℕ} (hd : d ≠ 0) :
    (5 ^ 2 * 29 ^ 4 * d).factorization 732533 = d.factorization 732533 := by
  have h0 : (5 ^ 2 * 29 ^ 4 : ℕ).factorization 732533 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  rw [Nat.factorization_mul (show (5 ^ 2 * 29 ^ 4 : ℕ) ≠ 0 by norm_num) hd,
    Finsupp.add_apply, h0, zero_add]

/-- Surviving solutions whose exponent of 732533 lies in 4..100. -/
def H1 : Prop := {m : ℕ | Odd m ∧ m.factorization 5 = 2 ∧ m.factorization 29 = 4 ∧
  7 * sigma 1 m = 3 * A003961 m ∧ Even (m.factorization 732533) ∧
  4 ≤ m.factorization 732533 ∧ m.factorization 732533 ≤ 100 ∧
  (¬ 3 ∣ m.factorization 732533 + 1) ∧ (¬ 11 ∣ m.factorization 732533 + 1) ∧
  (¬ 29 ∣ m.factorization 732533 + 1)}.Finite

/-- Surviving solutions whose exponent of 732533 lies in 101..15650. -/
def H2 : Prop := {m : ℕ | Odd m ∧ m.factorization 5 = 2 ∧ m.factorization 29 = 4 ∧
  7 * sigma 1 m = 3 * A003961 m ∧ Even (m.factorization 732533) ∧
  100 < m.factorization 732533 ∧ m.factorization 732533 ≤ 15650 ∧
  (¬ 3 ∣ m.factorization 732533 + 1) ∧ (¬ 11 ∣ m.factorization 732533 + 1) ∧
  (¬ 29 ∣ m.factorization 732533 + 1)}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a347391_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro m ⟨ho, h5, h29, h⟩
  obtain ⟨d, hod, hd, rfl⟩ := residual ho h5 h29 h
  have hd0 : d ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hod
  obtain ⟨he, h4, hb, h3, h11, h29'⟩ := exponent_facts hod hd
  rw [← same_val hd0] at he h4 hb h3 h11 h29'
  by_cases hlow : (5 ^ 2 * 29 ^ 4 * d).factorization 732533 ≤ 100
  · exact Or.inl ⟨ho, h5, h29, h, he, h4, hlow, h3, h11, h29'⟩
  · exact Or.inr ⟨ho, h5, h29, h, he, by omega, hb, h3, h11, h29'⟩

end OMA.R_oeis_a347391_R1_H2_R1_H1_R1_H1_R1
