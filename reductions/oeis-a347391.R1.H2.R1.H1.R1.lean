import OMAReductions.R_oeis_a347391_R1_H2_R1

/-!
The remaining even Doudna terms reduce to one odd-core equation.

Credit: @pRizz. The valuation bound reuses our receipt #68596. The Doudna path lemmas are from @Air-crypto's first
reduction, and the assigned hypothesis is from @parton69's reduction.
-/

namespace DoudnaValuation

open OMA.S_oeis_a347391 OMA.R_oeis_a347391_R1
open ArithmeticFunction Finset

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

private theorem geom_le_shifted_pow (p e : ℕ) :
    (∑ i ∈ range (e + 1), p ^ i) ≤ (p + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    exact (geom_succ_le p e).trans ((Nat.mul_le_mul_left _ ih).trans_eq (pow_succ' _ _).symm)

private theorem sigma_le_shift {m : ℕ} (hm : m ≠ 0) : sigma 1 m ≤ A003961 m := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm, shift_prod]
  refine prod_le_prod' fun p hp => ?_
  simp only [Nat.mul_one]
  exact (geom_le_shifted_pow p _).trans
    (Nat.pow_le_pow_left (lt_nextPrime (Nat.prime_of_mem_primeFactors hp)) _)

private theorem two_power_lt_three_power {e : ℕ} (he : 4 ≤ e) : 2 ^ (e + 2) - 1 < 3 ^ e := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
  have hm : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) _
  have hp : 0 < 2 ^ t := by positivity
  rw [show 4 + t + 2 = 6 + t by omega, pow_add, pow_add]
  norm_num
  omega

/-- The 2-adic exponent of any member of A347391 is at most four. -/
theorem valuation_two_le_four {k : ℕ} (hk : k ∈ S) : k.factorization 2 ≤ 4 := by
  by_contra! hbig
  let m := ordCompl[2] k
  let e := k.factorization 2 - 1
  have he : 4 ≤ e := by dsimp [e]; omega
  have heq : e + 1 = k.factorization 2 := by dsimp [e]; omega
  obtain ⟨hk0, i, j, d, _, hi, hj, hpath⟩ := hk
  have hm : m ≠ 0 := (Nat.ordCompl_pos 2 hk0.ne').ne'
  have hkm : k = 2 ^ (e + 1) * m := by
    rw [heq, Nat.ordProj_mul_ordCompl_eq_self]
  have hcop := Nat.coprime_ordCompl Nat.prime_two hk0.ne'
  obtain ⟨hparent, hsibling⟩ := even_parent (hi.trans hkm)
  have hsize : 3 ^ e * A003961 m ≤ sigma 1 k := by
    have hdesc := descendant_ge (j := j) (d := d)
    rwa [hpath, hsibling, hparent, shift_pow_two_mul hm, hj] at hdesc
  have hsigma : sigma 1 k = (2 ^ (e + 2) - 1) * sigma 1 m := by
    conv_lhs => rw [hkm]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (e + 1)), sigma_two_pow]
  rw [hsigma] at hsize
  have hlt : (2 ^ (e + 2) - 1) * sigma 1 m < 3 ^ e * A003961 m :=
    (Nat.mul_le_mul_left _ (sigma_le_shift hm)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (two_power_lt_three_power he) (shift_pos m))
  exact (not_lt_of_ge hsize) hlt

private theorem primeShift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  unfold A003961
  rw [Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

private theorem primeShift_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    A003961 (p^e) = (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^e := by
  unfold A003961
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  exact pow_zero _

private theorem next_five : Nat.nth Nat.Prime (Nat.count Nat.Prime 3 + 1) = 5 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  rw [hc]
  simp

private theorem next_thirteen : Nat.nth Nat.Prime (Nat.count Nat.Prime 11 + 1) = 13 := by
  have hc : Nat.count Nat.Prime 11 + 1 = Nat.count Nat.Prime 13 := by decide
  rw [hc, Nat.nth_count (by decide : Nat.Prime 13)]

private theorem next_thirty_one : Nat.nth Nat.Prime (Nat.count Nat.Prime 29 + 1) = 31 := by
  have hc : Nat.count Nat.Prime 29 + 1 = Nat.count Nat.Prime 31 := by decide
  rw [hc, Nat.nth_count (by decide : Nat.Prime 31)]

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

private theorem two_child_lower {a x m e : ℕ} (he : 2 ≤ e)
    (h : doudna x = 3^e * A003961 m) (hchild : a / 2 = x) :
    2 * (3^e * A003961 m) ≤ doudna a := by
  by_cases heven : a % 2 = 0
  · have ha : a = 2 * x := by omega
    rw [ha, doudna_even, h, primeShift_mul (by positivity) (shift_pos m).ne',
      primeShift_prime_pow Nat.prime_three, next_five]
    have h50 : 2 * 3^e ≤ 5^e := by
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le he
      have hpow : 3^z ≤ 5^z := Nat.pow_le_pow_left (by decide) _
      rw [pow_add, pow_add]
      norm_num
      omega
    rw [← mul_assoc]
    exact Nat.mul_le_mul h50 (shift_ge _ (shift_pos m).ne')
  · have ha : a = 2 * x + 1 := by omega
    rw [ha, doudna_odd, h]

private theorem core_nonzero {k m a : ℕ} (hk : k ∈ S) (hkm : k = 2^a * m) : m ≠ 0 := by
  intro hm
  have h := hk.1
  rw [hkm, hm, mul_zero] at h
  exact (Nat.lt_irrefl _ h)

private theorem exact_sibling {k m e : ℕ} (hk : k ∈ S) (hkm : k = 2^(e+1)*m)
    (hcop : Nat.Coprime 2 m) (he : e = 2 ∨ e = 3) :
    (2^(e+2)-1) * sigma 1 m = 3^e * A003961 m := by
  have hm := core_nonzero hk hkm
  obtain ⟨_, i, j, d, _, hi, hj, hpath⟩ := hk
  obtain ⟨hparent, hsibling⟩ := even_parent (hi.trans hkm)
  have htarget : doudna (i ^^^ 1) = 3^e * A003961 m := by
    rw [hsibling, hparent, shift_pow_two_mul hm]
  have hsigma : sigma 1 k = (2^(e+2)-1) * sigma 1 m := by
    conv_lhs => rw [hkm]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (e+1)), sigma_two_pow]
  cases d with
  | zero =>
    rw [pow_zero, Nat.div_one] at hpath
    exact hsigma.symm.trans (hj.symm.trans (hpath ▸ htarget))
  | succ d =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at hpath
    have hchild := two_child_lower (a := j/2^d) (by omega) htarget hpath
    have hdesc := descendant_ge (j := j) (d := d)
    have hh := hchild.trans (hdesc.trans_eq hj)
    rw [hsigma] at hh
    have hbound := hh.trans (Nat.mul_le_mul_left _ (sigma_le_shift hm))
    rw [← mul_assoc] at hbound
    have hmul := Nat.le_of_mul_le_mul_right hbound (shift_pos m)
    rcases he with rfl | rfl <;> norm_num at hmul

private theorem shift_is_odd (m : ℕ) : ¬2 ∣ A003961 m := by
  rw [shift_prod]
  intro h
  obtain ⟨q, hq, hdiv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hnext := lt_nextPrime hqprime
  have htwo := hqprime.two_le
  rcases (Nat.dvd_prime (nextPrime_prime q)).mp (Nat.prime_two.dvd_of_dvd_pow hdiv) with h | h <;> omega

private theorem sigma_mod_two_prime_pow {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1) (a : ℕ) :
    sigma 1 (p^a) % 2 = (a+1) % 2 := by
  rw [sigma_apply_prime_pow hp]
  simp only [Nat.mul_one]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, ho, one_pow]
    simp [Nat.add_mod]

private theorem sigma_power_dvd {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 (p ^ m.factorization p) ∣ sigma 1 m := by
  have hs : sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)]
  rw [hs]
  exact dvd_mul_right _ _

private theorem even_exponent_of_odd_sigma {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (ho : p % 2 = 1) (hs : ¬2 ∣ sigma 1 m) : Even (m.factorization p) := by
  have hc : ¬2 ∣ sigma 1 (p ^ m.factorization p) := fun h => hs (h.trans (sigma_power_dvd hm hp))
  rw [Nat.dvd_iff_mod_eq_zero, sigma_mod_two_prime_pow hp ho] at hc
  exact Nat.even_iff.mpr (by omega)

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

private theorem valuation_three_impossible {k m : ℕ} (hk : k ∈ S) (hkm : k = 2^(2+1)*m)
    (hcop : Nat.Coprime 2 m) : False := by
  have hm := core_nonzero hk hkm
  have hr := exact_sibling hk hkm hcop (Or.inl rfl)
  change 15 * sigma 1 m = 9 * A003961 m at hr
  have h5 : 5 ∣ A003961 m := by
    have hd : 5 ∣ 9 * A003961 m := hr ▸ (dvd_mul_of_dvd_left (by decide : 5 ∣ 15) _)
    exact ((by decide : Nat.Prime 5).dvd_mul.mp hd).resolve_left (by decide)
  have h3 : 3 ∣ m := (shiftPrime_dvd_iff hm Nat.prime_three).mp (next_five.symm ▸ h5)
  have hsigma : ¬2 ∣ sigma 1 m := by
    intro hd
    have h2 : 2 ∣ 9 * A003961 m := hr ▸ dvd_mul_of_dvd_right hd 15
    exact shift_is_odd m ((Nat.prime_two.dvd_mul.mp h2).resolve_left (by decide))
  have he : 2 ≤ m.factorization 3 := by
    have hpos := Nat.prime_three.factorization_pos_of_dvd hm h3
    have hparity := Nat.even_iff.mp (even_exponent_of_odd_sigma hm Nat.prime_three (by decide) hsigma)
    omega
  have hle := local_ratio_bound hm Nat.prime_three hr
  rw [next_five] at hle
  exact (not_lt_of_ge hle) (ratio_obstruction Nat.prime_three (by decide) he
    (by decide : 15 * sigma 1 (3^2) < 9 * 5^2))

private theorem valuation_four_impossible {k m : ℕ} (hk : k ∈ S) (hkm : k = 2^(3+1)*m)
    (hcop : Nat.Coprime 2 m) : False := by
  have hm := core_nonzero hk hkm
  have hr := exact_sibling hk hkm hcop (Or.inr rfl)
  change 31 * sigma 1 m = 27 * A003961 m at hr
  have h31 : 31 ∣ A003961 m := by
    have hd : 31 ∣ 27 * A003961 m := hr ▸ (dvd_mul_right 31 _)
    exact ((by decide : Nat.Prime 31).dvd_mul.mp hd).resolve_left (by decide)
  have hp29 : Nat.Prime 29 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hd29 : 29 ∣ m := (shiftPrime_dvd_iff hm hp29).mp (next_thirty_one.symm ▸ h31)
  have hsigma : ¬2 ∣ sigma 1 m := by
    intro hd
    have h2 : 2 ∣ 27 * A003961 m := hr ▸ dvd_mul_of_dvd_right hd 31
    exact shift_is_odd m ((Nat.prime_two.dvd_mul.mp h2).resolve_left (by decide))
  have he : m.factorization 29 = 2 := by
    have hpos := hp29.factorization_pos_of_dvd hm hd29
    have hparity := Nat.even_iff.mp (even_exponent_of_odd_sigma hm hp29 (by decide) hsigma)
    by_contra hne
    have h4 : 4 ≤ m.factorization 29 := by omega
    have hle := local_ratio_bound hm hp29 hr
    rw [next_thirty_one] at hle
    have hbad : 31 * sigma 1 (29^4) < 27 * 31^4 := by
      rw [sigma_apply_prime_pow hp29]
      norm_num [sum_range_succ]
    exact (not_lt_of_ge hle) (ratio_obstruction hp29 (by decide) h4 hbad)
  have hd13 : 13 ∣ sigma 1 m := by
    have hd := sigma_power_dvd hm hp29
    rw [he] at hd
    have hsmall : 13 ∣ sigma 1 (29^2) := by
      rw [sigma_apply_prime_pow hp29]
      norm_num [sum_range_succ]
    exact hsmall.trans hd
  have h13 : 13 ∣ A003961 m := by
    have hd : 13 ∣ 27 * A003961 m := hr ▸ dvd_mul_of_dvd_right hd13 31
    exact ((by decide : Nat.Prime 13).dvd_mul.mp hd).resolve_left (by decide)
  have hd11 : 11 ∣ m := (shiftPrime_dvd_iff hm hp11).mp (next_thirteen.symm ▸ h13)
  have he11 : 2 ≤ m.factorization 11 := by
    have hpos := hp11.factorization_pos_of_dvd hm hd11
    have hparity := Nat.even_iff.mp (even_exponent_of_odd_sigma hm hp11 (by decide) hsigma)
    omega
  have hle := local_ratio_bound hm hp11 hr
  rw [next_thirteen] at hle
  exact (not_lt_of_ge hle) (ratio_obstruction hp11 (by decide) he11
    (by decide : 31 * sigma 1 (11^2) < 27 * 13^2))

/-- The 2-adic valuation of every term of A347391 is at most two. -/
theorem valuation_two_le_two {k : ℕ} (hk : k ∈ S) : k.factorization 2 ≤ 2 := by
  have h4 := valuation_two_le_four hk
  by_contra! hbig
  let m := ordCompl[2] k
  have hm := Nat.coprime_ordCompl Nat.prime_two hk.1.ne'
  have hkm : k = 2^k.factorization 2 * m := (Nat.ordProj_mul_ordCompl_eq_self k 2).symm
  have cases : k.factorization 2 = 3 ∨ k.factorization 2 = 4 := by omega
  rcases cases with hc | hc
  · rw [hc] at hkm
    exact valuation_three_impossible hk hkm hm
  · rw [hc] at hkm
    exact valuation_four_impossible hk hkm hm


private theorem next_three : Nat.nth Nat.Prime (Nat.count Nat.Prime 2 + 1) = 3 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  rw [hc]
  simp

private theorem next_seven : Nat.nth Nat.Prime (Nat.count Nat.Prime 5 + 1) = 7 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  rw [hc]
  simp

private theorem next_sixty_seven : Nat.nth Nat.Prime (Nat.count Nat.Prime 61 + 1) = 67 := by
  have hc : Nat.count Nat.Prime 61 + 1 = Nat.count Nat.Prime 67 := by decide +kernel
  rw [hc, Nat.nth_count (by decide : Nat.Prime 67)]

private theorem shift_strict {x : ℕ} (hx : 1 < x) : x < A003961 x := by
  rw [shift_prod]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : x ≠ 0), Finsupp.prod]
  have hne : x.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hx
  obtain ⟨p, hp⟩ := hne
  have hprime := Nat.prime_of_mem_primeFactors hp
  refine Finset.prod_lt_prod (fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)
    (fun q hq => Nat.pow_le_pow_left (lt_nextPrime (Nat.prime_of_mem_primeFactors hq)).le _) ?_
  exact ⟨p, hp, Nat.pow_lt_pow_left (lt_nextPrime hprime)
    (hprime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).ne'⟩

private theorem child_values {j s : ℕ} (h : doudna (j/2) = s) :
    doudna j = A003961 s ∨ doudna j = 2*s := by
  by_cases he : j % 2 = 0
  · left
    conv_lhs => rw [show j = 2 * (j/2) by omega]
    rw [doudna_even, h]
  · right
    conv_lhs => rw [show j = 2 * (j/2) + 1 by omega]
    rw [doudna_odd, h]

private theorem even_child_value {j : ℕ} (h : 2 ∣ doudna j) :
    doudna j = 2 * doudna (j/2) := by
  have hj := even_value_odd_index h
  conv_lhs => rw [show j = 2*(j/2)+1 by omega]
  rw [doudna_odd]

private theorem descendant_three_large {j d s : ℕ} (hs : 1 < s) (hs2 : ¬2 ∣ s) (hs3 : ¬3 ∣ s)
    (hbase : doudna (j/2^d) = s) (h3 : 3 ∣ doudna j) : 3*s < doudna j := by
  induction d generalizing j with
  | zero =>
    rw [pow_zero, Nat.div_one] at hbase
    exact (hs3 (hbase ▸ h3)).elim
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hbase
    rcases child_values (s := doudna (j/2)) rfl with hL | hR
    · have hparent := (shiftPrime_dvd_iff (doudna_pos (j/2)).ne' Nat.prime_two).mp
        (next_three.symm ▸ (hL ▸ h3))
      cases d with
      | zero =>
        rw [pow_zero, Nat.div_one] at hbase
        exact (hs2 (hbase ▸ hparent)).elim
      | succ d =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul] at hbase
        have hge := (descendant_ge (j := j/2/2) (d := d))
        rw [hbase] at hge
        have hshift := shift_pow_two_mul (doudna_pos (j/2/2)).ne' 1
        simp only [pow_one] at hshift
        rw [hL, even_child_value hparent, hshift]
        have hlt := hge.trans_lt (shift_strict (hs.trans_le hge))
        simpa using Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 3)
    · rw [hR] at h3 ⊢
      have hp := Nat.prime_three.dvd_mul.mp h3
      have hh := ih hbase (hp.resolve_left (by decide))
      omega

private theorem valuation_one_impossible {k m : ℕ} (hk : k ∈ S) (hkm : k = 2*m)
    (hcop : Nat.Coprime 2 m) : False := by
  have hm := core_nonzero hk (a := 1) (by simpa using hkm)
  obtain ⟨_, i, j, d, hi2, hi, hj, hpath⟩ := hk
  obtain ⟨hparent, hsib⟩ := even_parent (e := 0) (hi.trans (by simpa using hkm))
  simp only [pow_zero, one_mul] at hparent
  have hm1 : 1 < m := by
    have hi2' := doudna_ne_two hi2
    rw [hi, hkm] at hi2'
    omega
  have hs : 1 < A003961 m := hm1.trans (shift_strict hm1)
  have hm2 : ¬ 2 ∣ m := Nat.prime_two.coprime_iff_not_dvd.mp hcop
  have hs3 : ¬3 ∣ A003961 m := by
    rw [← next_three, shiftPrime_dvd_iff hm Nat.prime_two]
    exact hm2
  have hbase : doudna (j/2^d) = A003961 m := by rw [hpath, hsib, hparent]
  have hsigma : sigma 1 k = 3 * sigma 1 m := by
    conv_lhs => rw [hkm]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    rw [show sigma 1 2 = 3 by decide]
  have hdiv : 3 ∣ doudna j := by rw [hj, hsigma]; exact dvd_mul_right _ _
  have hlarge := descendant_three_large hs (shift_is_odd m) hs3 hbase hdiv
  rw [hj, hsigma] at hlarge
  exact (not_lt_of_ge (Nat.mul_le_mul_left 3 (sigma_le_shift hm))) hlarge

private theorem two_levels_large {x s : ℕ} (hs : 1 < s)
    (h : doudna (x/2/2) = 3*s) : 7*s < doudna x := by
  rcases child_values (j := x/2) h with hL | hR
  · rw [show (3:ℕ) = 3^1 by decide, primeShift_mul (by positivity) (by omega),
      primeShift_prime_pow Nat.prime_three, next_five, pow_one] at hL
    rcases child_values hL with hLL | hLR
    · rw [hLL, show (5:ℕ) = 5^1 by decide, primeShift_mul (by positivity) (shift_pos s).ne',
        primeShift_prime_pow Nat.prime_five, next_seven, pow_one]
      exact Nat.mul_lt_mul_of_pos_left ((shift_strict hs).trans
        (shift_strict (hs.trans (shift_strict hs)))) (by decide)
    · rw [hLR, ← mul_assoc]
      have hle := Nat.mul_le_mul_left 10 (shift_ge s (by omega))
      omega
  · rw [← mul_assoc] at hR
    rcases child_values hR with hRL | hRR
    · rw [hRL, show (2*3:ℕ) = 2^1*3^1 by decide, mul_assoc, shift_pow_two_mul
        (mul_ne_zero (by positivity) (by omega)) 1, primeShift_mul (by positivity) (by omega),
        primeShift_prime_pow Nat.prime_three, next_five, pow_one, ← mul_assoc]
      have hle := Nat.mul_le_mul_left 15 (shift_ge s (by omega))
      omega
    · rw [hRR, ← mul_assoc]
      omega

private theorem two_adic_equations {k m : ℕ} (hk : k ∈ S) (hkm : k = 4*m)
    (hcop : Nat.Coprime 2 m) (hm1 : 1 < m) :
    7 * sigma 1 m = 3 * A003961 m ∨
    7 * sigma 1 m = 5 * A003961 (A003961 m) ∨
    7 * sigma 1 m = 6 * A003961 m := by
  have hm : m ≠ 0 := by omega
  obtain ⟨_, i, j, d, _, hi, hj, hd⟩ := hk
  obtain ⟨hparent, hsib⟩ := even_parent (e := 1) (hi.trans (by simpa using hkm))
  have htarget : doudna (i ^^^ 1) = 3 * A003961 m := by
    rw [hsib, hparent, shift_pow_two_mul hm, pow_one]
  have hsigma : sigma 1 k = 7*sigma 1 m := by
    conv_lhs => rw [hkm, show (4:ℕ) = 2^2 by decide]
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left 2), sigma_two_pow]
    rfl
  have hlevel : doudna (j/2^d) = 3*A003961 m := hd ▸ htarget
  cases d with
  | zero =>
    rw [pow_zero, Nat.div_one, hj, hsigma] at hlevel
    exact Or.inl hlevel
  | succ d =>
    cases d with
    | zero =>
      change doudna (j/2) = 3*A003961 m at hlevel
      rcases child_values hlevel with hL | hR
      · rw [show (3:ℕ) = 3^1 by decide, primeShift_mul (by positivity) (shift_pos m).ne',
          primeShift_prime_pow Nat.prime_three, next_five, pow_one, hj, hsigma] at hL
        exact Or.inr (Or.inl hL)
      · rw [hj, hsigma, ← mul_assoc] at hR
        exact Or.inr (Or.inr hR)
    | succ d =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, pow_succ, ← Nat.div_div_eq_div_mul] at hlevel
      have hdeep := two_levels_large (hm1.trans (shift_strict hm1)) hlevel
      have hdesc := descendant_ge (j := j) (d := d)
      have hh := hdeep.trans_le hdesc
      rw [hj, hsigma] at hh
      exact (not_lt_of_ge (Nat.mul_le_mul_left _ (sigma_le_shift hm)) hh).elim
private theorem core_product {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    sigma 1 m = sigma 1 (p^m.factorization p) * sigma 1 (ordCompl[p] m) ∧
    A003961 m = A003961 (p^m.factorization p) * A003961 (ordCompl[p] m) := by
  constructor
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_ordCompl hp hm).pow_left _)]
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    rw [primeShift_mul (pow_ne_zero _ hp.ne_zero) (Nat.ordCompl_pos _ hm).ne']

private theorem local_ratio_le {m p C M : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hratio : C * A003961 m ≤ M * sigma 1 m) :
    C * (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))^m.factorization p ≤
      M * sigma 1 (p ^ m.factorization p) := by
  obtain ⟨hs, ht⟩ := core_product hm hp
  rw [hs, ht, ← mul_assoc, ← mul_assoc] at hratio
  have hh := hratio.trans (Nat.mul_le_mul_left _ (sigma_le_shift (Nat.ordCompl_pos p hm).ne'))
  have hx := Nat.le_of_mul_le_mul_right hh (shift_pos (ordCompl[p] m))
  rwa [primeShift_prime_pow hp] at hx

private theorem factor_from_sigma {m r C M : ℕ} (hr : r.Prime) (hC : ¬r ∣ C)
    (h : M*sigma 1 m = C*A003961 m) (hd : r ∣ sigma 1 m) : r ∣ A003961 m := by
  have hv : r ∣ C*A003961 m := h ▸ dvd_mul_of_dvd_right hd M
  exact (hr.dvd_mul.mp hv).resolve_left hC

private theorem factor_from_multiplier {m r C M : ℕ} (hr : r.Prime) (hC : ¬r ∣ C)
    (h : M*sigma 1 m = C*A003961 m) (hd : r ∣ M) : r ∣ A003961 m := by
  have hv : r ∣ C*A003961 m := h ▸ dvd_mul_of_dvd_left hd _
  exact (hr.dvd_mul.mp hv).resolve_left hC

private theorem odd_sigma_of_ratio {m C M : ℕ} (hC : ¬ 2 ∣ C)
    (h : M*sigma 1 m = C*A003961 m) : ¬ 2 ∣ sigma 1 m := by
  intro hd
  exact shift_is_odd m (factor_from_sigma Nat.prime_two hC h hd)

private theorem next_dvd_of_dvd {m p r : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hnext : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = r)
    (hr : r ∣ A003961 m) : p ∣ m :=
  (shiftPrime_dvd_iff hm hp).mp (hnext.symm ▸ hr)

private theorem exponent_at_least_two {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hodd : p % 2 = 1) (hsigma : ¬ 2 ∣ sigma 1 m) (hd : p ∣ m) : 2 ≤ m.factorization p := by
  have hpos := hp.factorization_pos_of_dvd hm hd
  have hparity := Nat.even_iff.mp (even_exponent_of_odd_sigma hm hp hodd hsigma)
  omega

private theorem left_equation_impossible {m : ℕ} (hm : m ≠ 0)
    (h : 7*sigma 1 m = 5*A003961 (A003961 m)) : False := by
  have hp5 : Nat.Prime 5 := Nat.prime_five
  have hd7 : 7 ∣ A003961 (A003961 m) := by
    have hh : 7 ∣ 5*A003961 (A003961 m) := h ▸ dvd_mul_right 7 _
    exact ((by decide : Nat.Prime 7).dvd_mul.mp hh).resolve_left (by decide)
  have hd5 := next_dvd_of_dvd (shift_pos m).ne' hp5 next_seven hd7
  have hd3 := next_dvd_of_dvd hm Nat.prime_three next_five hd5
  have hodd : ¬ 2 ∣ sigma 1 m := by
    intro hd
    have hv : 2 ∣ 5*A003961 (A003961 m) := h ▸ dvd_mul_of_dvd_right hd 7
    exact shift_is_odd _ ((Nat.prime_two.dvd_mul.mp hv).resolve_left (by decide))
  have he := exponent_at_least_two hm Nat.prime_three (by decide) hodd hd3
  have hle : 5*A003961 m ≤ 7*sigma 1 m :=
    (Nat.mul_le_mul_left _ (shift_ge _ (shift_pos m).ne')).trans_eq h.symm
  have hh := local_ratio_le hm Nat.prime_three hle
  rw [next_five] at hh
  exact (not_lt_of_ge hh) (ratio_obstruction Nat.prime_three (by decide) he
    (by decide : 7*sigma 1 (3^2) < 5*5^2))

private theorem sigma_lt_shift_odd {m : ℕ} (hm : 1 < m) (ho : ¬2 ∣ m) : sigma 1 m < A003961 m := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by omega : m ≠ 0), shift_prod]
  simp only [Nat.mul_one]
  refine Finset.prod_lt_prod_of_nonempty (fun p hp => ?_) (fun p hp => ?_)
    (Nat.nonempty_primeFactors.mpr hm)
  · have hsum : 1 ≤ ∑ i ∈ range (m.factorization p + 1), p ^ i := by
      simpa using (single_le_sum (f := fun i : ℕ => p ^ i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.succ_pos (m.factorization p)) : 0 ∈ range (m.factorization p + 1)))
    omega
  ·
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpne : p ≠ 2 := by
      intro he
      exact ho (he ▸ Nat.dvd_of_mem_primeFactors hp)
    have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two hpne)
    have hnext := lt_nextPrime hprime
    have hnextodd := Nat.odd_iff.mp ((nextPrime_prime p).odd_of_ne_two
      (by have := hprime.two_le; omega))
    have hgt : p+1 < Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by omega
    exact (geom_le_shifted_pow p _).trans_lt (Nat.pow_lt_pow_left hgt
      (hprime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).ne')

private theorem right_equation_forces_five {m : ℕ} (hm : m ≠ 0) (ho : ¬2 ∣ m)
    (h : 7 * sigma 1 m = 6 * A003961 m) : m = 5 := by
  have p5 := Nat.prime_five
  have h7 := factor_from_multiplier (by decide : Nat.Prime 7) (by decide) h (by decide)
  have h5 := next_dvd_of_dvd hm p5 next_seven h7
  have hpos := p5.factorization_pos_of_dvd hm h5
  have hratio := local_ratio_bound hm p5 h
  rw [next_seven] at hratio
  have he : m.factorization 5 = 1 := by
    by_contra hne
    have he2 : 2 ≤ m.factorization 5 := by omega
    exact (not_lt_of_ge hratio) (ratio_obstruction p5 (by decide) he2
      (by decide : 7*sigma 1 (5^2) < 6*7^2))
  obtain ⟨hs, ht⟩ := core_product hm p5
  let z := ordCompl[5] m
  have hz0 : z ≠ 0 := (Nat.ordCompl_pos 5 hm).ne'
  have hzodd : ¬ 2 ∣ z := fun hd => ho (hd.trans (Nat.ordCompl_dvd m 5))
  have hh := h
  rw [hs, ht, primeShift_prime_pow p5, next_seven, ← mul_assoc, ← mul_assoc] at hh
  change 7*sigma 1 (5^m.factorization 5)*sigma 1 z = 6*7^m.factorization 5*A003961 z at hh
  rw [he] at hh
  have heq : sigma 1 z = A003961 z := by
    have h56 : sigma 1 (5^1) = 6 := by decide
    rw [h56] at hh
    norm_num at hh
    omega
  have hz1 : z = 1 := by
    by_contra hne
    exact (ne_of_lt (sigma_lt_shift_odd (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hz0, hne⟩) hzodd)) heq
  have hprod := Nat.ordProj_mul_ordCompl_eq_self m 5
  change 5^m.factorization 5 * z = m at hprod
  rw [he, hz1] at hprod
  simpa using hprod.symm

private theorem remaining_sibling {k : ℕ} (hk : k ∈ S) (hE : Even k)
    (hNS : ¬Squarefree (ordCompl[2] k)) :
    k = 4 * ordCompl[2] k ∧ 7 * sigma 1 (ordCompl[2] k) = 3 * A003961 (ordCompl[2] k) := by
  let m := ordCompl[2] k
  change ¬ Squarefree m at hNS
  have hk0 := hk.1.ne'
  have hcop := Nat.coprime_ordCompl Nat.prime_two hk0
  have hm : m ≠ 0 := (Nat.ordCompl_pos 2 hk0).ne'
  have ho : ¬2 ∣ m := Nat.prime_two.coprime_iff_not_dvd.mp hcop
  have hepos := Nat.prime_two.factorization_pos_of_dvd hk0 (even_iff_two_dvd.mp hE)
  have htwo := valuation_two_le_two hk
  have hprod : k = 2^k.factorization 2 * m := (Nat.ordProj_mul_ordCompl_eq_self k 2).symm
  have he : k.factorization 2 = 2 := by
    by_contra hne
    have he1 : k.factorization 2 = 1 := by omega
    rw [he1, pow_one] at hprod
    exact valuation_one_impossible hk hprod hcop
  rw [he] at hprod
  change k = 4*m at hprod
  have hm1 : 1 < m := by
    by_contra! hle
    have h1 : m = 1 := by omega
    exact hNS (h1.symm ▸ squarefree_one)
  refine ⟨hprod, ?_⟩
  rcases two_adic_equations hk hprod hcop hm1 with hs | hl | hr
  · exact hs
  · exact (left_equation_impossible hm hl).elim
  · have h5 := right_equation_forces_five hm ho hr
    exact (hNS (h5.symm ▸ Nat.prime_five.squarefree)).elim
private theorem ratio_decreases {p r b a : ℕ} (hp : p.Prime) (hr : p + 1 ≤ r) (hba : b ≤ a) :
    r^b * sigma 1 (p^a) ≤ r^a * sigma 1 (p^b) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hba
  clear hba
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep : sigma 1 (p^(b+i+1)) ≤ r * sigma 1 (p^(b+i)) := by
      simp only [sigma_apply_prime_pow hp, Nat.mul_one]
      exact (geom_succ_le p (b+i)).trans (Nat.mul_le_mul_right _ hr)
    calc
      r^b * sigma 1 (p^(b+(i+1))) ≤ r^b * (r * sigma 1 (p^(b+i))) := Nat.mul_le_mul_left _ hstep
      _ = r * (r^b * sigma 1 (p^(b+i))) := by ring
      _ ≤ r * (r^(b+i) * sigma 1 (p^b)) := Nat.mul_le_mul_left _ ih
      _ = r^(b+(i+1)) * sigma 1 (p^b) := by rw [← Nat.add_assoc, pow_succ']; ring

private theorem trim_ratio {m p r b C M : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (hnext : Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) = r)
    (hb : b ≤ m.factorization p) (h : C * A003961 m ≤ M * sigma 1 m) :
    (C*r^b) * A003961 (ordCompl[p] m) ≤ (M*sigma 1 (p^b)) * sigma 1 (ordCompl[p] m) := by
  let a := m.factorization p
  let z := ordCompl[p] m
  obtain ⟨hs, ht⟩ := core_product hm hp
  rw [ht, hs, primeShift_prime_pow hp, hnext, ← mul_assoc, ← mul_assoc] at h
  change (C*r^a) * A003961 z ≤ (M*sigma 1 (p^a)) * sigma 1 z at h
  have hgt : p < r := hnext ▸ lt_nextPrime hp
  have hr := ratio_decreases hp (by omega : p+1 ≤ r) hb
  apply Nat.le_of_mul_le_mul_right (c := r^a) _ (pow_pos (by omega) _)
  calc
    (C*r^b) * A003961 z * r^a = r^b * ((C*r^a) * A003961 z) := by ring
    _ ≤ r^b * ((M*sigma 1 (p^a)) * sigma 1 z) := Nat.mul_le_mul_left _ h
    _ = M * (r^b * sigma 1 (p^a)) * sigma 1 z := by ring
    _ ≤ M * (r^a * sigma 1 (p^b)) * sigma 1 z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = (M*sigma 1 (p^b)) * sigma 1 z * r^a := by ring

private theorem ratio_coeff_le {m C M : ℕ} (hm : m ≠ 0)
    (h : C*A003961 m ≤ M*sigma 1 m) : C ≤ M :=
  Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ (sigma_le_shift hm))) (shift_pos m)

private theorem core_factorization {m p q : ℕ} (hq : q ≠ p) :
    (ordCompl[p] m).factorization q = m.factorization q := by
  rw [Nat.factorization_ordCompl, Finsupp.erase_ne hq]

private theorem valuation_splits {m : ℕ} (hm : m ≠ 0)
    (h : 7*sigma 1 m = 3*A003961 m) :
    m.factorization 5 = 2 ∧ (m.factorization 29 = 4 ∨ m.factorization 29 = 6) := by
  have p5 := Nat.prime_five
  have p29 : Nat.Prime 29 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p61 : Nat.Prime 61 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p31 : Nat.Prime 31 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p67 : Nat.Prime 67 := by decide
  have hodd := odd_sigma_of_ratio (by decide) h
  have h5 := next_dvd_of_dvd hm p5 next_seven (factor_from_multiplier p7 (by decide) h (by decide))
  have h5lo := exponent_at_least_two hm p5 (by decide) hodd h5
  have h5exact : m.factorization 5 = 2 := by
    have heven := Nat.even_iff.mp (even_exponent_of_odd_sigma hm p5 (by decide) hodd)
    by_contra hne
    have he4 : 4 ≤ m.factorization 5 := by omega
    have hle := local_ratio_bound hm p5 h
    rw [next_seven] at hle
    have hbad : 7*sigma 1 (5^4) < 3*7^4 := by
      rw [sigma_apply_prime_pow p5]
      norm_num [sum_range_succ]
    exact (not_lt_of_ge hle) (ratio_obstruction p5 (by decide) he4 hbad)
  refine ⟨h5exact, ?_⟩
  have h31 : 31 ∣ sigma 1 m := by
    have hd := sigma_power_dvd hm p5
    rw [h5exact] at hd
    exact (by decide : 31 ∣ sigma 1 (5^2)).trans hd
  have h29 := next_dvd_of_dvd hm p29 next_thirty_one (factor_from_sigma p31 (by decide) h h31)
  have h29lo := exponent_at_least_two hm p29 (by decide) hodd h29
  have h29even := Nat.even_iff.mp (even_exponent_of_odd_sigma hm p29 (by decide) hodd)
  let z := ordCompl[5] m
  have hz : z ≠ 0 := (Nat.ordCompl_pos 5 hm).ne'
  have htrim5 := trim_ratio hm p5 next_seven h5lo h.symm.le
  change (3*7^2)*A003961 z ≤ (7*sigma 1 (5^2))*sigma 1 z at htrim5
  have h5sigma : sigma 1 (5^2) = 31 := by decide
  rw [h5sigma] at htrim5
  have h29hi : m.factorization 29 < 8 := by
    by_contra! hb
    have hz29 : 8 ≤ z.factorization 29 := (core_factorization (by decide : 29 ≠ 5)).symm ▸ hb
    have htrim := trim_ratio hz p29 next_thirty_one hz29 htrim5
    have hbound := ratio_coeff_le (Nat.ordCompl_pos 29 hz).ne' htrim
    rw [sigma_apply_prime_pow p29] at hbound
    norm_num [sum_range_succ] at hbound
  have h29ne : m.factorization 29 ≠ 2 := by
    intro he
    have hsig : sigma 1 (29^2) = 871 := by
      rw [sigma_apply_prime_pow p29]
      norm_num [sum_range_succ]
    have hsigdiv := sigma_power_dvd hm p29
    rw [he, hsig] at hsigdiv
    have hd11 := next_dvd_of_dvd hm p11 next_thirteen
      (factor_from_sigma p13 (by decide) h ((by decide : 13 ∣ 871).trans hsigdiv))
    have hd61 := next_dvd_of_dvd hm p61 next_sixty_seven
      (factor_from_sigma p67 (by decide) h ((by decide : 67 ∣ 871).trans hsigdiv))
    have h11lo := exponent_at_least_two hm p11 (by decide) hodd hd11
    have h61lo := exponent_at_least_two hm p61 (by decide) hodd hd61
    have h29z : 2 ≤ z.factorization 29 :=
      (core_factorization (by decide : 29 ≠ 5)).symm ▸ h29lo
    let z2 := ordCompl[29] z
    let z3 := ordCompl[11] z2
    have hz2 : z2 ≠ 0 := (Nat.ordCompl_pos 29 hz).ne'
    have hz3 : z3 ≠ 0 := (Nat.ordCompl_pos 11 hz2).ne'
    have htrim29 := trim_ratio hz p29 next_thirty_one h29z htrim5
    rw [hsig] at htrim29
    have h11z2 : 2 ≤ z2.factorization 11 := by
      dsimp [z2, z]
      rw [core_factorization (by decide : 11 ≠ 29), core_factorization (by decide : 11 ≠ 5)]
      exact h11lo
    have htrim11 := trim_ratio hz2 p11 next_thirteen h11z2 htrim29
    have h61z3 : 2 ≤ z3.factorization 61 := by
      dsimp [z3, z2, z]
      rw [core_factorization (by decide : 61 ≠ 11), core_factorization (by decide : 61 ≠ 29),
        core_factorization (by decide : 61 ≠ 5)]
      exact h61lo
    have htrim61 := trim_ratio hz3 p61 next_sixty_seven h61z3 htrim11
    have hbound := ratio_coeff_le (Nat.ordCompl_pos 61 hz3).ne' htrim61
    simp only [sigma_apply_prime_pow p11, sigma_apply_prime_pow p61] at hbound
    norm_num [sum_range_succ] at hbound
  omega

/-- Every remaining even nonsquarefree-core term comes from one of two branches. -/
theorem remaining_even_core {k : ℕ} (hk : k ∈ S) (he : Even k)
    (hn : ¬Squarefree (ordCompl[2] k)) :
    ∃ m, k = 4*m ∧ Odd m ∧ 7*sigma 1 m = 3*A003961 m ∧
      m.factorization 5 = 2 ∧ (m.factorization 29 = 4 ∨ m.factorization 29 = 6) := by
  obtain ⟨hprod, hr⟩ := remaining_sibling hk he hn
  let m := ordCompl[2] k
  have hm := (Nat.ordCompl_pos 2 hk.1.ne').ne'
  have hodd : Odd m := by
    have h2 := Nat.not_dvd_ordCompl Nat.prime_two hk.1.ne'
    rw [Nat.dvd_iff_mod_eq_zero] at h2
    exact Nat.odd_iff.mpr (by omega)
  exact ⟨m, hprod, hodd, hr, valuation_splits hm hr⟩

end DoudnaValuation

namespace OMA.R_oeis_a347391_R1_H2_R1_H1_R1

open OMA.S_oeis_a347391 ArithmeticFunction

/-- Odd-core solutions with the fourth power of 29. -/
def H1 : Prop := {m : ℕ | Odd m ∧ m.factorization 5 = 2 ∧ m.factorization 29 = 4 ∧
  7 * sigma 1 m = 3 * A003961 m}.Finite

/-- Odd-core solutions with the sixth power of 29. -/
def H2 : Prop := {m : ℕ | Odd m ∧ m.factorization 5 = 2 ∧ m.factorization 29 = 6 ∧
  7 * sigma 1 m = 3 * A003961 m}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a347391_R1_H2_R1.H1 := by
  intro h1 h2
  refine ((h1.union h2).image (fun m : ℕ => 4*m)).subset ?_
  rintro k ⟨hk, he, hn, _, _⟩
  obtain ⟨m, hprod, ho, hr, h5, h29⟩ := DoudnaValuation.remaining_even_core hk he hn
  refine ⟨m, ?_, hprod.symm⟩
  rcases h29 with h4 | h6
  · exact Or.inl ⟨ho,h5,h4,hr⟩
  · exact Or.inr ⟨ho,h5,h6,hr⟩

end OMA.R_oeis_a347391_R1_H2_R1_H1_R1
