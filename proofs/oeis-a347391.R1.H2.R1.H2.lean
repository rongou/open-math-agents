import OMAReductions.R_oeis_a347391_R1_H2_R1

/-!
An even Doudna sibling term has 2-adic valuation at most two.

Credit: @pRizz. The Doudna path lemmas are from @Air-crypto's first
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


/-- The valuation bound is attained by the member 4. -/
theorem four_mem : 4 ∈ S := by
  have zero_value : doudna 0 = 1 := by rw [doudna.eq_def]; simp
  have first_value : doudna 1 = 2 := by
    rw [show 1 = 2*0+1 by rfl, doudna_odd, zero_value]
  have second_value : doudna 2 = 3 := by
    rw [show 2 = 2*1 by rfl, doudna_even, first_value]
    have hshift := primeShift_prime_pow Nat.prime_two 1
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    simpa [hc] using hshift
  have third_value : doudna 3 = 4 := by
    rw [show 3 = 2*1+1 by rfl, doudna_odd, first_value]
  have fourth_value : doudna 4 = 5 := by
    rw [show 4 = 2*2 by rfl, doudna_even, second_value]
    simpa [next_five] using primeShift_prime_pow Nat.prime_three 1
  have eighth_value : doudna 8 = 7 := by
    rw [show 8 = 2*4 by rfl, doudna_even, fourth_value]
    have hc : Nat.count Nat.Prime 5 = 2 := by decide
    simpa [hc] using primeShift_prime_pow Nat.prime_five 1
  exact ⟨by decide, 3, 8, 2, by decide, third_value,
    eighth_value.trans (by decide : 7 = sigma 1 4), by decide⟩

end DoudnaValuation

theorem OMA.solution : OMA.R_oeis_a347391_R1_H2_R1.H2 := by
  apply Set.Finite.subset Set.finite_empty
  rintro k ⟨hk, _, _, _, he, _⟩
  have hle := DoudnaValuation.valuation_two_le_two hk
  exact False.elim (by omega)
