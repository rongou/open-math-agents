import OMAReductions.R_oeis_a395746_R1
import Mathlib

/-!
# Three-or-more-prime case of A395746 without a factor of three

For an odd integer satisfying the exponential system from the previous
reduction, any factor of three forces the distinct prime factors 5 and 29.
The congruence from 29 forces one more factor, 16493, whose residue modulo
five contradicts the system. The proof uses lifting of the exponent and
multiplicative orders. A divisor of the cyclotomic factor with order an odd
prime provides the obstruction to lifting through an exponent divisible by
that prime.

Independently, the least prime factor must have an even witness exponent:
an odd exponent would make half of that prime plus one a divisor with
smaller prime factors. Thus each larger prime factor is 1 modulo 4.

Original source: https://oeis.org/A395746
-/

namespace OMA.R_oeis_a395746_R1_H2_R1

open Finset

private theorem cyclotomic_prime {p b : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hb : 2 < b) (hpb : p ∣ b + 1) :
    ∃ t : ℕ, t.Prime ∧ t ∣ b ^ p + 1 ∧ t % p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpo := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨d, hd⟩ : b + 1 ∣ b ^ p + 1 := by
    simpa using hpo.nat_add_dvd_pow_add_pow b 1
  have hd0 : d ≠ 0 := by
    intro h; rw [h, mul_zero] at hd; omega
  have hpn : ¬ p ∣ b := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hpb h)
  have hval := padicValNat.pow_add_pow (p := p) hpo
    (x := b) (y := 1) hpb hpn hpo
  simp only [one_pow, padicValNat_self, hd, padicValNat.mul (by omega : b + 1 ≠ 0) hd0] at hval
  have hdp : padicValNat p d = 1 := by omega
  have hbig : p < d := by
    have hpow : p * (b + 1) < b ^ p + 1 := by
      have hgen (k : ℕ) (hk : 3 ≤ k) : k * (b + 1) < b ^ k + 1 := by
        induction k, hk using Nat.le_induction with
        | base =>
          have h := Nat.mul_le_mul_right b (Nat.pow_le_pow_left (show 3 ≤ b by omega) 2)
          rw [← pow_succ] at h
          change 9 * b ≤ b ^ 3 at h
          omega
        | succ k hk ih =>
          rw [pow_succ, mul_comm (b ^ k)]
          have h₁ := Nat.mul_le_mul_right (b + 1) (show k + 1 ≤ b * k by
            exact (show k + 1 ≤ 2 * k by omega).trans
              (Nat.mul_le_mul_right k (by omega)))
          rw [mul_assoc] at h₁
          exact h₁.trans_lt (by
            have h₂ := Nat.mul_le_mul_left b (show k * (b + 1) ≤ b ^ k by omega)
            omega)
      exact hgen p (by omega)
    rw [hd, mul_comm p] at hpow
    exact Nat.lt_of_mul_lt_mul_left hpow
  have hx : ∃ t : ℕ, t.Prime ∧ t ∣ d ∧ t ≠ p := by
    by_contra! h
    have hk := Nat.eq_prime_pow_of_unique_prime_dvd hd0 (p := p) (fun {t} => h t)
    have hk₁ : d.primeFactorsList.length = 1 := by
      conv at hdp => lhs; arg 2; rw [hk]
      rwa [padicValNat.prime_pow] at hdp
    rw [hk₁, pow_one] at hk
    omega
  obtain ⟨t, ht, htd, htp⟩ := hx
  have htd' : t ∣ b ^ p + 1 := by rw [hd]; exact dvd_mul_of_dvd_right htd _
  let _ : Fact t.Prime := ⟨ht⟩
  let x : ZMod t := -(b : ZMod t)
  have hxpow : x ^ p = 1 := by
    have he := (ZMod.natCast_eq_zero_iff (b ^ p + 1) t).mpr htd'
    push_cast at he
    change (-(b : ZMod t)) ^ p = 1
    rw [hpo.neg_pow]
    linear_combination -he
  have hgeom : ∑ i ∈ Finset.range p, (-(b : ℤ)) ^ i = (d : ℤ) := by
    have h := geom_sum_mul_neg (-(b : ℤ)) p
    rw [hpo.neg_pow] at h
    have hd' : (b : ℤ) ^ p + 1 = ((b : ℤ) + 1) * d := by exact_mod_cast hd
    apply mul_right_cancel₀ (show (b : ℤ) + 1 ≠ 0 by positivity)
    linear_combination h + hd'
  have hx1 : x ≠ 1 := by
    intro he
    have hgz := congrArg (fun z : ℤ => (z : ZMod t)) hgeom
    push_cast at hgz
    change (∑ i ∈ Finset.range p, x ^ i) = (d : ZMod t) at hgz
    simp [he, (ZMod.natCast_eq_zero_iff d t).mpr htd] at hgz
    exact htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp
      ((ZMod.natCast_eq_zero_iff p t).mp hgz))
  have horder : orderOf x = p := orderOf_eq_prime hxpow hx1
  have hne : x ≠ 0 := fun h => by
    rw [h, zero_pow hp.ne_zero] at hxpow
    exact zero_ne_one hxpow
  have hdiv : p ∣ t - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hne
  exact ⟨t, ht, htd', by
    obtain ⟨k, hk⟩ := hdiv
    have ht1 : t = 1 + p * k := by have := ht.two_le; omega
    rw [ht1, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)⟩

private theorem transfer_power {p q r a : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 2 < q) (hr : Odd r) (hqp : p ∣ q + 1)
    (hpow : p ^ a ∣ q ^ r + 1)
    (hforbid : ∀ t : ℕ, t.Prime → t ∣ q ^ r + 1 → t % p ≠ 1) :
    p ^ a ∣ q + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ p ∣ q := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub hqp h)
  have hnr : ¬ p ∣ r := by
    rintro ⟨k, hk⟩
    have hkodd : Odd k := (Nat.odd_mul.mp (hk ▸ hr)).2
    have hb : 2 < q ^ k := hq.trans_le (le_self_pow (by omega) hkodd.pos.ne')
    have hb₁ : p ∣ q ^ k + 1 := hqp.trans (by simpa using hkodd.nat_add_dvd_pow_add_pow q 1)
    obtain ⟨t, ht, htd, htm⟩ := cyclotomic_prime hp hp2 hb hb₁
    exact hforbid t ht (by simpa [hk, pow_mul, mul_comm p k] using htd) htm
  have hval := padicValNat.pow_add_pow (p := p) (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega)))
    (x := q) (y := 1) hqp hnd hr
  rw [one_pow, padicValNat.eq_zero_of_not_dvd hnr, add_zero] at hval
  rw [hp.pow_dvd_iff_le_factorization (by omega), Nat.factorization_def _ hp, ← hval,
    ← Nat.factorization_def _ hp, ← hp.pow_dvd_iff_le_factorization (by omega)]
  exact hpow

private theorem pow_mod_period {q m t : ℕ} (h : q ^ t ≡ 1 [MOD m]) (r : ℕ) :
    q ^ r ≡ q ^ (r % t) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div r t, pow_add, pow_mul]
  simpa using (h.pow (r / t)).mul_left (q ^ (r % t))

private theorem res_three {q r : ℕ} (hq : ¬ 3 ∣ q) (h : 3 ∣ q ^ r + 1) :
    q % 3 = 2 ∧ Odd r := by
  have hr0 := Nat.mod_eq_zero_of_dvd h
  have hq0 : q % 3 ≠ 0 := fun hh => hq (Nat.dvd_of_mod_eq_zero hh)
  have hq1 : q % 3 ≠ 1 := by
    intro hh
    have hc : q ≡ 1 [MOD 3] := hh
    have hc' := (hc.pow r).add_right 1
    change (q ^ r + 1) % 3 = (1 ^ r + 1) % 3 at hc'
    simp [hr0] at hc'
  have he : q % 3 = 2 := by omega
  refine ⟨he, Nat.odd_iff.mpr ?_⟩
  have hc : q ≡ 2 [MOD 3] := he
  have hp : q ^ 2 ≡ 1 [MOD 3] := (hc.pow 2).trans (by decide)
  have hh := (pow_mod_period hp r).add_right 1
  by_contra hn
  have h0 : r % 2 = 0 := by omega
  simp [h0, Nat.ModEq, hr0] at hh

private theorem res_five {q r : ℕ} (hq : ¬ 5 ∣ q) (hr : Odd r)
    (h : 5 ∣ q ^ r + 1) : q % 5 = 4 := by
  have hm := Nat.mod_eq_zero_of_dvd h
  have hq0 : q % 5 ≠ 0 := fun hh => hq (Nat.dvd_of_mod_eq_zero hh)
  let a : Fin 5 := ⟨q % 5, Nat.mod_lt _ (by decide)⟩
  let b : Fin 4 := ⟨r % 4, Nat.mod_lt _ (by decide)⟩
  have ha : q ≡ a.val [MOD 5] := (Nat.mod_mod _ _).symm
  have hb : b.val % 2 = 1 := by
    have := Nat.odd_iff.mp hr
    dsimp [b]
    omega
  have hp : q ^ 4 ≡ 1 [MOD 5] := (ha.pow 4).trans <|
    (show ∀ i : Fin 5, i.val ≠ 0 → i.val ^ 4 ≡ 1 [MOD 5] by decide) a hq0
  have hm' : (a.val ^ b.val + 1) % 5 = 0 :=
    (((pow_mod_period hp r).trans (ha.pow b.val)).add_right 1).symm.trans (show q ^ r + 1 ≡ 0 [MOD 5] from hm)
  exact (show ∀ (i : Fin 5) (j : Fin 4), j.val % 2 = 1 →
      (i.val ^ j.val + 1) % 5 = 0 → i.val = 4 by decide) a b hb hm'

private def Equations (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ p ^ n.factorization p * (p ^ r + 1) = 2 * n

private theorem pow_dvd_other {n p q r : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    p ^ n.factorization p ∣ q ^ r + 1 := by
  have hc := Nat.coprime_pow_primes (n.factorization p) (n.factorization q)
    (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hne
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n p) 2

private theorem prime_mem_of_dvd_shift {n q r t : ℕ} (hn : Odd n)
    (ht : t.Prime) (ht2 : 2 < t)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n)
    (hdiv : t ∣ q ^ r + 1) : t ∈ n.primeFactors := by
  have huv : t ∣ 2 * n := h ▸ dvd_mul_of_dvd_right hdiv _
  refine Nat.mem_primeFactors.mpr ⟨ht, (ht.dvd_mul.mp huv).resolve_left ?_, hn.pos.ne'⟩
  exact fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega

private theorem odd_prime_gt_two {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : 2 < p := by
  have h₂ := (Nat.prime_of_mem_primeFactors hp).two_le
  by_contra! h
  have he : p = 2 := by omega
  have hd := Nat.dvd_of_mem_primeFactors hp
  subst p
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)

private theorem three_other {n q r : ℕ} (h3 : 3 ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : q ≠ 3)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    q % 3 = 2 ∧ Odd r := by
  have ha := Nat.prime_three.factorization_pos_of_dvd ((Nat.mem_primeFactors.mp h3).2.2)
    (Nat.dvd_of_mem_primeFactors h3)
  apply res_three
  · exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (Nat.prime_of_mem_primeFactors hq)).mp hd).symm
  · exact (dvd_pow_self 3 ha.ne').trans (pow_dvd_other h3 hq hne.symm h)

private theorem three_lift {n q : ℕ} (hn : Odd n) (he : Equations n)
    (h3 : 3 ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : q ≠ 3) :
    3 ^ n.factorization 3 ∣ q + 1 := by
  obtain ⟨r, _, hr⟩ := he q hq
  have hr' := three_other h3 hq hne hr
  apply transfer_power Nat.prime_three (by decide) (odd_prime_gt_two hn hq) hr'.2
    (Nat.dvd_of_mod_eq_zero (by omega)) (pow_dvd_other h3 hq hne.symm hr)
  intro t ht htd htbad
  have ht2 : 2 < t := by have := ht.two_le; omega
  have htmem := prime_mem_of_dvd_shift hn ht ht2 hr htd
  have htne : t ≠ 3 := by omega
  obtain ⟨s, _, hs⟩ := he t htmem
  have := (three_other h3 htmem htne hs).1
  omega

private theorem anchor_bound {n p c r : ℕ} {S : Finset ℕ}
    (hn : Odd n) (hp : p ∈ n.primeFactors) (hr : 1 ≤ r) (hc : 1 ≤ c)
    (hS : S.Nonempty) (hsub : S ⊆ n.primeFactors)
    (hval : p ^ r + 1 = c * ∏ q ∈ S, q ^ n.factorization q)
    (hlift : ∀ q ∈ S, p ^ n.factorization p ∣ q + 1) :
    p ^ n.factorization p ∣ c - 1 ∨ p ^ n.factorization p ∣ c + 1 := by
  classical
  let a := n.factorization p
  let m := p ^ a
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp2 := odd_prime_gt_two hn hp
  have hcop : (2 : ℕ).Coprime m :=
    (Nat.coprime_primes Nat.prime_two hp').mpr (by omega) |>.pow_right _
  have hge : a ≤ r := by
    obtain ⟨q, hq⟩ := hS
    have hq' := Nat.prime_of_mem_primeFactors (hsub hq)
    have hqpow : q ∣ q ^ n.factorization q :=
      dvd_pow_self q (hq'.factorization_pos_of_dvd hn.pos.ne'
        (Nat.dvd_of_mem_primeFactors (hsub hq))).ne'
    have hdiv : q ∣ p ^ r + 1 := by
      rw [hval]
      exact dvd_mul_of_dvd_right
        (hqpow.trans (Finset.dvd_prod_of_mem (fun j => j ^ n.factorization j) hq)) _
    have hqeven : 2 ∣ q + 1 := by
      have hod := Nat.odd_iff.mp (hq'.odd_of_ne_two (by
        have := odd_prime_gt_two hn (hsub hq); omega))
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hbound := Nat.le_of_dvd (by omega : 0 < q + 1)
      (hcop.mul_dvd_of_dvd_of_dvd hqeven (hlift q hq))
    by_contra! hlt
    have hpow : p ^ r < m := Nat.pow_lt_pow_right hp'.one_lt hlt
    have hqle := Nat.le_of_dvd (by positivity : 0 < p ^ r + 1) hdiv
    have hm : 1 < m := by
      dsimp [m]
      exact one_lt_pow₀ hp'.one_lt (by omega)
    omega
  have hzpow : (p : ZMod m) ^ r = 0 := by
    exact_mod_cast ((ZMod.natCast_eq_zero_iff (p ^ r) m).mpr (pow_dvd_pow p hge))
  have hzval : (1 : ZMod m) = (c : ZMod m) * ∏ q ∈ S, (q : ZMod m) ^ n.factorization q := by
    have hh := congrArg (fun k : ℕ => (k : ZMod m)) hval
    push_cast at hh
    simpa [hzpow] using hh
  have hzterms : ∀ q ∈ S, (q : ZMod m) = -1 := by
    intro q hq
    apply eq_neg_of_add_eq_zero_left
    have hh := (ZMod.natCast_eq_zero_iff (q + 1) m).mpr (hlift q hq)
    simpa using hh
  rw [Finset.prod_congr rfl (fun q hq => congrArg (fun z : ZMod m =>
    z ^ n.factorization q) (hzterms q hq)), Finset.prod_pow_eq_pow_sum] at hzval
  rcases neg_one_pow_eq_or (ZMod m) (∑ q ∈ S, n.factorization q) with hs | hs
  · simp only [hs, mul_one] at hzval
    left
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub hc, Nat.cast_one, ← hzval, sub_self]
  · simp only [hs, mul_neg, mul_one] at hzval
    right
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [hzval, add_neg_cancel]

private theorem erase_factor {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n = p ^ n.factorization p * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
  conv_rhs => rw [mul_comm, Finset.prod_erase_mul _ _ hp]
  exact Nat.prod_primeFactors_pow_factorization (Nat.mem_primeFactors.mp hp).2.2

private theorem half_plus_one {n q r : ℕ} (hn : Odd n) (hq : q ∈ n.primeFactors)
    (hr : Odd r) (he : q ^ n.factorization q * (q ^ r + 1) = 2 * n) :
    ∃ d : ℕ, q + 1 = 2 * d ∧ d ∣ n ∧ d < q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq2 := odd_prime_gt_two hn hq
  obtain ⟨d, hd⟩ : 2 ∣ q + 1 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hdiv : q + 1 ∣ 2 * n := by
    rw [← he]
    apply dvd_mul_of_dvd_right
    simpa using hr.nat_add_dvd_pow_add_pow q 1
  rw [hd] at hdiv
  exact ⟨d, hd, (Nat.dvd_of_mul_dvd_mul_left (by decide) hdiv), by omega⟩

private theorem factorization_one_of_bound {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) (h : p ^ n.factorization p < p ^ 2) :
    n.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  exact (Nat.pow_lt_pow_iff_right hprime.one_lt).mp h |> fun hh => by omega

private theorem small_divisor {n d q : ℕ} {S : Finset ℕ} (hn : n ≠ 0) (hd : d ∣ n)
    (hdlt : d < q) (hq : ∀ t ∈ n.primeFactors, t ∉ S → q ≤ t) :
    d ∣ ∏ t ∈ S, t ^ n.factorization t := by
  have hd0 : d ≠ 0 := fun h => hn (by simpa [h] using hd)
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  have hs : d.primeFactors ⊆ S := by
    intro t ht
    have htp := Nat.prime_of_mem_primeFactors ht
    have htd := Nat.dvd_of_mem_primeFactors ht
    have htmem := Nat.mem_primeFactors.mpr ⟨htp, htd.trans hd, hn⟩
    have htle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) htd
    exact Classical.byContradiction (fun htn => (by omega : ¬ q ≤ t) (hq t htmem htn))
  exact (Finset.prod_dvd_prod_of_dvd _ _
    (fun t _ => pow_dvd_pow t ((Nat.factorization_le_iff_dvd hd0 hn).mpr hd t))).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hs)

private theorem five_other {n q r : ℕ} (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne3 : q ≠ 3) (hne5 : q ≠ 5)
    (h : q ^ n.factorization q * (q ^ r + 1) = 2 * n) : q % 5 = 4 := by
  have ha := Nat.prime_five.factorization_pos_of_dvd (Nat.mem_primeFactors.mp h5).2.2
    (Nat.dvd_of_mem_primeFactors h5)
  refine res_five ?_ (three_other h3 hq hne3 h).2 ?_
  · exact fun hd => hne5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five
      (Nat.prime_of_mem_primeFactors hq)).mp hd).symm
  · exact (dvd_pow_self 5 ha.ne').trans (pow_dvd_other h5 hq hne5.symm h)

private theorem five_lift {n q : ℕ} (hn : Odd n) (he : Equations n)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne3 : q ≠ 3) (hne5 : q ≠ 5) :
    5 ^ n.factorization 5 ∣ q + 1 := by
  obtain ⟨r, _, hr⟩ := he q hq
  have hres := five_other h3 h5 hq hne3 hne5 hr
  apply transfer_power Nat.prime_five (by decide) (odd_prime_gt_two hn hq)
    (three_other h3 hq hne3 hr).2 (Nat.dvd_of_mod_eq_zero (by omega))
    (pow_dvd_other h5 hq hne5.symm hr)
  intro t ht htd htbad
  have ht2 : 2 < t := by have := ht.two_le; omega
  have htmem := prime_mem_of_dvd_shift hn ht ht2 hr htd
  have htne3 : t ≠ 3 := by omega
  have htne5 : t ≠ 5 := by omega
  obtain ⟨s, _, hs⟩ := he t htmem
  have := five_other h3 h5 htmem htne3 htne5 hs
  omega

private theorem anchor_three {n : ℕ} (hn : Odd n) (hcard : 3 ≤ n.primeFactors.card)
    (he : Equations n) (h3 : 3 ∈ n.primeFactors) :
    n.factorization 3 = 1 ∧ 5 ∈ n.primeFactors := by
  classical
  let S := n.primeFactors.erase 3
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have := Finset.card_erase_add_one h3
    change 0 < (n.primeFactors.erase 3).card
    omega)
  obtain ⟨r, hr, hrval⟩ := he 3 h3
  have hprod : 3 ^ r + 1 = 2 * ∏ q ∈ S, q ^ n.factorization q := by
    have h := congrArg (2 * ·) (erase_factor h3)
    rw [← hrval] at h
    rw [mul_left_comm] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  have hlift (q : ℕ) (hq : q ∈ S) : 3 ^ n.factorization 3 ∣ q + 1 :=
    three_lift hn he h3 (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
  have hbound := anchor_bound hn h3 hr (by decide : 1 ≤ 2) hS
    (fun _ => Finset.mem_of_mem_erase) hprod hlift
  have ha : n.factorization 3 = 1 := by
    apply factorization_one_of_bound hn.pos.ne' h3
    rcases hbound with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2 - 1) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2 + 1) h
      omega
  let q := S.min' hS
  have hq : q ∈ S := Finset.min'_mem _ _
  obtain ⟨k, _, hk⟩ := he q (Finset.mem_of_mem_erase hq)
  have hok := (three_other h3 (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq) hk).2
  obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn (Finset.mem_of_mem_erase hq) hok hk
  have hdiv : d ∣ 3 := by
    simpa [ha] using (small_divisor (S := {3}) hn.pos.ne' hdn hdlt
      (fun t ht htn => Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨by simpa using htn, ht⟩)))
  have h3d : 3 ∣ d := by
    have h := hlift q hq
    rw [ha, pow_one, hd] at h
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2) |>.dvd_of_dvd_mul_left h
  have hq5 : q = 5 := by have := Nat.dvd_antisymm h3d hdiv; omega
  exact ⟨ha, hq5 ▸ Finset.mem_of_mem_erase hq⟩

private theorem anchor_five {n : ℕ} (hn : Odd n) (hcard : 3 ≤ n.primeFactors.card)
    (he : Equations n) (h3 : 3 ∈ n.primeFactors) (ha3 : n.factorization 3 = 1)
    (h5 : 5 ∈ n.primeFactors) : 29 ∈ n.primeFactors := by
  classical
  let T := n.primeFactors.erase 5
  let S := T.erase 3
  have h3T : 3 ∈ T := Finset.mem_erase.mpr ⟨by decide, h3⟩
  have hS : S.Nonempty := Finset.card_pos.mp (by
    have hh := Finset.card_erase_add_one h3T
    have hh' := Finset.card_erase_add_one h5
    change 0 < S.card
    change T.card + 1 = n.primeFactors.card at hh'
    change S.card + 1 = T.card at hh
    omega)
  have ht (q : ℕ) (hq : q ∈ S) : q ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
  have ht3 (q : ℕ) (hq : q ∈ S) : q ≠ 3 := Finset.ne_of_mem_erase hq
  have ht5 (q : ℕ) (hq : q ∈ S) : q ≠ 5 :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
  have hlift (q : ℕ) (hq : q ∈ S) : 5 ^ n.factorization 5 ∣ q + 1 :=
    five_lift hn he h3 h5 (ht q hq) (ht3 q hq) (ht5 q hq)
  obtain ⟨r, hr, hrval⟩ := he 5 h5
  have hprod : 5 ^ r + 1 = 6 * ∏ q ∈ S, q ^ n.factorization q := by
    have h := congrArg (2 * ·) (erase_factor h5)
    have hs := Finset.prod_erase_mul T (fun t => t ^ n.factorization t) h3T
    change 2 * n = 2 * (5 ^ n.factorization 5 * ∏ q ∈ T, q ^ n.factorization q) at h
    rw [← hrval, ← hs, ha3, pow_one] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 ^ n.factorization 5 by positivity)
    convert h using 1
    ring
  have hbound := anchor_bound hn h5 hr (by decide : 1 ≤ 6) hS ht hprod hlift
  have ha5 : n.factorization 5 = 1 := by
    apply factorization_one_of_bound hn.pos.ne' h5
    rcases hbound with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 6 - 1) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 6 + 1) h
      omega
  let q := S.min' hS
  have hq : q ∈ S := Finset.min'_mem _ _
  obtain ⟨k, _, hk⟩ := he q (ht q hq)
  have hok := (three_other h3 (ht q hq) (ht3 q hq) hk).2
  obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn (ht q hq) hok hk
  have hdiv : d ∣ 15 := by
    have hh := small_divisor (S := {3, 5}) hn.pos.ne' hdn hdlt (by
      intro t ht' htn
      have hne : t ≠ 3 ∧ t ≠ 5 := by simpa using htn
      exact Finset.min'_le _ _ (Finset.mem_erase.mpr
        ⟨hne.1, Finset.mem_erase.mpr ⟨hne.2, ht'⟩⟩))
    simpa [ha3, ha5] using hh
  have h3d : 3 ∣ d := by
    have h := three_lift hn he h3 (ht q hq) (ht3 q hq)
    rw [ha3, pow_one, hd] at h
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2) |>.dvd_of_dvd_mul_left h
  have h5d : 5 ∣ d := by
    have h := hlift q hq
    rw [ha5, pow_one, hd] at h
    exact Nat.prime_five.coprime_iff_not_dvd.mpr (by decide : ¬ 5 ∣ 2) |>.dvd_of_dvd_mul_left h
  have hq29 : q = 29 := by
    have h15d : 15 ∣ d := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3d h5d
    have := Nat.dvd_antisymm h15d hdiv
    omega
  exact hq29 ▸ ht q hq

private theorem div_large {r : ℕ} (h : 29 ∣ 3 ^ r + 1) : 16493 ∣ 3 ^ r + 1 := by
  have hm : (3 ^ r + 1) % 29 = 0 := Nat.mod_eq_zero_of_dvd h
  have hh := (pow_mod_period (show 3 ^ 28 ≡ 1 [MOD 29] by decide) r).add_right 1
  change (3 ^ r + 1) % 29 = (3 ^ (r % 28) + 1) % 29 at hh
  have h14 : r % 28 = 14 :=
    (show ∀ i : Fin 28, (3 ^ i.val + 1) % 29 = 0 → i.val = 14 by decide)
      ⟨r % 28, Nat.mod_lt _ (by decide)⟩ (hh.symm.trans hm)
  have hg := (pow_mod_period (show 3 ^ 28 ≡ 1 [MOD 16493] by decide) r).add_right 1
  change (3 ^ r + 1) % 16493 = (3 ^ (r % 28) + 1) % 16493 at hg
  rw [h14] at hg
  exact Nat.dvd_of_mod_eq_zero (hg.trans (by decide))

theorem no_three {n : ℕ} (hn : Odd n) (hcard : 3 ≤ n.primeFactors.card)
    (he : Equations n) : ¬ 3 ∣ n := by
  intro hd
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.pos.ne'⟩
  obtain ⟨ha3, h5⟩ := anchor_three hn hcard he h3
  have h29 := anchor_five hn hcard he h3 ha3 h5
  obtain ⟨r, _, hr⟩ := he 3 h3
  have ha29 := (Nat.prime_of_mem_primeFactors h29).factorization_pos_of_dvd
    hn.pos.ne' (Nat.dvd_of_mem_primeFactors h29)
  have hd29 := (dvd_pow_self 29 ha29.ne').trans (pow_dvd_other h29 h3 (by decide) hr)
  have hp : Nat.Prime 16493 := by norm_num
  have ht := prime_mem_of_dvd_shift hn hp (by decide) hr (div_large hd29)
  obtain ⟨s, _, hs⟩ := he 16493 ht
  have := five_other h3 h5 ht (by decide) (by decide) hs
  exact (by decide : 16493 % 5 ≠ 4) this

private theorem min_exponent_even {n p r : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors)
    (hmin : ∀ q ∈ n.primeFactors, p ≤ q)
    (he : p ^ n.factorization p * (p ^ r + 1) = 2 * n) : Even r := by
  by_contra h
  have hodd := Nat.not_even_iff_odd.mp h
  obtain ⟨d, hd, hdn, hdlt⟩ := half_plus_one hn hp hodd he
  have hd1 : d ∣ 1 := by
    simpa using (small_divisor (S := ∅) hn.pos.ne' hdn hdlt (fun t ht _ => hmin t ht))
  have := Nat.dvd_one.mp hd1
  have := odd_prime_gt_two hn hp
  omega

private theorem mod_four_of_even_shift {t p r : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hr : Even r) (hd : t ∣ p ^ r + 1) : t % 4 = 1 := by
  let _ : Fact t.Prime := ⟨ht⟩
  let _ : NeZero (t : ℕ) := ⟨ht.ne_zero⟩
  obtain ⟨k, hk⟩ := hr
  let x : ZMod t := (p : ZMod t) ^ k
  have hx : x ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p ^ r + 1) t).mpr hd
    apply eq_neg_of_add_eq_zero_left
    push_cast at h
    simpa [x, hk, pow_add, pow_two] using h
  have hne : (-1 : ZMod t) ≠ 1 := by
    intro h
    have h' : (2 : ZMod t) = 0 := by linear_combination -h
    have htd := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact_mod_cast h')
    have := Nat.le_of_dvd (by decide : 0 < 2) htd
    omega
  have hx4 : x ^ 4 = 1 := by rw [show 4 = 2 * 2 by decide, pow_mul, hx]; norm_num
  have hxo : orderOf x = 4 := by
    have hoa : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
    have hob : ¬ orderOf x ∣ 2 := fun h => hne (hx.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    obtain ⟨j, hj, hje⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hoa
    have hj2 : j = 2 := by
      by_contra hh
      apply hob
      rw [hje, ← pow_one (2 : ℕ)]
      exact pow_dvd_pow 2 (by omega)
    simp [hje, hj2]
  have hnonzero : x ≠ 0 := fun h => by rw [h] at hx4; norm_num at hx4
  have hdiv : 4 ∣ t - 1 := hxo ▸ ZMod.orderOf_dvd_card_sub_one hnonzero
  have := Nat.mod_eq_zero_of_dvd hdiv
  omega

theorem all_but_least_mod_four {n : ℕ} (hn : Odd n) (he : Equations n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hmin : ∀ q ∈ n.primeFactors, p ≤ q) :
    ∀ q ∈ n.primeFactors, p < q → q % 4 = 1 := by
  intro q hq hlt
  obtain ⟨r, _, hr⟩ := he p hp
  have hqr := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn.pos.ne'
    (Nat.dvd_of_mem_primeFactors hq)
  exact mod_four_of_even_shift (Nat.prime_of_mem_primeFactors hq) (odd_prime_gt_two hn hq)
    (min_exponent_even hn hp hmin hr)
    ((dvd_pow_self q hqr.ne').trans (pow_dvd_other hq hp hlt.ne' hr))


/-- The exponential system when every prime factor is 1 modulo 4. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card → IsPrimePow (2 * n - 1) →
    ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧
      p ^ n.factorization p * (p ^ r + 1) = 2 * n) →
    (∀ q ∈ n.primeFactors, q % 4 = 1) → False

/-- The exponential system when the least prime factor is 3 modulo 4 and
every larger prime factor is 1 modulo 4. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n.primeFactors.card → IsPrimePow (2 * n - 1) →
    ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors, ∃ r : ℕ, 1 ≤ r ∧
      p ^ n.factorization p * (p ^ r + 1) = 2 * n) →
    (∃ p ∈ n.primeFactors, p % 4 = 3 ∧
      (∀ q ∈ n.primeFactors, p ≤ q) ∧
      (∀ q ∈ n.primeFactors, p < q → q % 4 = 1)) → False

theorem main : H1 → H2 → OMA.R_oeis_a395746_R1.H2 := by
  intro h1 h2 n hn hc hp he
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := n.primeFactors.min' hne
  have hp' : p ∈ n.primeFactors := Finset.min'_mem _ _
  have hmin : ∀ q ∈ n.primeFactors, p ≤ q := fun q hq => Finset.min'_le _ q hq
  have hlarge := all_but_least_mod_four hn he hp' hmin
  have hn3 := no_three hn hc he
  have hodd : p % 2 = 1 := by
    have hp2 := odd_prime_gt_two hn hp'
    exact ((Nat.prime_of_mem_primeFactors hp').eq_two_or_odd).resolve_left (by omega)
  by_cases hmod : p % 4 = 1
  · apply h1 n hn hc hp hn3 he
    intro q hq
    rcases eq_or_lt_of_le (hmin q hq) with rfl | hlt
    · exact hmod
    · exact hlarge q hq hlt
  · exact h2 n hn hc hp hn3 he ⟨p, hp', by omega, hmin, hlarge⟩

theorem remaining_iff : (H1 ∧ H2) ↔ OMA.R_oeis_a395746_R1.H2 :=
  ⟨fun h => main h.1 h.2, fun h =>
    ⟨fun n hn hc hp _ he _ => h n hn hc hp he,
     fun n hn hc hp _ he _ => h n hn hc hp he⟩⟩

end OMA.R_oeis_a395746_R1_H2_R1
