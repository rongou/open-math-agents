import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H3.R3.H1
-- Credit: @quenzburn

open Finset

namespace T3


lemma pow_mod4 (p e : ℕ) (hp : Odd p) (h : Even e ∨ p % 4 = 1) : p ^ e % 4 = 1 := by
  rcases h with ⟨k, rfl⟩ | h
  · rw [← two_mul, pow_mul, Nat.pow_mod]
    have : p ^ 2 % 4 = 1 := by
      obtain ⟨j, rfl⟩ := hp; ring_nf; omega
    rw [this]; simp
  · rw [Nat.pow_mod, h]; simp

lemma v2_one (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h : Even e ∨ p % 4 = 1) :
    (1 + p ^ e).factorization 2 = 1 := by
  have hm := pow_mod4 p e (hp.eq_two_or_odd'.resolve_left h2) h
  have h1 : 2 ∣ 1 + p ^ e := by omega
  have h2' : ¬ 2 ^ 2 ∣ 1 + p ^ e := by norm_num; omega
  have a := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 h1
  have b := mt (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).2 h2'
  omega

lemma prod_pf_pow (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

lemma pf_prod (t : Finset ℕ) (e : ℕ → ℕ) (ht : ∀ p ∈ t, p.Prime ∧ e p ≠ 0) :
    (∏ p ∈ t, p ^ e p).primeFactors = t := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, p.Prime ∧ e p ≠ 0 := fun p hp => ht p (mem_insert_of_mem hp)
    have hA := ht a (mem_insert_self a s)
    rw [prod_insert ha, Nat.primeFactors_mul, Nat.primeFactors_prime_pow hA.2 hA.1, ih hs]
    · rfl
    · exact pow_ne_zero _ hA.1.ne_zero
    · exact prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs p hp).1.ne_zero

lemma cop_prod (s t : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hd : Disjoint s t) : Nat.Coprime (∏ p ∈ s, p ^ e p) (∏ q ∈ t, q ^ e q) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  exact Nat.coprime_pow_primes _ _ (hs p hp) (ht q hq) (fun h => disjoint_left.1 hd hp (h ▸ hq))

lemma sum_unitary (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  set P := n.primeFactors with hP
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ P, n.factorization p ≠ 0 := fun p hp =>
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))).ne'
  have hsplit : ∀ t ⊆ P, (∏ p ∈ P \ t, p ^ n.factorization p) * (∏ p ∈ t, p ^ n.factorization p) = n :=
    fun t ht => by rw [prod_sdiff ht, prod_pf_pow n hn]
  rw [show (∏ p ∈ P, (1 + p ^ n.factorization p)) = ∏ p ∈ P, (p ^ n.factorization p + 1) by
    simp [add_comm], prod_add]
  simp only [prod_const_one, mul_one]
  symm
  apply sum_nbij' (fun t => ∏ p ∈ t, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro t ht
    rw [mem_powerset] at ht
    have h := hsplit t ht
    have hpos : 0 < ∏ p ∈ t, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hPp p (ht hp)).pos _
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Dvd.intro_left _ h, hn⟩, ?_⟩
    rw [show n / ∏ p ∈ t, p ^ n.factorization p = ∏ p ∈ P \ t, p ^ n.factorization p by
      exact Nat.div_eq_of_eq_mul_left hpos h.symm]
    exact cop_prod t (P \ t) _ (fun p hp => hPp p (ht hp)) (fun p hp => hPp p (mem_sdiff.1 hp).1)
      disjoint_sdiff
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    rw [mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn
  · intro t ht
    rw [mem_powerset] at ht
    exact pf_prod t _ fun p hp => ⟨hPp p (ht hp), hPe p (ht hp)⟩
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdn, -⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h => hn (by rw [h] at hdn; exact Nat.eq_zero_of_zero_dvd hdn)
    conv_rhs => rw [← prod_pf_pow d hd0]
    apply prod_congr rfl
    intro p hp
    congr 1
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hdn
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hn hk
    have hkd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    rw [hkd] at hcop
    have hpk : ¬ p ∣ k := fun h => hpp.not_dvd_one
      (by rw [← Nat.Coprime.gcd_eq_one hcop]; exact Nat.dvd_gcd hpd h)
    rw [hk, Nat.factorization_mul hd0 hk0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpk, add_zero]
  · intro t ht; rfl

lemma proper_eq (n : ℕ) (hn : n ≠ 0) : Erdos1052.properUnitaryDivisors n =
    (n.divisors.filter (fun d => d.Coprime (n / d))).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico, mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, ⟨h3, hn⟩, h4⟩
  · rintro ⟨hne, ⟨h3, -⟩, h4⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h3 (Nat.pos_of_ne_zero hn),
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h3) hne⟩, h3, h4⟩

lemma sum_proper (n : ℕ) (hn : n ≠ 0) :
    n + ∑ i ∈ Erdos1052.properUnitaryDivisors n, i =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [proper_eq n hn, add_sum_erase _ (fun i : ℕ => i) ?_, sum_unitary n hn]
  rw [mem_filter, Nat.mem_divisors, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨⟨dvd_rfl, hn⟩, Nat.coprime_one_right n⟩

lemma iup_iff (n : ℕ) : Erdos1052.IsUnitaryPerfect n ↔
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨hn, ?_⟩
    rw [← sum_proper n hn.ne', h]; ring
  · rintro ⟨hn, h⟩
    refine ⟨?_, hn⟩
    have := sum_proper n hn.ne'
    omega

lemma fact_def (n : ℕ) : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two

lemma odd_mem (n p : ℕ) (hp : p ∈ n.primeFactors.erase 2) : Odd p :=
  (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).eq_two_or_odd'.resolve_left (ne_of_mem_erase hp)

lemma one_le_v2 (n p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  have ho : Odd (p ^ n.factorization p) := (odd_mem n p hp).pow
  have he : 2 ∣ 1 + p ^ n.factorization p := by
    rw [← even_iff_two_dvd]; exact (odd_one.add_odd ho)
  exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1 he

lemma v2_eq (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have h2 := congrArg (fun x => x.factorization 2) h
  rw [Nat.factorization_prod (fun p _ => by omega), Nat.factorization_mul (by norm_num) hn.ne',
    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two, Finset.sum_apply'] at h2
  by_cases h2P : 2 ∈ n.primeFactors
  · rw [← sum_erase _ (a := 2)] at h2
    · omega
    · have ha : 1 ≤ n.factorization 2 :=
        (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').1 (Nat.dvd_of_mem_primeFactors h2P)
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact Even.one_add (Nat.even_pow.2 ⟨even_two, by omega⟩)
  · rw [erase_eq_of_notMem h2P]; omega

lemma card_le (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  rw [v2_eq n hn h, card_eq_sum_ones]
  exact sum_le_sum fun p hp => one_le_v2 n p hp

lemma a_pos (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 ≤ n.factorization 2 := by
  by_contra ha
  push Not at ha
  have ha0 : n.factorization 2 = 0 := by omega
  have h2P : 2 ∉ n.primeFactors := fun hm =>
    by have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').1 (Nat.dvd_of_mem_primeFactors hm); omega
  have hc := card_le n hn h
  rw [erase_eq_of_notMem h2P, ha0] at hc
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have : n.primeFactors = ∅ := card_eq_zero.1 (by omega)
    rw [this, prod_empty] at h
    have := prod_pf_pow n hn.ne'
    rw [‹n.primeFactors = ∅›, prod_empty] at this
    omega
  · obtain ⟨p, hp⟩ := card_eq_one.1 (by omega : n.primeFactors.card = 1)
    have hn' := prod_pf_pow n hn.ne'
    rw [hp, prod_singleton] at h hn'
    have hpm : p ∈ n.primeFactors := by rw [hp]; exact mem_singleton_self p
    have : 2 ≤ p ^ n.factorization p := by
      calc 2 ≤ p := (Nat.prime_of_mem_primeFactors hpm).two_le
        _ ≤ p ^ n.factorization p := Nat.le_self_pow
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization]))).ne' p
    omega

lemma dvd_m (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have ha := a_pos n hn h
  have h2P : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two,
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.ne').2 ha, hn.ne'⟩
  rw [← mul_prod_erase _ _ h2P] at h
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hd : 2 ^ n.factorization 2 + 1 ∣ 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    refine ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), ?_⟩
    rw [pow_succ, mul_comm (2 ^ n.factorization 2) 2, mul_assoc, hsplit, ← h, add_comm]
  apply Nat.Coprime.dvd_of_dvd_mul_left _ hd
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, ← even_iff_two_dvd,
    Nat.not_even_iff_odd]
  exact Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)

lemma v2_dvd2 (d r : ℕ) (hd : d ≠ 0) (hr : r ≠ 0) (h1 : d ∣ 2 * r) (h2 : ¬ d ∣ r) :
    d.factorization 2 = r.factorization 2 + 1 := by
  have hle : d.factorization 2 ≤ r.factorization 2 + 1 := by
    have := (Nat.factorization_le_iff_dvd hd (by omega)).2 h1 2
    rw [Nat.factorization_mul (by norm_num) hr, Finsupp.add_apply,
      Nat.prime_two.factorization_self] at this
    omega
  by_contra hne
  have hle' : d.factorization 2 ≤ r.factorization 2 := by omega
  apply h2
  have hA : 2 ^ d.factorization 2 ∣ r :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hr).2 hle'
  have hcop : Nat.Coprime 2 (ordCompl[2] d) := Nat.coprime_ordCompl Nat.prime_two hd
  have hB : ordCompl[2] d ∣ r := by
    have : ordCompl[2] d ∣ 2 * r := dvd_trans (Nat.ordCompl_dvd d 2) h1
    exact hcop.symm.dvd_of_dvd_mul_left this
  have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ hcop) hA hB
  rwa [Nat.ordProj_mul_ordCompl_eq_self] at this

lemma ord_q (a q : ℕ) (ha : 1 ≤ a) (hq : q.Prime) (hd : q ∣ 2 ^ a + 1) :
    2 ^ (a.factorization 2 + 1) ∣ q - 1 ∧ 2 ^ (a.factorization 2 + 1) + 1 ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : Even (2 ^ a) := Nat.even_pow.2 ⟨even_two, by omega⟩
    rw [← even_iff_two_dvd] at hd
    exact (Nat.not_even_iff_odd.mpr this.add_one) hd
  have hz : ((2 : ZMod q) ^ a) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).2 hd
    push_cast at this; exact this
  have hneg : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this
    exact hq2 this
  set o := orderOf (2 : ZMod q)
  have ho1 : o ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_mul', hneg]; norm_num
  have ho2 : ¬ o ∣ a := by
    rw [orderOf_dvd_iff_pow_eq_one, hneg]
    intro h
    apply h2ne
    have : (2 : ZMod q) = 1 + 1 := by norm_num
    rw [this]; nth_rewrite 1 [← h]; ring
  have ho3 : o ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  have hoz : o ≠ 0 := by
    intro h0; rw [h0] at ho1; omega
  have hv := v2_dvd2 o a hoz (by omega) ho1 ho2
  have hdo : 2 ^ (a.factorization 2 + 1) ∣ o := by
    rw [← hv]; exact Nat.ordProj_dvd o 2
  have hdd := dvd_trans hdo ho3
  refine ⟨hdd, ?_⟩
  have := Nat.le_of_dvd (by have := hq.two_le; omega) hdd
  omega

lemma ord_fam (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n ∧ (∃ q ∈ n.primeFactors.erase 2, q ∣ 2 ^ padicValNat 2 n + 1) ∧
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) ∣ q - 1 ∧
      2 ^ (padicValNat 2 (padicValNat 2 n) + 1) + 1 ≤ q) := by
  obtain ⟨hn, hq⟩ := (iup_iff n).1 h
  have ha := a_pos n hn hq
  have hm := dvd_m n hn hq
  simp only [← fact_def]
  refine ⟨ha, ?_, fun q hqp hqd => ord_q _ q ha hqp hqd⟩
  set a := n.factorization 2
  have h3 : 2 ^ a + 1 ≠ 1 := by have : 0 < 2 ^ a := pow_pos (by norm_num) a; omega
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd h3
  refine ⟨q, ?_, hqd⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : Even (2 ^ a) := Nat.even_pow.2 ⟨even_two, by omega⟩
    rw [← even_iff_two_dvd] at hqd
    exact (Nat.not_even_iff_odd.mpr this.add_one) hqd
  refine Finset.mem_erase.2 ⟨hq2, Nat.mem_primeFactors.2 ⟨hqp, ?_, hn.ne'⟩⟩
  exact dvd_trans (dvd_trans hqd hm) (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))

open Finset

theorem v2pe (p e : ℕ) :
    padicValNat 2 (p ^ e + 1) ≤ if Odd e then padicValNat 2 (p + 1) else 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.even_or_odd p with hp | hp
  · -- p even
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have : ¬ 2 ∣ p ^ e + 1 := by
        have : Even (p ^ e) := hp.pow_of_ne_zero (by omega)
        rw [← even_iff_two_dvd]; intro h
        exact (Nat.not_even_iff_odd.mpr (this.add_one)) h
      rw [padicValNat.eq_zero_of_not_dvd this]
      split_ifs <;> omega
  · split_ifs with he
    · -- p odd, e odd
      obtain ⟨t, rfl⟩ := he
      set k := padicValNat 2 (p + 1)
      have hk : 2 ^ k ∣ p + 1 := pow_padicValNat_dvd
      have hk1 : 1 ≤ k := by
        have : 2 ∣ p + 1 := by
          rw [← even_iff_two_dvd]; exact hp.add_one
        exact one_le_padicValNat_of_dvd (by omega) this
      have hnk : ¬ 2 ^ (k + 1) ∣ p + 1 := pow_succ_padicValNat_not_dvd (by omega)
      have hsq : p ^ 2 ≡ 1 [MOD 2 ^ (k + 1)] := by
        have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
        refine ((Nat.modEq_iff_dvd' h1).mpr ?_).symm
        have : p ^ 2 - 1 = (p + 1) * (p - 1) := by
          have := Nat.sq_sub_sq p 1
          rw [one_pow] at this
          rw [this]
        rw [this, pow_succ]
        refine Nat.mul_dvd_mul hk ?_
        obtain ⟨r, rfl⟩ := hp
        simp
      have hpe : p ^ (2 * t + 1) ≡ p [MOD 2 ^ (k + 1)] := by
        rw [pow_succ p (2 * t), pow_mul]
        have := (hsq.pow t).mul_right p
        simpa using this
      have hne : p ^ (2 * t + 1) + 1 ≠ 0 := by omega
      by_contra hc
      push Not at hc
      have : 2 ^ (k + 1) ∣ p ^ (2 * t + 1) + 1 := (padicValNat_dvd_iff_le hne).mpr hc
      exact hnk ((Nat.ModEq.dvd_iff (hpe.add_right 1) (dvd_refl _)).mp this)
    · -- p odd, e even
      have he' : Even e := Nat.not_odd_iff_even.mp he
      obtain ⟨t, rfl⟩ := he'
      have hne : p ^ (t + t) + 1 ≠ 0 := by omega
      by_contra hc
      push Not at hc
      have h4 : 2 ^ 2 ∣ p ^ (t + t) + 1 := (padicValNat_dvd_iff_le hne).mpr (by omega)
      have hx : Odd (p ^ t) := hp.pow
      obtain ⟨r, hr⟩ := hx
      have : p ^ (t + t) = (2 * r + 1) * (2 * r + 1) := by rw [pow_add, hr]
      rw [this] at h4
      have : (2 * r + 1) * (2 * r + 1) + 1 = 4 * (r * r + r) + 2 := by ring
      rw [this] at h4
      omega


end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R3.H1
  exact T3.v2_one
