import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R3.H2.R1.H3
-- Credit: @quenzburn

open Finset

namespace T3


lemma mod3 (p e : ℕ) : (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  have key : ∀ k, (1 + p ^ k) % 3 = (1 + (p % 3) ^ k % 3) % 3 := by
    intro k; rw [Nat.add_mod, Nat.pow_mod]
  have h4 : ∀ k, 4 ^ k % 3 = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero, key, hp, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, h4]
  · rintro (hp | ⟨hp, k, rfl⟩) <;> rw [Nat.dvd_iff_mod_eq_zero, key, hp]
    · simp
    · rw [← two_mul, pow_mul]; norm_num [h4]

lemma card_mod3 (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  rw [Nat.factorization_prod (fun p _ => by omega), Finset.sum_apply', card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro p _
  split_ifs with h
  · exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).1 ((mod3 p (e p)).1 h)
  · exact Nat.zero_le _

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

lemma v2_two (p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 4 = 3) (he : Odd e) :
    2 ≤ (1 + p ^ e).factorization 2 := by
  have hm : p ^ e % 4 = 3 := by
    obtain ⟨k, rfl⟩ := he
    have := pow_mod4 p (2 * k) (hp.eq_two_or_odd'.resolve_left h2) (Or.inl (even_two_mul k))
    rw [pow_succ, Nat.mul_mod, this, h3]
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 (by norm_num; omega)

lemma two_pow_odd (a : ℕ) (ha : 1 ≤ a) : (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  have ho : Odd (2 ^ a + 1) := Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, ho⟩
  rw [add_comm, ← even_iff_two_dvd, Nat.not_even_iff_odd]; exact ho

lemma cop (p e : ℕ) : Nat.Coprime (1 + p ^ e) (p ^ e) := by
  rw [Nat.coprime_add_self_left]; exact Nat.coprime_one_left _

lemma minpr (a p r : ℕ) (ha : 1 ≤ a) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hd : p * r ∣ 2 ^ a + 1) : 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1 := by
  have ho : Odd (2 ^ a + 1) := Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 (dvd_trans (dvd_mul_right 2 r) hd))
  have hr2 : r ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 (dvd_trans (dvd_mul_left 2 p) hd))
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle := Nat.le_of_dvd (by positivity) hd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases Nat.lt_or_gt_of_ne hpr with h | h
  · rw [min_eq_left h.le]; nlinarith
  · rw [min_eq_right h.le]; nlinarith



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

lemma v2_lt (n : ℕ) (hn : 0 < n) (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.factorization 2 < n / 2 ^ n.factorization 2 := by
  have hd := dvd_m n hn h
  have hm : 0 < n / 2 ^ n.factorization 2 :=
    Nat.div_pos (Nat.ordProj_le 2 hn.ne') (by positivity)
  have := Nat.le_of_dvd hm hd
  have := Nat.lt_two_pow_self (n := n.factorization 2)
  omega

lemma v2_two' (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 4 = 3) :
    2 ≤ (1 + p).factorization 2 :=
  (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 (by norm_num; omega)

lemma S_ne2 (c a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    ∀ p ∈ S, p ≠ 2 := by
  rintro p hp rfl
  exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)

lemma csa_v2 (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (h : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 +
      ∑ p ∈ S, (1 + p).factorization 2 = a + 1 := by
  have hne := S_ne2 c a S ha hS
  have hc0 : c ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hc) ⟨0, rfl⟩
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    prod_ne_zero_iff.2 fun q _ => by omega
  have hX : (∏ p ∈ S, (1 + p)) ≠ 0 := prod_ne_zero_iff.2 fun q _ => by omega
  have hY : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun q hq => (hS q hq).1.ne_zero
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hc)
  have hY2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun q hq => (hS q hq).1.ne_zero), Finset.sum_apply']
    apply sum_eq_zero
    intro q hq
    rw [(hS q hq).1.factorization, Finsupp.single_apply, if_neg (hne q hq)]
  have hR : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (by positivity) hY, Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_mul (by positivity) hc0]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one, hc2, hY2]
    ring
  have hL : ((∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p))).factorization 2 =
      (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 +
      ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [Nat.factorization_mul hu hX, Finsupp.add_apply,
      Nat.factorization_prod (S := S) (g := fun p => 1 + p) (fun p _ => by omega), Finset.sum_apply']
  rw [← hL, h, hR]

lemma csa_card (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (h : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 := by
  have hv := csa_v2 c a S hc ha hS h
  have hne := S_ne2 c a S ha hS
  have : (S.filter (fun p => p % 4 = 3)).card + S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hp' := (hS p hp).1
    have h1 : 1 ≤ (1 + p).factorization 2 := by
      have ho : Odd p := hp'.eq_two_or_odd'.resolve_left (hne p hp)
      apply (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).1
      rw [← even_iff_two_dvd]; exact odd_one.add_odd ho
    split_ifs with h3
    · have := v2_two' p hp' (hne p hp) h3; omega
    · omega
  omega

lemma csa_card' (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (h : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) : S.card ≤ a + 1 := by
  have := csa_card c a S hc ha hS h; omega

lemma csa_dvd (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (h : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) * (∏ p ∈ S, (1 + p)) =
      (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) : 2 ^ a + 1 ∣ c * (∏ p ∈ S, p) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.2 hc) ⟨0, rfl⟩
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hc)
  have hb2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, hc2]; ring
  have h2P : 2 ∈ (2 ^ a * c).primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two,
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, by positivity⟩
  rw [← mul_prod_erase _ _ h2P, hb2] at h
  have hd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    refine ⟨(∏ x ∈ (2 ^ a * c).primeFactors.erase 2, (1 + x ^ (2 ^ a * c).factorization x)) *
      ∏ p ∈ S, (1 + p), ?_⟩
    have e : 2 ^ (a + 1) * (c * ∏ p ∈ S, p) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by ring
    rw [e, ← h, add_comm (2 ^ a) 1]; ring
  apply Nat.Coprime.dvd_of_dvd_mul_left _ hd
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, ← even_iff_two_dvd,
    Nat.not_even_iff_odd]
  exact Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)


lemma ord_neg (P r d : ℕ) (hP : P.Prime) (hd : 0 < d) (ho : orderOf (r : ZMod P) = 2 * d) :
    P ∣ r ^ d + 1 := by
  have := Fact.mk hP
  have h1 : ((r : ZMod P) ^ d) * ((r : ZMod P) ^ d) = 1 := by
    rw [← pow_add, ← two_mul, ← ho, pow_orderOf_eq_one]
  have h2 : (r : ZMod P) ^ d ≠ 1 := pow_ne_one_of_lt_orderOf hd.ne' (by omega)
  have h3 := (mul_self_eq_one_iff.1 h1).resolve_left h2
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h3]; ring

lemma closure_aux (n : ℕ) (hn : 0 < n) (hq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (q : ℕ) (hqm : q ∈ n.primeFactors) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ 1 + q ^ n.factorization q) : r ∈ n.primeFactors.erase 2 := by
  have h1 : r ∣ 2 * n := by rw [← hq]; exact dvd_trans hd (dvd_prod_of_mem _ hqm)
  rcases (Nat.Prime.dvd_mul hr).1 h1 with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h) hr2
  · exact mem_erase.2 ⟨hr2, Nat.mem_primeFactors.2 ⟨hr, h, hn.ne'⟩⟩
lemma closure (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → p + 1 ∣ 2 * n) ∧
    (∀ p ∈ n.primeFactors.erase 2, n.factorization p = 1 → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      r ∈ n.primeFactors.erase 2) ∧
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ n.factorization q →
      r ∈ n.primeFactors.erase 2) := by
  obtain ⟨hn, hq⟩ := (iup_iff n).1 h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp he
    have := dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) (mem_of_mem_erase hp)
    rw [hq] at this
    simpa [he, add_comm] using this
  · intro p hp he r hr hr2 hd
    exact closure_aux n hn hq p (mem_of_mem_erase hp) r hr hr2 (by rw [he, pow_one, add_comm]; exact hd)
  · intro q hqm r hr hr2 hd
    exact closure_aux n hn hq q (mem_of_mem_erase hqm) r hr hr2 hd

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

theorem card_root (m k : ℕ) (hm : 0 < m) (s : Finset ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ p ∣ m ∧ m < p ^ k) : s.card ≤ k := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  by_contra hc
  push Not at hc
  have hP : (∏ p ∈ s, p) ∣ m :=
    Finset.prod_primes_dvd m (fun a ha => (h a ha).1.prime) (fun a ha => (h a ha).2.1)
  have hPle : (∏ p ∈ s, p) ≤ m := Nat.le_of_dvd hm hP
  have h1 : (∏ _p ∈ s, m) < ∏ p ∈ s, p ^ k :=
    Finset.prod_lt_prod_of_nonempty (fun i hi => hm) (fun i hi => (h i hi).2.2) hne
  rw [Finset.prod_const, Finset.prod_pow] at h1
  have h2 : (∏ p ∈ s, p) ^ k ≤ m ^ k := Nat.pow_le_pow_left hPle k
  have h3 : m ^ s.card < m ^ k := lt_of_lt_of_le h1 h2
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have : m = 1 := by omega
    subst this; simp at h3
  · have := (Nat.pow_lt_pow_iff_right (by omega : 1 < m)).mp h3
    omega

theorem mers_eq (q : ℕ) (h : ordCompl[2] (1 + q) = 1) :
    2 ^ ((1 + q).factorization 2) = 1 + q := by
  have := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [h, mul_one] at this
  exact this

theorem mers1 (q : ℕ) (hq : q.Prime) (h3 : 3 < q) (h : ordCompl[2] (1 + q) = 1) :
    3 ≤ (1 + q).factorization 2 ∧ Nat.Prime ((1 + q).factorization 2) := by
  have he := mers_eq q h
  set k := (1 + q).factorization 2
  have hk3 : 3 ≤ k := by
    by_contra hc
    push Not at hc
    have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hk3, ?_⟩
  have hq' : (2 ^ k - 1).Prime := by
    have : 2 ^ k - 1 = q := by omega
    rw [this]; exact hq
  exact (Nat.prime_of_pow_sub_one_prime (by omega) hq').2

theorem mod12 (j : ℕ) (hj : 1 ≤ j) : 4 ^ j % 12 = 4 := by
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · rw [pow_succ, Nat.mul_mod, ih hn]

theorem mers2 (q a : ℕ) (hq : q.Prime) (h3 : 3 < q) (h : ordCompl[2] (1 + q) = 1) :
    7 ≤ q ∧ q % 24 = 7 ∧ ¬ q ∣ 2 ^ a + 1 := by
  obtain ⟨hk3, hkp⟩ := mers1 q hq h3 h
  have he := mers_eq q h
  set k := (1 + q).factorization 2
  have hodd : Odd k := hkp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hodd
  have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
  refine ⟨by omega, ?_, ?_⟩
  · have hm := mod12 j (by omega)
    have : 2 ^ k = 2 * 4 ^ j := by
      rw [hj, pow_succ, mul_comm, pow_mul]; norm_num
    omega
  · intro hd
    have hmod : 2 ^ k ≡ 1 [MOD q] := by
      have : 2 ^ k = q + 1 := by omega
      rw [this]; exact (Nat.add_modEq_left)
    have h2a : 2 ^ a ≡ 2 ^ (a % k) [MOD q] := by
      conv_lhs => rw [← Nat.div_add_mod a k, pow_add, pow_mul]
      have := (hmod.pow (a / k)).mul_right (2 ^ (a % k))
      simpa using this
    have hd2 : q ∣ 2 ^ (a % k) + 1 := by
      exact (Nat.ModEq.dvd_iff (h2a.add_right 1) (dvd_refl q)).mp hd
    have hlt : a % k < k := Nat.mod_lt _ (by omega)
    have hle : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : 4 ≤ 2 ^ (k - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have := Nat.le_of_dvd (by positivity) hd2
    omega



theorem dec6 (k n : ℕ) (hn : 0 < n) (hd : 6 ^ k ∣ n) :
    ∃ a b m : ℕ, k ≤ a ∧ k ≤ b ∧ 0 < m ∧ Nat.Coprime m 6 ∧ n = 2 ^ a * 3 ^ b * m := by
  have h2 := Nat.ordProj_mul_ordCompl_eq_self n 2
  set n1 := ordCompl[2] n with hn1
  have hn1z : n1 ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; omega
  have h3 := Nat.ordProj_mul_ordCompl_eq_self n1 3
  set m := ordCompl[3] n1 with hm
  have hmz : m ≠ 0 := by
    intro h; rw [h, mul_zero] at h3; exact hn1z h3.symm
  have c2 : Nat.Coprime 2 n1 := Nat.coprime_ordCompl Nat.prime_two (by omega)
  have c3 : Nat.Coprime 3 m := Nat.coprime_ordCompl Nat.prime_three hn1z
  have c2m : Nat.Coprime 2 m := Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ h3) c2
  refine ⟨n.factorization 2, n1.factorization 3, m, ?_, ?_, Nat.pos_of_ne_zero hmz, ?_, ?_⟩
  · have : 2 ^ k ∣ n := dvd_trans (pow_dvd_pow_of_dvd (by norm_num) k) hd
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp this
  · have h3n : 3 ^ k ∣ n := dvd_trans (pow_dvd_pow_of_dvd (by norm_num) k) hd
    have hc : Nat.Coprime (3 ^ k) (2 ^ n.factorization 2) :=
      Nat.Coprime.pow _ _ (by norm_num)
    have : 3 ^ k ∣ n1 := by
      rw [← h2] at h3n
      exact hc.dvd_of_dvd_mul_left h3n
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hn1z).mp this
  · have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this]
    exact Nat.Coprime.mul_right c2m.symm c3.symm
  · rw [mul_assoc, h3, h2]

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

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R3_H2_R1.H3
  exact T3.card_le
