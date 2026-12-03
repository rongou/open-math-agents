import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1
import Mathlib

open scoped Classical BigOperators

-- Credit: @adammcarter (unitary divisor product helpers from R1)
private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private lemma sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

private lemma sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

private lemma factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

private lemma sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

private lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm


private lemma pow_even_mod_three {p : ℕ} (hp3 : p % 3 = 2) : ∀ m : ℕ, p ^ (2 * m) % 3 = 1
  | 0 => by simp
  | m + 1 => by
    have hstep : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [hstep, pow_succ, pow_succ, Nat.mul_mod, Nat.mul_mod (p ^ (2 * m)), pow_even_mod_three hp3 m, hp3]

private lemma pow_mod_three_eq_one {p : ℕ} (hp3 : p % 3 = 1) : ∀ e : ℕ, p ^ e % 3 = 1
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ, Nat.mul_mod, pow_mod_three_eq_one hp3 e, hp3]

private lemma prod_mod_three_eq_one {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ x ∈ s, f x % 3 = 1) : (∏ x ∈ s, f x) % 3 = 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons, Nat.mul_mod, hf a (Finset.mem_cons_self a s),
      ih (fun x hx => hf x (Finset.mem_cons.mpr (Or.inr hx)))]

private lemma exists_mod3_eq_two_prime_dvd {d : ℕ} (hd3 : d % 3 = 2) :
    ∃ r ∈ d.primeFactors, r % 3 = 2 := by
  have hd0 : d ≠ 0 := by
    intro h0
    subst h0
    simp at hd3
  have hnd3 : ¬ 3 ∣ d := by
    rintro ⟨k, hk⟩
    omega
  by_contra hno
  have hall1 : ∀ r ∈ d.primeFactors, (r ^ d.factorization r) % 3 = 1 := by
    intro r hr_mem
    have hr_dvd : r ∣ d := Nat.dvd_of_mem_primeFactors hr_mem
    have hr_nd3 : ¬ 3 ∣ r := fun h3r => hnd3 (h3r.trans hr_dvd)
    have hr_ne2 : r % 3 ≠ 2 := fun h2 => hno ⟨r, hr_mem, h2⟩
    have hr_1 : r % 3 = 1 := by
      have hr0 : r % 3 ≠ 0 := fun h0 => hr_nd3 ⟨r / 3, by omega⟩
      omega
    exact pow_mod_three_eq_one hr_1 (d.factorization r)
  have hprod1 : (∏ r ∈ d.primeFactors, r ^ d.factorization r) % 3 = 1 :=
    prod_mod_three_eq_one hall1
  rw [prod_primeFactors_pow_self hd0] at hprod1
  omega

private lemma card_dvd_shift_le {a c w : ℕ} {S : Finset ℕ} (hc : Odd c) (hw : w.Prime) (hw2 : w ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (S.filter (fun q => w ∣ 1 + q)).card ≤ c.factorization w + 1 := by
  let u := ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
  let P_S := ∏ p ∈ S, p
  have hu0 : u ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hsh0 : (∏ p ∈ S, (1 + p)) ≠ 0 := (Finset.prod_pos (fun _ _ => by positivity)).ne'
  have hPS0 : P_S ≠ 0 := (Finset.prod_pos (fun p hp => (hS p hp).1.pos)).ne'
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h1_le : ∀ q ∈ S.filter (fun q => w ∣ 1 + q), 1 ≤ (1 + q).factorization w := by
    intro q hq
    have hd : w ^ 1 ∣ 1 + q := by simpa only [pow_one] using (Finset.mem_filter.mp hq).2
    exact (hw.pow_dvd_iff_le_factorization (by positivity)).mp hd
  have hcard_le : (S.filter (fun q => w ∣ 1 + q)).card ≤ (∏ q ∈ S, (1 + q)).factorization w := by
    calc (S.filter (fun q => w ∣ 1 + q)).card
        = ∑ _q ∈ S.filter (fun q => w ∣ 1 + q), 1 := by simp
      _ ≤ ∑ q ∈ S.filter (fun q => w ∣ 1 + q), (1 + q).factorization w := Finset.sum_le_sum h1_le
      _ ≤ ∑ q ∈ S, (1 + q).factorization w := Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
      _ = (∏ q ∈ S, (1 + q)).factorization w := by
          rw [← Nat.factorization_prod_apply (fun _ _ => by positivity)]
  have hlhs_le : (∏ q ∈ S, (1 + q)).factorization w ≤ ((2 * (2 ^ a * c)) * P_S).factorization w := by
    have hmul : (u * ∏ q ∈ S, (1 + q)).factorization w =
        u.factorization w + (∏ q ∈ S, (1 + q)).factorization w := by
      rw [Nat.factorization_mul hu0 hsh0, Finsupp.add_apply]
    change _ ≤ ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization w
    rw [← hbal, hmul]
    omega
  have h2ac : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by rw [pow_succ']; ring
  have hrhs_eq : ((2 * (2 ^ a * c)) * P_S).factorization w = c.factorization w + P_S.factorization w := by
    rw [h2ac, Nat.factorization_mul (by positivity) hPS0,
      Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg (Ne.symm hw2), zero_add]
  have hsq : Squarefree P_S :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hne =>
        Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS x hx).1 (hS y hy).1).mpr hne))
      (fun x hx => (hS x hx).1.squarefree)
  have hPS_le1 : P_S.factorization w ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ P_S.factorization w := by omega
    have hw2_dvd : w * w ∣ P_S := by
      simpa only [pow_two] using (hw.pow_dvd_iff_le_factorization hPS0).mpr hge2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq w hw) hw2_dvd
  omega

private lemma unique_shift_parent_S {a c r x y : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hrS : r ∈ S) (hr2 : r ≠ 2) (hx : x ∈ S) (hy : y ∈ S)
    (hrx : r ∣ 1 + x) (hry : r ∣ 1 + y) : x = y := by
  by_contra hne
  obtain ⟨hr_prime, hr_ndvd⟩ := hS r hrS
  have hcop2 : r.Coprime 2 := (Nat.coprime_primes hr_prime Nat.prime_two).mpr hr2
  have hcop_b : r.Coprime (2 ^ a * c) := hr_prime.coprime_iff_not_dvd.mpr hr_ndvd
  have hcop : (r ^ 2).Coprime (2 * (2 ^ a * c)) := (hcop2.mul_right hcop_b).pow_left 2
  have hsub : ({x, y} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hx, hy]
  have hr2_prod : r ^ 2 ∣ ∏ p ∈ S, (1 + p) :=
    (by simpa only [pow_two] using Nat.mul_dvd_mul hrx hry : r ^ 2 ∣ (1 + x) * (1 + y)).trans
      (by simpa [hne] using Finset.prod_dvd_prod_of_subset ({x, y} : Finset ℕ) S (fun p => 1 + p) hsub)
  have hr2_lhs : r ^ 2 ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact hr2_prod.mul_left _
  have hr2_PS : r * r ∣ ∏ p ∈ S, p := by
    simpa only [pow_two] using hcop.dvd_of_dvd_mul_left hr2_lhs
  have hsq : Squarefree (∏ p ∈ S, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun u hu v hv huv =>
        Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS u hu).1 (hS v hv).1).mpr huv))
      (fun u hu => (hS u hu).1.squarefree)
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq r hr_prime) hr2_PS

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro a c S hc hS hbal
    let W := insert 3 (c.primeFactors.erase 2)
    let Bad := S.filter (fun q => 3 < q ∧
      ((1 + q).factorization 2 % 2 = 0 ∨ ∃ w ∈ W, w ∣ 1 + q))
    let E := S.filter (fun q => 3 < q ∧ (1 + q).factorization 2 % 2 = 0 ∧ ∀ w ∈ W, ¬ w ∣ 1 + q)
    have hsub_Bad : Bad ⊆ E ∪ W.biUnion (fun w => S.filter (fun q => w ∣ 1 + q)) := by
      intro q hq
      obtain ⟨hqS, hq3, hcond⟩ := Finset.mem_filter.mp hq
      by_cases hex : ∃ w ∈ W, w ∣ 1 + q
      · obtain ⟨w, hwW, hwq⟩ := hex
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_filter.mpr ⟨hqS, hwq⟩⟩)
      · have hall : ∀ w ∈ W, ¬ w ∣ 1 + q := fun w hw h => hex ⟨w, hw, h⟩
        rcases hcond with hev | hex2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, hq3, hev, hall⟩)
        · exact absurd hex2 hex
    have hW_card : (W.biUnion (fun w => S.filter (fun q => w ∣ 1 + q))).card ≤
        (c.factorization 3 + 1) + ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1) := by
      have hbi : (W.biUnion (fun w => S.filter (fun q => w ∣ 1 + q))).card ≤
          ∑ w ∈ W, (c.factorization w + 1) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w hwW => ?_)
        rcases Finset.mem_insert.mp hwW with rfl | hw_mem
        · exact card_dvd_shift_le hc (by decide) (by decide) hS hbal
        · obtain ⟨hw2, hwp⟩ := Finset.mem_erase.mp hw_mem
          exact card_dvd_shift_le hc (Nat.prime_of_mem_primeFactors hwp) hw2 hS hbal
      have hsum_ins : ∑ w ∈ W, (c.factorization w + 1) ≤
          (c.factorization 3 + 1) + ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1) := by
        dsimp only [W]
        by_cases h3 : 3 ∈ c.primeFactors.erase 2
        · rw [Finset.insert_eq_of_mem h3]
          omega
        · rw [Finset.sum_insert h3]
      exact hbi.trans hsum_ins
    have hex_wit : ∀ q ∈ E, ∃ r ∈ S.filter (fun x => 3 ∣ 1 + x), r ≠ 2 ∧ r ∣ 1 + q := by
      intro q hqE
      obtain ⟨hqS, hq3, hev, hallW⟩ := Finset.mem_filter.mp hqE
      have hq_prime : q.Prime := (hS q hqS).1
      have hnd3_1q : ¬ 3 ∣ 1 + q := hallW 3 (Finset.mem_insert_self 3 _)
      have hnd3_q : ¬ 3 ∣ q := fun h3q => by
        have heq := (hq_prime.dvd_iff_eq (by decide)).mp h3q
        omega
      have h1q_mod3 : (1 + q) % 3 = 2 := by
        have h1 : q % 3 ≠ 0 := fun h => hnd3_q ⟨q / 3, by omega⟩
        have h2 : (1 + q) % 3 ≠ 0 := fun h => hnd3_1q ⟨(1 + q) / 3, by omega⟩
        omega
      let m := (1 + q).factorization 2 / 2
      have hm_eq : (1 + q).factorization 2 = 2 * m := by omega
      let d := ordCompl[2] (1 + q)
      have hd_eq : 2 ^ (2 * m) * d = 1 + q := by
        rw [← hm_eq]
        exact Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      have hpow3 : 2 ^ (2 * m) % 3 = 1 := pow_even_mod_three (by decide) m
      have hd3 : d % 3 = 2 := by
        have hmod := congrArg (· % 3) hd_eq
        rw [Nat.mul_mod, hpow3, h1q_mod3] at hmod
        omega
      obtain ⟨r, hr_mem, hr_mod3⟩ := exists_mod3_eq_two_prime_dvd hd3
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
      have hr_d : r ∣ d := Nat.dvd_of_mem_primeFactors hr_mem
      have hr_1q : r ∣ 1 + q := hr_d.trans (Nat.ordCompl_dvd (1 + q) 2)
      have hr2 : r ≠ 2 := fun h2 =>
        Nat.not_dvd_ordCompl Nat.prime_two (by positivity) (h2 ▸ hr_d)
      have hr_rhs : r ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
        rw [← hbal]
        exact (hr_1q.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hqS)).mul_left _
      have hrS : r ∈ S := by
        rcases hr_prime.dvd_mul.mp hr_rhs with hr_2ac | hr_PS
        · have h2ac : 2 * (2 ^ a * c) = 2 ^ (a + 1) * c := by rw [pow_succ']; ring
          rw [h2ac] at hr_2ac
          rcases hr_prime.dvd_mul.mp hr_2ac with hr_pow | hr_c
          · have hr_dvd2 : r ∣ 2 := hr_prime.dvd_of_dvd_pow hr_pow
            exact absurd ((Nat.prime_two.dvd_iff_eq hr_prime.ne_one).mp hr_dvd2).symm hr2
          · have hrW : r ∈ W := Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr_prime, hr_c, hc.pos.ne'⟩⟩)
            exact absurd hr_1q (hallW r hrW)
        · obtain ⟨p, hpS, hrp⟩ := (hr_prime.prime.dvd_finsetProd_iff _).mp hr_PS
          have heq : p = r := ((hS p hpS).1.dvd_iff_eq hr_prime.ne_one).mp hrp
          rwa [← heq]
      have h3_1r : 3 ∣ 1 + r := ⟨(1 + r) / 3, by omega⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨hrS, h3_1r⟩, hr2, hr_1q⟩
    let φ : ℕ → ℕ := fun q => if hq : q ∈ E then Classical.choose (hex_wit q hq) else 0
    have hmaps : Set.MapsTo φ ↑E ↑(S.filter (fun x => 3 ∣ 1 + x)) := by
      intro q hq
      have hqE : q ∈ E := hq
      simp only [Finset.mem_coe, φ, dif_pos hqE]
      exact (Classical.choose_spec (hex_wit q hqE)).1
    have hinj : Set.InjOn φ ↑E := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hq₁E : q₁ ∈ E := hq₁
      have hq₂E : q₂ ∈ E := hq₂
      simp only [φ, dif_pos hq₁E, dif_pos hq₂E] at heq
      obtain ⟨hφ₁, hr2₁, hd₁⟩ := Classical.choose_spec (hex_wit q₁ hq₁E)
      obtain ⟨_, _, hd₂⟩ := Classical.choose_spec (hex_wit q₂ hq₂E)
      rw [← heq] at hd₂
      exact unique_shift_parent_S hS hbal (Finset.mem_filter.mp hφ₁).1 hr2₁
        (Finset.mem_filter.mp hq₁E).1 (Finset.mem_filter.mp hq₂E).1 hd₁ hd₂
    have hE_card : E.card ≤ c.factorization 3 + 1 :=
      (Finset.card_le_card_of_injOn φ hmaps hinj).trans
        (card_dvd_shift_le hc (by decide) (by decide) hS hbal)
    have hBad_le : Bad.card ≤ E.card + (W.biUnion (fun w => S.filter (fun q => w ∣ 1 + q))).card :=
      (Finset.card_le_card hsub_Bad).trans (Finset.card_union_le _ _)
    change Bad.card ≤ 2 * (c.factorization 3 + 1) + ∑ w ∈ c.primeFactors.erase 2, (c.factorization w + 1)
    omega
  · intro q r s hq hr hs hq3 hr3 hrs hr_dvd hs_dvd
    obtain ⟨kq, hkq⟩ := hq.odd_of_ne_two (by omega)
    have h2_dvd : 2 ∣ 1 + q := ⟨kq + 1, by omega⟩
    have hc_2r : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
    have h2r_dvd : 2 * r ∣ 1 + q := hc_2r.mul_dvd_of_dvd_of_dvd h2_dvd hr_dvd
    have hc_2r_s : Nat.Coprime (2 * r) s :=
      ((Nat.coprime_primes Nat.prime_two hs).mpr (by omega)).mul_left
        ((Nat.coprime_primes hr hs).mpr (by omega))
    have h2rs_dvd : 2 * r * s ∣ 1 + q := hc_2r_s.mul_dvd_of_dvd_of_dvd h2r_dvd hs_dvd
    have h2rs_le : 2 * r * s ≤ 1 + q := Nat.le_of_dvd (by omega) h2rs_dvd
    obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (by omega)
    obtain ⟨ks, hks⟩ := hs.odd_of_ne_two (by omega)
    have hr2_le_s : r + 2 ≤ s := by omega
    calc 2 * r * (r + 2) ≤ 2 * r * s := Nat.mul_le_mul_left (2 * r) hr2_le_s
      _ ≤ 1 + q := h2rs_le
