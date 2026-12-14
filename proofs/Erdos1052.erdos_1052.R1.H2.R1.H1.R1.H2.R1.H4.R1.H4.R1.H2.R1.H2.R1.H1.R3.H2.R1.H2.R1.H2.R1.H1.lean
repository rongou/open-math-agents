import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Aurifeuillean factorization obstruction for Erdős 1052

Proves `H1` of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R3.H2.R1.H2.R1.H2_R1`.
-/

open scoped BigOperators

namespace Aurif1052

private lemma prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.prod_factorization_pow_eq_self hn

private lemma sigmaStar_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsum_ins : ∑ i ∈ insert n (Erdos1052.properUnitaryDivisors n), i = 2 * n := by
    rw [Finset.sum_insert hnotmem, hn.1, two_mul]
  rw [← hsum_ins, Finset.prod_one_add]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hprod_eq : (∏ p ∈ S, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) = n := by
      rw [mul_comm, Finset.prod_sdiff hS, prod_primeFactors_pow hn0]
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := ⟨_, hprod_eq.symm⟩
    have hpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
      Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
    have hle : ∏ p ∈ S, p ^ n.factorization p ≤ n := Nat.le_of_dvd hn.2 hdvd
    by_cases heq : ∏ p ∈ S, p ^ n.factorization p = n
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hpos, lt_of_le_of_ne hle heq⟩, hdvd, ?_⟩
      have hdiv : n / (∏ p ∈ S, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_right hpos hprod_eq.symm
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hS hp)
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((Nat.coprime_primes hp' hq').mpr hne).pow _ _
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_powerset] at hS₁ hS₂
    ext p
    have hmem : ∀ {S : Finset ℕ}, S ⊆ n.primeFactors →
        (p ∈ S ↔ p.Prime ∧ p ∣ ∏ q ∈ S, q ^ n.factorization q) := by
      intro S hS
      constructor
      · intro hp
        have hp' := Nat.prime_of_mem_primeFactors (hS hp)
        have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp' hn0
          (Nat.dvd_of_mem_primeFactors (hS hp))
        exact ⟨hp', dvd_trans (dvd_pow_self p hpos.ne') (Finset.dvd_prod_of_mem _ hp)⟩
      · rintro ⟨hp', hdvd⟩
        rw [hp'.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨q, hq, hdq⟩ := hdvd
        have hq' := Nat.prime_of_mem_primeFactors (hS hq)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hp' hq').mp (hp'.dvd_of_dvd_pow hdq)
        exact this ▸ hq
    rw [hmem hS₁, heq, ← hmem hS₂]
  · intro d hd
    have hspec : 0 < d ∧ d ∣ n ∧ d.Coprime (n / d) := by
      rcases Finset.mem_insert.mp hd with hdn | hd'
      · rw [hdn]
        exact ⟨hn.2, dvd_refl n, by rw [Nat.div_self hn.2]; exact Nat.coprime_one_right n⟩
      · simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd'
        exact ⟨hd'.1.1, hd'.2.1, hd'.2.2⟩
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hspec.2.1 hn0), ?_⟩
    have heq : ∏ p ∈ d.primeFactors, p ^ n.factorization p =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hnd : ¬ p ∣ n / d := fun h =>
        hp'.not_dvd_one (hspec.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hspec.2.1
      have hnd0 : n / d ≠ 0 := fun h => by rw [h, mul_zero] at hmul; exact hn0 hmul.symm
      have hf : n.factorization p = d.factorization p + (n / d).factorization p := by
        have h1 : n.factorization p = (d * (n / d)).factorization p := by rw [hmul]
        rw [h1, Nat.factorization_mul hspec.1.ne' hnd0, Finsupp.add_apply]
      have hz : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
      rw [hf, hz, add_zero]
    rw [heq, prod_primeFactors_pow hspec.1.ne']
  · intro _ _; rfl

private lemma dvd_two_mul_of_mem {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← sigmaStar_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

private lemma mul_dvd_two_mul_of_mem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  rw [← sigmaStar_eq_two_mul hn]
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x ^ n.factorization x) hsub
  rw [Finset.prod_pair hne] at hd
  exact hd

private lemma fac_eq_one_of_ne {n p : ℕ} (hn : n ≠ 0)
    (h41 : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 41)
    (hp : p.Prime) (hpd : p ∣ n) (hp2 : p ≠ 2) (hp41 : p ≠ 41) :
    n.factorization p = 1 := by
  have hge : 1 ≤ n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn hpd
  have hnot2 : ¬ p ^ 2 ∣ n := fun h => hp41 ((h41 p).mp ⟨hp, hp2, h⟩)
  have hlt : n.factorization p < 2 := by
    by_contra h
    exact hnot2 ((Nat.Prime.pow_dvd_iff_le_factorization hp hn).mpr (by omega))
  omega

private lemma succ_dvd_two_mul {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h41 : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 41)
    (hp : p.Prime) (hpd : p ∣ n) (hp2 : p ≠ 2) (hp41 : p ≠ 41) :
    p + 1 ∣ 2 * n := by
  have hf := fac_eq_one_of_ne hn.2.ne' h41 hp hpd hp2 hp41
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn.2.ne'⟩
  have hd := dvd_two_mul_of_mem hn hmem
  rw [hf, pow_one, add_comm] at hd
  exact hd

private lemma aurif_mul {l : ℕ} (hl : Odd l) :
    (2 ^ l + 1 - 2 ^ ((l + 1) / 2)) * (2 ^ l + 2 ^ ((l + 1) / 2) + 1) = 4 ^ l + 1 := by
  obtain ⟨k, rfl⟩ := hl
  have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [h1]
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_succ _)
  zify [hle]
  have h4 : (4 : ℤ) ^ (2 * k + 1) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have h2 : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1; omega
  rw [h4]
  linear_combination -h2

private lemma dvd_7_of_mod_3_eq_2 {k : ℕ} (hk : k % 3 = 2) :
    7 ∣ 4 ^ k + 2 ^ k + 1 := by
  have hz : ((4 ^ k + 2 ^ k + 1 : ℕ) : ZMod 7) = 0 := by
    push_cast
    have h43 : (4 : ZMod 7) ^ 3 = 1 := by decide
    have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
    rw [← Nat.div_add_mod k 3, hk, pow_add, pow_mul, h43, one_pow, one_mul,
      pow_add, pow_mul, h23, one_pow, one_mul]
    decide
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

private lemma dvd_73_of_mod_9 {k : ℕ} (hk : k % 9 = 3 ∨ k % 9 = 6) :
    73 ∣ 4 ^ k + 2 ^ k + 1 := by
  have hz : ((4 ^ k + 2 ^ k + 1 : ℕ) : ZMod 73) = 0 := by
    push_cast
    have h49 : (4 : ZMod 73) ^ 9 = 1 := by decide
    have h29 : (2 : ZMod 73) ^ 9 = 1 := by decide
    rw [← Nat.div_add_mod k 9, pow_add, pow_mul, h49, one_pow, one_mul,
      pow_add, pow_mul, h29, one_pow, one_mul]
    rcases hk with h | h <;> rw [h] <;> decide
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz

private lemma not_dvd_41_four_pow_add_one {l : ℕ} (hodd : l % 2 = 1) (h5 : l % 5 ≠ 0) :
    ¬ 41 ∣ 4 ^ l + 1 := by
  intro hd
  have hz : ((4 ^ l + 1 : ℕ) : ZMod 41) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have h410 : (4 : ZMod 41) ^ 10 = 1 := by decide
  rw [← Nat.div_add_mod l 10, pow_add, pow_mul, h410, one_pow, one_mul] at hz
  have hmod : l % 10 = 1 ∨ l % 10 = 3 ∨ l % 10 = 7 ∨ l % 10 = 9 := by omega
  rcases hmod with h | h | h | h <;> (rw [h] at hz; exact absurd hz (by decide))

private lemma zmod41_half_ne {l : ℕ} (hodd : l % 2 = 1) (h5 : l % 5 ≠ 0) :
    let L := 2 ^ l + 1 - 2 ^ ((l + 1) / 2)
    let M := 2 ^ l + 2 ^ ((l + 1) / 2) + 1
    (¬ 41 ∣ L + 1) ∧ (¬ 41 ∣ L + 5) ∧ (¬ 41 ∣ M + 1) ∧ (¬ 41 ∣ M + 5) := by
  have hle : 2 ^ ((l + 1) / 2) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h220 : (2 : ZMod 41) ^ 20 = 1 := by decide
  have h240 : (2 : ZMod 41) ^ 40 = 1 := by decide
  have h2l : (2 : ZMod 41) ^ l = (2 : ZMod 41) ^ (l % 40) := by
    nth_rw 1 [← Nat.div_add_mod l 40]
    rw [pow_add, pow_mul, h240, one_pow, one_mul]
  have h2h : (2 : ZMod 41) ^ ((l + 1) / 2) = (2 : ZMod 41) ^ (((l % 40) + 1) / 2) := by
    have hdiv : (l + 1) / 2 = 20 * (l / 40) + ((l % 40) + 1) / 2 := by omega
    rw [hdiv, pow_add, pow_mul, h220, one_pow, one_mul]
  have hL : ((2 ^ l + 1 - 2 ^ ((l + 1) / 2) : ℕ) : ZMod 41) =
      (2 : ZMod 41) ^ (l % 40) + 1 - (2 : ZMod 41) ^ (((l % 40) + 1) / 2) := by
    rw [Nat.cast_sub (le_trans hle (Nat.le_succ _))]
    push_cast
    rw [h2l, h2h]
  have hM : ((2 ^ l + 2 ^ ((l + 1) / 2) + 1 : ℕ) : ZMod 41) =
      (2 : ZMod 41) ^ (l % 40) + (2 : ZMod 41) ^ (((l % 40) + 1) / 2) + 1 := by
    push_cast
    rw [h2l, h2h]
  have hcheck : ∀ r : Fin 40, r.1 % 2 = 1 → r.1 % 5 ≠ 0 →
      let a := (2 : ZMod 41) ^ r.1
      let b := (2 : ZMod 41) ^ ((r.1 + 1) / 2)
      (a + 1 - b + 1 ≠ 0) ∧ (a + 1 - b + 5 ≠ 0) ∧ (a + b + 1 + 1 ≠ 0) ∧ (a + b + 1 + 5 ≠ 0) := by
    decide
  have hr := hcheck ⟨l % 40, Nat.mod_lt l (by norm_num)⟩ (by dsimp; omega) (by dsimp; omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hd
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_one, hL] at hz
    exact hr.1 hz
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, show ((5 : ℕ) : ZMod 41) = 5 from rfl, hL] at hz
    exact hr.2.1 hz
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_one, hM] at hz
    exact hr.2.2.1 hz
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, show ((5 : ℕ) : ZMod 41) = 5 from rfl, hM] at hz
    exact hr.2.2.2 hz

private lemma prim_prime_ge {l q : ℕ} (hl : l.Prime) (hl2 : 2 < l) (hq : q.Prime)
    (hq5 : q ≠ 5) (hdvd : q ∣ 4 ^ l + 1) : 4 * l + 1 ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq3 : q ≠ 3 := by
    rintro rfl
    have h4mod : 4 ^ l % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have : (4 ^ l + 1) % 3 = 2 := by omega
    have : (4 ^ l + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    omega
  have hpow : (2 : ZMod q) ^ (2 * l) = -1 := by
    have hz : ((4 ^ l + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have h4 : (4 : ZMod q) ^ l = (2 : ZMod q) ^ (2 * l) := by
      rw [pow_mul]; norm_num
    push_cast at hz
    rw [h4] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hpow4 : (2 : ZMod q) ^ (4 * l) = 1 := by
    rw [show 4 * l = 2 * l * 2 by ring, pow_mul, hpow]
    ring
  have hne1 : (2 : ZMod q) ^ (2 * l) ≠ 1 := by
    rw [hpow]
    intro heq
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -heq
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have := Nat.le_of_dvd (by norm_num) hq2'
    have := hq.two_le
    have hq2 : q = 2 := by omega
    subst hq2
    have : (4 ^ l + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.pow_mod]
      have : l ≠ 0 := by omega
      simp [zero_pow this]
    have : (4 ^ l + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    omega
  have hd4l : orderOf (2 : ZMod q) ∣ 4 * l := orderOf_dvd_of_pow_eq_one hpow4
  have hnd2l : ¬ orderOf (2 : ZMod q) ∣ 2 * l := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord : orderOf (2 : ZMod q) = 4 * l := by
    by_cases hld : l ∣ orderOf (2 : ZMod q)
    · obtain ⟨b, hb⟩ := hld
      have hb4 : b ∣ 4 := by
        rw [hb, mul_comm] at hd4l
        exact Nat.dvd_of_mul_dvd_mul_right hl.pos hd4l
      have hle : b ≤ 4 := Nat.le_of_dvd (by norm_num) hb4
      have hpos : 0 < b := Nat.pos_of_dvd_of_pos hb4 (by norm_num)
      interval_cases b
      · exact absurd (by rw [hb]; simp) hnd2l
      · exact absurd (by rw [hb]; exact ⟨1, by ring⟩) hnd2l
      · omega
      · omega
    · have hcop : Nat.Coprime (orderOf (2 : ZMod q)) l :=
        (hl.coprime_iff_not_dvd.mpr hld).symm
      have hd4 : orderOf (2 : ZMod q) ∣ 4 := hcop.dvd_of_dvd_mul_right hd4l
      have hle : orderOf (2 : ZMod q) ≤ 4 := Nat.le_of_dvd (by norm_num) hd4
      have hpos : 0 < orderOf (2 : ZMod q) := Nat.pos_of_dvd_of_pos hd4 (by norm_num)
      have heq4 : orderOf (2 : ZMod q) = 4 := by
        have hne1' : orderOf (2 : ZMod q) ≠ 1 := by
          intro h; rw [h] at hnd2l; exact hnd2l (one_dvd _)
        have hne2' : orderOf (2 : ZMod q) ≠ 2 := by
          intro h; rw [h] at hnd2l; exact hnd2l (dvd_mul_right 2 l)
        have hne3' : orderOf (2 : ZMod q) ≠ 3 := by
          intro h; rw [h] at hd4; norm_num at hd4
        omega
      have h16 : (2 : ZMod q) ^ 4 = 1 := by
        rw [← heq4]; exact pow_orderOf_eq_one _
      have h15 : q ∣ 15 := by
        have hz : ((15 : ℕ) : ZMod q) = 0 := by
          have h16' : ((16 : ℕ) : ZMod q) = 1 := by
            rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.cast_pow]
            simpa using h16
          have h151 : ((15 : ℕ) : ZMod q) + 1 = 1 := by
            rw [← Nat.cast_one, ← Nat.cast_add]; simpa using h16'
          linear_combination h151
        exact (ZMod.natCast_eq_zero_iff 15 q).mp hz
      have hle15 := Nat.le_of_dvd (by norm_num) h15
      have hge2 := hq.two_le
      interval_cases q <;> contradiction
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hq2'
    have := hq.two_le
    have hq2 : q = 2 := by omega
    subst hq2
    have : (4 ^ l + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.pow_mod]
      have : l ≠ 0 := by omega
      simp [zero_pow this]
    have : (4 ^ l + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    omega
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hdqm1 : 4 * l ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hflt
  have hq1pos : 0 < q - 1 := by have := hq.two_le; omega
  have hle : 4 * l ≤ q - 1 := Nat.le_of_dvd hq1pos hdqm1
  omega

end Aurif1052

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn h41 ha4 h13 l hlb hl hl127
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha_eq : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  have ha_pos : 0 < n.factorization 2 := by rw [← ha_eq]; omega
  have h2n : 2 ∣ n := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr ha_pos
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hb_odd : Odd (padicValNat 2 n / 2) := ⟨padicValNat 2 n / 4, by omega⟩
  have ha_mul : n.factorization 2 = 2 * (padicValNat 2 n / 2) := by rw [← ha_eq]; omega
  have h2a_dvd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    have := Aurif1052.dvd_two_mul_of_mem hn h2mem
    simpa [add_comm] using this
  have h4b_eq : 2 ^ n.factorization 2 + 1 = 4 ^ (padicValNat 2 n / 2) + 1 := by
    rw [ha_mul, pow_mul]; norm_num
  have h4l_dvd_4b : 4 ^ l + 1 ∣ 4 ^ (padicValNat 2 n / 2) + 1 := by
    obtain ⟨m, hm⟩ := hlb
    have hm_odd : Odd m := by
      rw [hm] at hb_odd
      exact (Nat.odd_mul.mp hb_odd).2
    rw [hm, pow_mul]
    simpa using hm_odd.nat_add_dvd_pow_add_pow (4 ^ l) 1
  have h4l_odd : Odd (4 ^ l + 1) := by
    have : 2 ∣ 4 ^ l := dvd_pow (by norm_num) hl.ne_zero
    obtain ⟨t, ht⟩ := this
    exact ⟨t, by omega⟩
  have h4l_dvd_n : 4 ^ l + 1 ∣ n := by
    have hcop : Nat.Coprime (4 ^ l + 1) 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2; obtain ⟨t, ht⟩ := h4l_odd; omega)
    exact hcop.dvd_of_dvd_mul_left (dvd_trans h4l_dvd_4b (h4b_eq ▸ h2a_dvd))
  have hl_odd : Odd l := hl.odd_of_ne_two (by omega)
  have hl_mod2 : l % 2 = 1 := by obtain ⟨t, ht⟩ := hl_odd; omega
  have haurif := Aurif1052.aurif_mul hl_odd
  have hM_dvd_n : 2 ^ l + 2 ^ ((l + 1) / 2) + 1 ∣ n :=
    dvd_trans ⟨_, by rw [mul_comm]; exact haurif.symm⟩ h4l_dvd_n
  constructor
  · -- Part 1: ¬ 9 ∣ (l - 1) / 2 → ¬ M.Prime
    intro h9 hMp
    set M := 2 ^ l + 2 ^ ((l + 1) / 2) + 1
    set k := (l - 1) / 2
    have hlk : l = 2 * k + 1 := by omega
    have hMgt : 41 < M := by
      have h64 : 64 ≤ 2 ^ l :=
        le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc 41 < 64 := by norm_num
        _ ≤ 2 ^ l := h64
        _ ≤ M := le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hM_succ : M + 1 = 2 * (4 ^ k + 2 ^ k + 1) := by
      have h1 : (l + 1) / 2 = k + 1 := by omega
      have h2l : 2 ^ l = 2 * 4 ^ k := by
        rw [hlk, pow_succ', pow_mul]; norm_num
      have h2k : 2 ^ ((l + 1) / 2) = 2 * 2 ^ k := by
        rw [h1, pow_succ']
      dsimp only [M]
      omega
    have hMmem : M ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hMp, hM_dvd_n, hn0⟩
    have hMfac : n.factorization M = 1 :=
      Aurif1052.fac_eq_one_of_ne hn0 h41 hMp hM_dvd_n (by omega) (by omega)
    have hk3_ne1 : k % 3 ≠ 1 := by
      intro h1
      have h3l : 3 ∣ l := by omega
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hl).mp h3l
      omega
    by_cases hk3 : k % 3 = 2
    · have h7M : 7 ∣ M + 1 := by
        rw [hM_succ]
        exact dvd_mul_of_dvd_right (Aurif1052.dvd_7_of_mod_3_eq_2 hk3) 2
      have h13mem : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hn0⟩
      have h13fac : n.factorization 13 = 1 :=
        Aurif1052.fac_eq_one_of_ne hn0 h41 (by decide) h13 (by norm_num) (by norm_num)
      have hmul := Aurif1052.mul_dvd_two_mul_of_mem hn h13mem hMmem (by omega)
      rw [h13fac, hMfac, pow_one, pow_one] at hmul
      have h72 : 7 ^ 2 ∣ 2 * n := by
        have h14 : 7 ∣ 1 + 13 := by norm_num
        have hM' : 7 ∣ 1 + M := by simpa [add_comm] using h7M
        have := mul_dvd_mul h14 hM'
        rw [← sq] at this
        exact dvd_trans this hmul
      have h72n : 7 ^ 2 ∣ n := (by decide : Nat.Coprime (7 ^ 2) 2).dvd_of_dvd_mul_left h72
      exact absurd ((h41 7).mp ⟨by decide, by norm_num, h72n⟩) (by norm_num)
    · have hk9 : k % 9 = 3 ∨ k % 9 = 6 := by
        have hnot0 : k % 9 ≠ 0 := fun h => h9 (Nat.dvd_of_mod_eq_zero h)
        omega
      have h73M : 73 ∣ M + 1 := by
        rw [hM_succ]
        exact dvd_mul_of_dvd_right (Aurif1052.dvd_73_of_mod_9 hk9) 2
      have hM2n : M + 1 ∣ 2 * n :=
        Aurif1052.succ_dvd_two_mul hn h41 hMp hM_dvd_n (by omega) (by omega)
      have h73n : 73 ∣ n :=
        (by decide : Nat.Coprime 73 2).dvd_of_dvd_mul_left (dvd_trans h73M hM2n)
      have h37n : 37 ∣ n := by
        have h74 := Aurif1052.succ_dvd_two_mul hn h41 (by decide) h73n (by norm_num) (by norm_num)
        exact (by decide : Nat.Coprime 37 2).dvd_of_dvd_mul_left (dvd_trans (by norm_num) h74)
      have h19n : 19 ∣ n := by
        have h38 := Aurif1052.succ_dvd_two_mul hn h41 (by decide) h37n (by norm_num) (by norm_num)
        exact (by decide : Nat.Coprime 19 2).dvd_of_dvd_mul_left (dvd_trans (by norm_num) h38)
      have h19mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h19n, hn0⟩
      have h19fac : n.factorization 19 = 1 :=
        Aurif1052.fac_eq_one_of_ne hn0 h41 (by decide) h19n (by norm_num) (by norm_num)
      have hmul := Aurif1052.mul_dvd_two_mul_of_mem hn h2mem h19mem (by norm_num)
      rw [h19fac, pow_one] at hmul
      have h5_2a : 5 ∣ 1 + 2 ^ n.factorization 2 := by
        rw [add_comm, h4b_eq]
        simpa using hb_odd.nat_add_dvd_pow_add_pow 4 1
      have h52 : 5 ^ 2 ∣ 2 * n := by
        have h5_20 : 5 ∣ 1 + 19 := by norm_num
        have := mul_dvd_mul h5_2a h5_20
        rw [← sq] at this
        exact dvd_trans this hmul
      have h52n : 5 ^ 2 ∣ n := (by decide : Nat.Coprime (5 ^ 2) 2).dvd_of_dvd_mul_left h52
      exact absurd ((h41 5).mp ⟨by decide, by norm_num, h52n⟩) (by norm_num)
  · -- Part 2: Aurifeuillean second primitive prime factor
    intro p hp hp4l h41p
    set L := 2 ^ l + 1 - 2 ^ ((l + 1) / 2)
    set M := 2 ^ l + 2 ^ ((l + 1) / 2) + 1
    have hL_le_M : L ≤ M :=
      le_trans (Nat.sub_le _ _) (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
    have hl5 : l % 5 ≠ 0 := by
      intro h0
      have h5l : 5 ∣ l := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hl).mp h5l
      omega
    have hnot41 : ¬ 41 ∣ 4 ^ l + 1 :=
      Aurif1052.not_dvd_41_four_pow_add_one hl_mod2 hl5
    have hsqfree_4l : ∀ r : ℕ, r.Prime → ¬ r ^ 2 ∣ 4 ^ l + 1 := by
      intro r hr hr2
      have hr2n : r ^ 2 ∣ n := dvd_trans hr2 h4l_dvd_n
      have hr2' : r ≠ 2 := by
        rintro rfl
        have : 2 ∣ 4 ^ l + 1 := dvd_trans (by norm_num) hr2
        obtain ⟨t, ht⟩ := h4l_odd; omega
      have hr41 : r = 41 := (h41 r).mp ⟨hr, hr2', hr2n⟩
      subst hr41
      exact hnot41 (dvd_trans (dvd_pow_self 41 (by norm_num)) hr2)
    have hne41 := Aurif1052.zmod41_half_ne hl_mod2 hl5
    have hfind : ∀ H : ℕ, H ∣ 4 ^ l + 1 → p ∣ H → H ≤ M →
        (¬ 41 ∣ H + 1) → (¬ 41 ∣ H + 5) →
        ∃ q : ℕ, q.Prime ∧ q ≠ 5 ∧ q ≠ p ∧ 4 * l + 1 ≤ q ∧ p * q ∣ H ∧ p * (4 * l + 1) ≤ M := by
      intro H hH4l hpH hHM hH1 hH5
      have hHpos : 0 < H := Nat.pos_of_dvd_of_pos hH4l (by positivity)
      set t := H / p
      have hpt : p * t = H := Nat.mul_div_cancel' hpH
      have ht0 : t ≠ 0 := by
        intro h; rw [h, mul_zero] at hpt; exact hHpos.ne' hpt.symm
      have ht1 : t ≠ 1 := by
        intro h; rw [h, mul_one] at hpt; exact hH1 (hpt ▸ h41p)
      have ht5 : t ≠ 5 := by
        intro h
        rw [h] at hpt
        have : 41 ∣ H + 5 := by
          rw [← hpt, show p * 5 + 5 = 5 * (p + 1) by ring]
          exact dvd_mul_of_dvd_right h41p 5
        exact hH5 this
      set m := if 5 ∣ t then t / 5 else t
      have hm_dvd_t : m ∣ t := by
        dsimp only [m]
        split_ifs with h5t
        · exact Nat.div_dvd_of_dvd h5t
        · exact dvd_refl t
      have hm_gt1 : 1 < m := by
        dsimp only [m]
        split_ifs with h5t
        · obtain ⟨u, hu⟩ := h5t
          have hdiv : t / 5 = u := by rw [hu, Nat.mul_div_cancel_left _ (by norm_num)]
          rw [hdiv]
          have hu0 : u ≠ 0 := fun h => ht0 (by rw [hu, h, mul_zero])
          have hu1 : u ≠ 1 := fun h => ht5 (by rw [hu, h, mul_one])
          exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hu0, hu1⟩
        · exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨ht0, ht1⟩
      have hm_not5 : ¬ 5 ∣ m := by
        dsimp only [m]
        split_ifs with h5t
        · intro h5m
          have h25t : 5 ^ 2 ∣ t := by
            have := mul_dvd_mul (dvd_refl 5) h5m
            rw [Nat.mul_div_cancel' h5t, ← sq] at this
            exact this
          have h25H : 5 ^ 2 ∣ 4 ^ l + 1 := dvd_trans h25t (dvd_trans ⟨p, by linarith⟩ hH4l)
          exact hsqfree_4l 5 (by decide) h25H
        · exact h5t
      have hm_notp : ¬ p ∣ m := by
        intro hpm
        have hp2H : p ^ 2 ∣ 4 ^ l + 1 := by
          have : p * p ∣ p * t := mul_dvd_mul_left p (dvd_trans hpm hm_dvd_t)
          rw [← sq, hpt] at this
          exact dvd_trans this hH4l
        exact hsqfree_4l p hp hp2H
      set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqm : q ∣ m := Nat.minFac_dvd m
      have hq5 : q ≠ 5 := fun h => hm_not5 (h ▸ hqm)
      have hqp : q ≠ p := fun h => hm_notp (h ▸ hqm)
      have hpqH : p * q ∣ H := by
        rw [← hpt]
        exact mul_dvd_mul_left p (dvd_trans hqm hm_dvd_t)
      have hq4l : q ∣ 4 ^ l + 1 := dvd_trans (dvd_of_mul_left_dvd hpqH) hH4l
      have hqge : 4 * l + 1 ≤ q := Aurif1052.prim_prime_ge hl (by omega) hq hq5 hq4l
      have hbound : p * (4 * l + 1) ≤ M :=
        le_trans (Nat.mul_le_mul_left p hqge) (le_trans (Nat.le_of_dvd hHpos hpqH) hHM)
      exact ⟨q, hq, hq5, hqp, hqge, hpqH, hbound⟩
    rw [← haurif] at hp4l
    rcases hp.dvd_mul.mp hp4l with hpL | hpM
    · obtain ⟨q, hq, hq5, hqp, hqge, hpqL, hbound⟩ :=
        hfind L ⟨M, haurif.symm⟩ hpL hL_le_M hne41.1 hne41.2.1
      exact ⟨q, hq, hq5, hqp, hqge, Or.inl hpqL, hbound⟩
    · obtain ⟨q, hq, hq5, hqp, hqge, hpqM, hbound⟩ :=
        hfind M ⟨L, by rw [mul_comm]; exact haurif.symm⟩ hpM (le_refl M) hne41.2.2.1 hne41.2.2.2
      exact ⟨q, hq, hq5, hqp, hqge, Or.inr hpqM, hbound⟩
