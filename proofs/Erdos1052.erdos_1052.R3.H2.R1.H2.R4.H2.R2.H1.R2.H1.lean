import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R2
import Mathlib

namespace UPL

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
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

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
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

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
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

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem not_seven {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : p ∣ 1 + 2 ^ a) : p % 8 ≠ 7 := by
  intro h7
  have hfact : Fact p.Prime := ⟨hp⟩
  have hz : ((1 + 2 ^ a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  have hneg : (2 : ZMod p) ^ a = -1 := by linear_combination hz
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  have hsq : IsSquare (-1 : ZMod p) := ⟨y ^ a, by rw [← hneg, hy, mul_pow]⟩
  have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

theorem supplier (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (hcard : 4 ≤ n.primeFactors.card)
    (p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
    (hmax : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≤ p) :
    (2 ≤ n.factorization 2 ∧ p ∣ 1 + 2 ^ n.factorization 2 ∧ p % 8 ≠ 7) ∨
      (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q < p ∧ 2 ≤ n.factorization q ∧
        2 * p ∣ 1 + q ^ n.factorization q) := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpn := Nat.dvd_of_mem_primeFactors hp
  have hdvd : p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [hsum]
    exact Dvd.dvd.mul_left hpn 2
  obtain ⟨r, hr, hpr_dvd⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hdvd
  have hrp := Nat.prime_of_mem_primeFactors hr
  have her : 0 < n.factorization r :=
    hrp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hr)
  by_cases hr2 : r = 2
  · subst hr2
    left
    have hp8 : p % 8 ≠ 7 := not_seven hpr hp2 hpr_dvd
    refine ⟨?_, hpr_dvd, hp8⟩
    by_contra hlt
    have ha1 : n.factorization 2 = 1 := by omega
    rw [ha1] at hpr_dvd
    have hp3 : p = 3 := by
      have h3 : p ∣ 3 := by simpa using hpr_dvd
      exact (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3
    have hsub : n.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
      intro q hq
      have hq' := Nat.prime_of_mem_primeFactors hq
      by_cases hq2 : q = 2
      · simp [hq2]
      · have h1 := hmax q hq hq2
        have h2 := hq'.two_le
        have h3 : q = 3 := by omega
        simp [h3]
    have hc := Finset.card_le_card hsub
    have h2 : ({2, 3} : Finset ℕ).card = 2 := by decide
    omega
  · right
    have hrodd : Odd r := hrp.odd_of_ne_two hr2
    have hrle := hmax r hr hr2
    have hrne : r ≠ p := by
      rintro rfl
      have h1 : r ∣ r ^ n.factorization r := dvd_pow_self r her.ne'
      have h2 : r ∣ 1 := (Nat.dvd_add_left h1).mp hpr_dvd
      exact hrp.one_lt.ne' (Nat.dvd_one.mp h2)
    have hrlt : r < p := lt_of_le_of_ne hrle hrne
    refine ⟨r, hr, hr2, hrlt, ?_, ?_⟩
    · by_contra hlt
      have he1 : n.factorization r = 1 := by omega
      rw [he1, pow_one] at hpr_dvd
      have hle := Nat.le_of_dvd (by omega) hpr_dvd
      have hpodd : Odd p := hpr.odd_of_ne_two hp2
      obtain ⟨a, ha⟩ := hpodd
      obtain ⟨b, hb⟩ := hrodd
      omega
    · have h2d : 2 ∣ 1 + r ^ n.factorization r := by
        have hodd : Odd (r ^ n.factorization r) := hrodd.pow
        obtain ⟨k, hk⟩ := hodd
        omega
      have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hpr).mpr (Ne.symm hp2)
      exact hcop.mul_dvd_of_dvd_of_dvd h2d hpr_dvd

end UPL

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R2_H1_R2.H1 := by
  intro n hn hcard p hp hp2 hmax
  exact UPL.supplier n hn hcard p hp hp2 hmax
