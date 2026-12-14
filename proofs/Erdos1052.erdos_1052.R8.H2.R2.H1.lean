import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R2
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R8.H2.R2.H1.lean (via LTS Wiki)

open Erdos1052
open scoped BigOperators

namespace E1052R8H2R2H1

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma prod_eq_two_mul_and_self {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hself_mem : n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    rw [mem_udiv, Nat.div_self hpos]; exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩
  have hprop : Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, hd, hc⟩; exact ⟨h2.ne, ⟨hd, hn⟩, hc⟩
    · rintro ⟨hne, ⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ hself_mem, ← hprop, hs]; ring
  have hpp0 : ∀ S ⊆ n.primeFactors, ∏ p ∈ S, p ^ n.factorization p ≠ 0 := fun S hS =>
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
  have hfac_pp : ∀ S ⊆ n.primeFactors, ∀ q,
      (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
    intro S hS q
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero),
      Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p hp => by
        rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]),
      Finset.sum_ite_eq']
  have hpf_pp : ∀ S ⊆ n.primeFactors, (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
    intro S hS; ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac_pp S hS]
    split_ifs with hq
    · simp only [hq, iff_true]
      exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS hq)
    · simp [hq]
  have hmem_pp : ∀ S ⊆ n.primeFactors,
      (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    intro S hS
    have h0 := hpp0 S hS
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
      rw [← Nat.factorization_le_iff_dvd h0 hn]; intro q; rw [hfac_pp S hS]; split_ifs <;> simp
    refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
    have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
    have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
    rw [hfac_pp S hS] at e1
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hfac_pp S hS] at e2
    split_ifs at e1 e2 <;> omega
  have heq_pp : ∀ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,
      d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
    intro d hd
    obtain ⟨hdn, _, hc⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hdn)
    have hsub := Nat.primeFactors_mono hdn hn
    refine Nat.eq_of_factorization_eq hd0 (hpp0 _ hsub) fun q => ?_
    rw [hfac_pp _ hsub]
    split_ifs with hq
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hnd : ¬ q ∣ n / d := fun h' => hqp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqd h')
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdn) (Nat.pos_of_ne_zero hd0)).ne'
      conv_rhs => rw [← Nat.mul_div_cancel' hdn]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra h'; exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
  refine ⟨?_, (heq_pp n hself_mem).symm⟩
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => hmem_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => (heq_pp d hd).symm)
    (fun S hS => hpf_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => heq_pp d hd)).symm

private lemma odd_abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      2 * (2 : ℚ) ^ padicValNat 2 n / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
  have hpos : 0 < n := hn.2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  obtain ⟨hbal, hself⟩ := prod_eq_two_mul_and_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal hself
  have hB : (0 : ℚ) < ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
    exact_mod_cast this
  have hterm : ∀ p ∈ n.primeFactors.erase 2, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      (((1 + p ^ n.factorization p : ℕ)) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
    intro p hp
    have hp0 : (0 : ℚ) < ((p ^ n.factorization p : ℕ) : ℚ) := by
      have : 0 < p ^ n.factorization p :=
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
      exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hp0.ne', add_comm]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod]
  have hx : (0 : ℚ) < 1 + (2 : ℚ) ^ padicValNat 2 n := by positivity
  rw [div_eq_div_iff hB.ne' hx.ne']
  have e1 : ((1 + 2 ^ padicValNat 2 n : ℕ) : ℚ) *
      ((∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) : ℕ) : ℚ) = 2 * (n : ℚ) := by
    exact_mod_cast hbal
  have e2 : ((2 ^ padicValNat 2 n : ℕ) : ℚ) *
      ((∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast hself
  push_cast at e1 e2 ⊢
  linear_combination e1 - 2 * e2

private lemma prod_le_prod_range_odd (T : Finset ℕ)
    (hT : ∀ q ∈ T, Odd q ∧ 3 ≤ q) :
    ∏ q ∈ T, (1 + 1 / (q : ℚ)) ≤
      ∏ i ∈ Finset.range T.card, (1 + 1 / ((2 * i + 3 : ℕ) : ℚ)) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha_notin : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs : ∀ q ∈ s, Odd q ∧ 3 ≤ q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨haodd, ha3⟩ := hT a (Finset.mem_insert_self a s)
    have hcard : s.card ≤ (Finset.range ((a - 3) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun q => (q - 3) / 2)
      · intro q hq
        have hqodd := (hs q hq).1
        have hq3 := (hs q hq).2
        have hqa := hlt q hq
        simp only [Finset.coe_range, Set.mem_Iio]
        obtain ⟨k, hk⟩ := hqodd
        obtain ⟨l, hl⟩ := haodd
        have hk' : q = 2 * k + 1 := by omega
        have hl' : a = 2 * l + 1 := by omega
        rw [hk', hl']
        omega
      · intro q hq q' hq' heq
        have h1 := hs q hq
        have h2 := hs q' hq'
        obtain ⟨k, hk⟩ := h1.1
        obtain ⟨l, hl⟩ := h2.1
        have heq' : (q - 3) / 2 = (q' - 3) / 2 := heq
        have hk' : q = 2 * k + 1 := by omega
        have hl' : q' = 2 * l + 1 := by omega
        rw [hk', hl'] at heq'
        omega
    rw [Finset.card_range] at hcard
    have hale : 2 * s.card + 3 ≤ a := by
      obtain ⟨l, hl⟩ := haodd
      have hl' : a = 2 * l + 1 := by omega
      omega
    rw [Finset.prod_insert ha_notin, Finset.card_insert_of_notMem ha_notin,
      Finset.prod_range_succ]
    have h1 : (1 : ℚ) + 1 / (a : ℚ) ≤ 1 + 1 / ((2 * s.card + 3 : ℕ) : ℚ) := by
      have hpos : (0 : ℚ) < ((2 * s.card + 3 : ℕ) : ℚ) := by positivity
      have hle : ((2 * s.card + 3 : ℕ) : ℚ) ≤ (a : ℚ) := by exact_mod_cast hale
      linarith [one_div_le_one_div_of_le hpos hle]
    have h0 : (0 : ℚ) ≤ ∏ q ∈ s, (1 + 1 / (q : ℚ)) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc (1 + 1 / (a : ℚ)) * ∏ q ∈ s, (1 + 1 / (q : ℚ))
        ≤ (1 + 1 / ((2 * s.card + 3 : ℕ) : ℚ)) *
            ∏ i ∈ Finset.range s.card, (1 + 1 / ((2 * i + 3 : ℕ) : ℚ)) :=
          mul_le_mul h1 (ih hs) h0 (by positivity)
      _ = _ := mul_comm _ _

private lemma prod_range_mono {k K : ℕ} (h : k ≤ K) :
    ∏ i ∈ Finset.range k, (1 + 1 / ((2 * i + 3 : ℕ) : ℚ)) ≤
      ∏ i ∈ Finset.range K, (1 + 1 / ((2 * i + 3 : ℕ) : ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono h)
  · intro _ _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / ((2 * i + 3 : ℕ) : ℚ) := by positivity
    linarith

private lemma prod_three :
    ∏ i ∈ Finset.range 3, (1 + 1 / ((2 * i + 3 : ℕ) : ℚ)) = (64 : ℚ) / 35 := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

theorem leaf : OMA.R_Erdos1052_erdos_1052_R8_H2_R2.H1 := by
  intro n hn ha4
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ padicValNat 2 n := by omega
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hodd_ab := odd_abundancy hn ha1
  have hprod_lower :
      (32 : ℚ) / 17 ≤
        ∏ p ∈ n.primeFactors.erase 2,
          (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) := by
    rw [hodd_ab]
    have hx : (0 : ℚ) < 1 + (2 : ℚ) ^ padicValNat 2 n := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 17) hx]
    have hx16 : (16 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n := by
      calc
        (16 : ℚ) = 2 ^ 4 := by norm_num
        _ ≤ (2 : ℚ) ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) ha4
    nlinarith
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors.erase 2 : Finset ℕ) := by
    intro p hp p' hp' heq
    have hpm := Finset.mem_of_mem_erase (Finset.mem_coe.mp hp)
    have hpm' := Finset.mem_of_mem_erase (Finset.mem_coe.mp hp')
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpp' := Nat.prime_of_mem_primeFactors hpm'
    have he : n.factorization p ≠ 0 :=
      (hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne'
    have hd : p ∣ p' ^ n.factorization p' := by
      have h : p ∣ p ^ n.factorization p := dvd_pow_self p he
      have heq' : p ^ n.factorization p = p' ^ n.factorization p' := heq
      rwa [heq'] at h
    exact (Nat.prime_dvd_prime_iff_eq hpp hpp').mp (hpp.dvd_of_dvd_pow hd)
  let T : Finset ℕ := (n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)
  have hT : ∀ q ∈ T, Odd q ∧ 3 ≤ q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    have hge : 3 ≤ p ^ n.factorization p := by
      have he : n.factorization p ≠ 0 :=
        (hpp.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)).ne'
      calc 3 ≤ p := lt_of_le_of_ne hpp.two_le hp2.symm
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos (by omega)
    exact ⟨hodd, hge⟩
  have hprodT : ∏ q ∈ T, (1 + 1 / (q : ℚ)) =
      ∏ p ∈ n.primeFactors.erase 2,
          (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) := by
    dsimp [T]
    rw [Finset.prod_image hinj]
  by_contra hcard
  have hcard4 : n.primeFactors.card ≤ 4 := by omega
  have hcardT : T.card ≤ 3 := by
    dsimp [T]
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem h2mem]
    omega
  have hbound := (prod_le_prod_range_odd T hT).trans
    (prod_range_mono hcardT)
  rw [hprodT, prod_three] at hbound
  linarith

end E1052R8H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R2.H1 := by
  exact E1052R8H2R2H1.leaf
