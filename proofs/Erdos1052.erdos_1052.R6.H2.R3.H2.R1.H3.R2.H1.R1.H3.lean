import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R6.H2.R3.H2.R1.H3.R2.H1.R1.H3
-- Credit: @YevhenDiachenko0 (assembly). The lemmas below, including finite_of_primeFactors_card, are copied
-- verbatim from reductions/Erdos1052.erdos_1052.R6.H3.R3.lean on main (author @joffewilliam), whose
-- lemma finite_of_primeFactors_card has exactly the statement of this step's H3.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R6.H3.R3.lean

namespace OMA.P_Erdos1052_R6H2_finite_card

open Finset
open scoped BigOperators

lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

lemma self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

lemma proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

lemma factorization_of_mem_udiv {n d : ℕ}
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

lemma ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

lemma factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

lemma primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

lemma ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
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

lemma eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

lemma prod_unitary_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := hn
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm

lemma prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

lemma two_dvd_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n := by
  have hprod := prod_unitary_eq_two_mul hn
  have hpos := hn.2
  by_contra h2
  have hnot2 : 2 ∉ n.primeFactors := fun hm => h2 (Nat.dvd_of_mem_primeFactors hm)
  have hcard : n.primeFactors.card ≤ 1 := by
    have hfac := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2, add_zero] at hfac
    have hle : ∑ _p ∈ n.primeFactors, 1 ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun he => hnot2 (he ▸ hp)
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    simpa [hfac] using hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hpe : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    have hn1 : n = 1 := by
      have hself := prod_primeFactors_pow_self hpos.ne'
      rw [hpe, Finset.prod_empty] at hself
      exact hself.symm
    rw [hpe, Finset.prod_empty, hn1] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpe : p ^ n.factorization p = n := by
      have hself := prod_primeFactors_pow_self hpos.ne'
      rw [hp, Finset.prod_singleton] at hself
      exact hself
    rw [hp, Finset.prod_singleton] at hprod
    rw [hpe] at hprod
    have hge2 : 2 ≤ n := by
      have hpm : p ∈ n.primeFactors := by rw [hp]; simp
      have := (Nat.prime_of_mem_primeFactors hpm).two_le
      have := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hpm)
      omega
    omega

lemma card_odd_le_a_add_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hprod := prod_unitary_eq_two_mul hn
  have hfac := congrArg (fun m => m.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hfac
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    have h1 : ∑ _p ∈ n.primeFactors.erase 2, 1 ≤
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := n.factorization p)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    simpa using h1
  omega

lemma one_add_two_pow_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 + 2 ^ n.factorization 2 ∣ n := by
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mp (two_dvd_of_isUnitaryPerfect hn)
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← prod_unitary_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 := by
    rw [Nat.coprime_two_right]
    have h2e : Even (2 ^ n.factorization 2) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨k, hk⟩ := h2e
    exact ⟨k, by omega⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/- ### Section 2: Frei-family arithmetic invariants -/

lemma one_add_even_pow_mod_eight {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq] <;> norm_num
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma two_pow_mod_five_of_mod4_two {a : ℕ} (ha : a % 4 = 2) :
    5 ∣ 1 + 2 ^ a := by
  have heq : a = 4 * (a / 4) + 2 := by omega
  rw [heq, pow_add, pow_mul]
  have h16 : ∀ k : ℕ, (2 ^ 4) ^ k % 5 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih] <;> norm_num
  have hmod : ((2 ^ 4) ^ (a / 4) * 2 ^ 2) % 5 = 4 := by
    rw [Nat.mul_mod, h16 (a / 4)] <;> norm_num
  omega

lemma not_five_dvd_one_add_two_pow_of_four_dvd {a : ℕ} (ha : 4 ∣ a) :
    ¬ 5 ∣ 1 + 2 ^ a := by
  obtain ⟨k, rfl⟩ := ha
  rw [pow_mul]
  have h16 : (2 ^ 4) ^ k % 5 = 1 := by
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih] <;> norm_num
  omega

lemma even_exp_of_mod3_two {p e : ℕ} (hp : p % 3 = 2) (hpow : p ^ e % 3 = 1) :
    Even e := by
  by_contra hnot
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
  have hsq : p ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hp] <;> norm_num
  have hmod : ∀ m : ℕ, p ^ (2 * m + 1) % 3 = 2 := by
    intro m
    induction m with
    | zero => simpa using hp
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hsq] <;>
        norm_num
  have := hmod k
  omega

/- ### Section 3: Unconditional finiteness for bounded `v_2(n)` -/

lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

lemma finite_of_primeFactors_card (k : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  have hfin := (finite_finsets_prod_one_add_inv k 2).image (fun T : Finset ℕ => ∏ q ∈ T, q)
  refine hfin.subset ?_
  rintro n ⟨hn, hcard⟩
  have hpos := hn.2
  have hprod := prod_unitary_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hpos.ne'
  set f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hinj : Set.InjOn f (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hpe : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
    have hdvd : p ∣ q ^ n.factorization q := by
      change p ∣ f q
      rw [← hpq]
      exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hdvd)
  refine ⟨n.primeFactors.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  · rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    have hreal : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ))) =
        2 * (∏ p ∈ n.primeFactors, (f p : ℝ)) := by
      have hcast : ((∏ p ∈ n.primeFactors, (1 + f p) : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
        exact_mod_cast hprod
      rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_ofNat] at hcast
      conv_rhs at hcast => rw [← hself, Nat.cast_prod]
      simpa [f] using hcast
    have hden : (∏ p ∈ n.primeFactors, (f p : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hdiv : (∏ p ∈ n.primeFactors, (1 + (f p : ℝ)⁻¹)) *
        (∏ p ∈ n.primeFactors, (f p : ℝ)) = ∏ p ∈ n.primeFactors, (1 + (f p : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfp : (f p : ℝ) ≠ 0 := by
        exact_mod_cast pow_ne_zero (n.factorization p) (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hfp]
      ring
    exact mul_right_cancel₀ hden (hdiv.trans hreal)
  · dsimp only
    rw [Finset.prod_image (fun p hp q hq h => hinj hp hq h)]
    exact hself

lemma finite_of_v2_le (B : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.factorization 2 ≤ B}.Finite := by
  have hfin : (⋃ k ∈ Finset.range (B + 3),
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_of_primeFactors_card k
  refine hfin.subset ?_
  rintro n ⟨hn, hle⟩
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hcard_eq : (n.primeFactors.erase 2).card + 1 = n.primeFactors.card :=
    Finset.card_erase_add_one h2mem
  have hodd := card_odd_le_a_add_one hn
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨n.primeFactors.card, by omega, hn, rfl⟩

/- ### Section 4: Assembly -/


end OMA.P_Erdos1052_R6H2_finite_card

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1_H3_R2_H1_R1.H3 :=
  fun k => OMA.P_Erdos1052_R6H2_finite_card.finite_of_primeFactors_card k
