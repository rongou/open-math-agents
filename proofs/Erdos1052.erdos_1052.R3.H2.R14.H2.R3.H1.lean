import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3
import Mathlib

/-! Bound the contribution from primes dividing the successor of the exact power of two. -/
namespace OMA.UnitaryValuationBudget

-- Product formula from the proofs of adammcarter and weed1231.
-- Membership in the set of all unitary divisors of n (n itself included).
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

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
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

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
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

-- Balance equation: for a unitary perfect n the product of (1 + p^e) over p^e || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem odd_case (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ a + 1) (ha : ¬ Even a) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
  push_cast at h0
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact absurd (even_two_mul k) ha
  · have hsq : IsSquare (-2 : ZMod p) := ⟨2 ^ (k + 1), by linear_combination (-2 : ZMod p) * h0⟩
    exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq

theorem no_dvd (p a : ℕ) (hp : p.Prime) (h8 : 8 ∣ 1 + p) : ¬ p ∣ 2 ^ a + 1 := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : Even a
  · obtain ⟨k, rfl⟩ := ha
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (k + k) + 1) p).mpr hdvd
    push_cast at h0
    have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by linear_combination (-1 : ZMod p) * h0⟩
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  · have h := odd_case p a hp (by omega) hdvd ha
    omega

private lemma valuation_bound {p a : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (e : ℕ) :
    padicValNat 2 (p ^ e + 1) ≤ 2 := by
  by_contra! h
  have h8 : 8 ∣ p ^ e + 1 :=
    (Nat.pow_dvd_iff_le_padicValNat (k := 3) (by decide : 2 ≠ 1) (by positivity)).2 h
  have hz := (ZMod.natCast_eq_zero_iff _ 8).2 h8
  push_cast at hz
  have hne : (p : ZMod 8) + 1 ≠ 0 := by
    intro he
    refine no_dvd p a hp ?_ hd
    exact (ZMod.natCast_eq_zero_iff (1 + p) 8).1 (by push_cast; rw [add_comm]; exact he)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
  · rw [mul_comm 2 k, pow_mul] at hz
    exact (show ∀ y : ZMod 8, y ^ 2 + 1 ≠ 0 by decide) _ hz
  · rw [pow_succ, mul_comm 2 k, pow_mul] at hz
    exact (show ∀ x y : ZMod 8, x + 1 ≠ 0 → y ^ 2 * x + 1 ≠ 0 by decide) _ _ hne hz

end OMA.UnitaryValuationBudget

open OMA.UnitaryValuationBudget in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H1 := by
  intro n hn
  let S := (2 ^ padicValNat 2 n + 1).primeFactors
  let f := fun p => padicValNat 2 (p ^ n.factorization p + 1)
  have hp := prod_eq_two_mul hn
  have hv := congrArg (fun m : ℕ => m.factorization 2) hp
  simp only [Nat.factorization_prod ((fun p _ => by positivity) : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0),
    Finsupp.finsetSum_apply, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_def _ Nat.prime_two] at hv
  have ht : padicValNat 2 n ≤ ∑ p ∈ n.primeFactors, f p := by
    dsimp [f]
    simp only [add_comm 1] at hv
    omega
  rw [← n.primeFactors.sum_inter_add_sum_sdiff S] at ht
  have hb : (∑ p ∈ n.primeFactors ∩ S, f p) ≤ ∑ _p ∈ n.primeFactors ∩ S, 2 := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_, hs⟩ := Finset.mem_inter.mp hp
    exact valuation_bound (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs) _
  simp only [Finset.sum_const, smul_eq_mul] at hb
  have hc := Finset.card_le_card (Finset.inter_subset_right : n.primeFactors ∩ S ⊆ S)
  change padicValNat 2 n ≤ 2 * S.card + ∑ p ∈ n.primeFactors \ S, f p
  omega
