import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R41
import Mathlib

/-! The 2-adic valuation and the odd prime powers of a unitary perfect number prime to 3. -/

open Finset

-- The unitary divisor product and evenness lemmas come from @adammcarter's reduction.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul prod_primeFactors_pow_self two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)

private def abundancyFactor (q : ℕ) : ℚ := ((q : ℚ) + 1) / q

private lemma abundancyFactor_antitone {b q : ℕ} (hb : 0 < b) (hbq : b ≤ q) :
    abundancyFactor q ≤ abundancyFactor b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hbq' : (b : ℚ) ≤ q := by exact_mod_cast hbq
  unfold abundancyFactor
  rw [div_le_div_iff₀ (hb'.trans_le hbq') hb']
  linarith only [hbq']

/-- Distinct integers congruent to `1` modulo `6` are separated by gaps of at least six. -/
private lemma prod_mod_six_le (s : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (hs : ∀ q ∈ s, b ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ s, abundancyFactor q ≤ ∏ i ∈ range s.card, abundancyFactor (b + 6 * i) := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert p s hmin ih =>
    have hp := hs p (mem_insert_self p s)
    have hp_not : p ∉ s := fun hp' => (lt_irrefl p) (hmin p hp')
    have htail : ∀ q ∈ s, b + 6 ≤ q ∧ q % 6 = 1 := by
      intro q hq
      have hlt := hmin q hq
      have hmod := (hs q (mem_insert_of_mem hq)).2
      exact ⟨by omega, hmod⟩
    have hprod := ih (b + 6) (by omega) htail
    rw [prod_insert hp_not, card_insert_of_notMem hp_not, prod_range_succ',
      mul_comm (abundancyFactor p), Nat.mul_zero, Nat.add_zero]
    refine mul_le_mul ?_ (abundancyFactor_antitone hb hp.1) ?_ ?_
    · simpa only [Nat.mul_succ, ← Nat.add_assoc, add_right_comm b] using hprod
    · unfold abundancyFactor
      positivity
    · exact prod_nonneg fun _ _ => by unfold abundancyFactor; positivity

private def progressionProduct (k : ℕ) : ℚ :=
  ∏ i ∈ range k, abundancyFactor (7 + 6 * i)

private lemma progressionProduct_mono : Monotone progressionProduct := by
  intro i j hij
  unfold progressionProduct
  apply prod_le_prod_of_subset_of_one_le (range_mono hij)
  · intro k _
    unfold abundancyFactor
    positivity
  · intro k _ _
    unfold abundancyFactor
    rw [le_div_iff₀ (by positivity)]
    simp

private def binaryRatio (a : ℕ) : ℚ := 2 * 2 ^ a / (2 ^ a + 1)

private lemma binaryRatio_mono : Monotone binaryRatio := by
  intro a b hab
  have hpow : (2 : ℚ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  unfold binaryRatio
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hpow]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R41.H1 := by
  intro n hn h3
  let a := padicValNat 2 n
  let q := fun p : ℕ => p ^ n.factorization p
  let s := n.primeFactors.erase 2
  have hn0 := hn.2.ne'
  have hn2 := two_dvd_of_isUnitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, hn0⟩
  have htwo : q 2 = 2 ^ a := by
    dsimp [q, a]
    rw [Nat.factorization_def n Nat.prime_two]
  have hprod : ∏ p ∈ n.primeFactors, (q p + 1) = 2 * n := by
    simpa only [q, add_comm] using prod_eq_two_mul hn
  have hq_dvd (p : ℕ) (hp : p ∈ n.primeFactors) : q p + 1 ∣ 2 * n := by
    rw [← hprod]
    exact dvd_prod_of_mem _ hp
  have h3prod : ¬ 3 ∣ 2 * n := by
    intro hd
    exact (Nat.prime_three.dvd_mul.mp hd).elim (by decide) h3
  have ha_even : Even a := by
    rw [Nat.even_iff]
    by_contra hmod
    have h := three_dvd_two_pow_add_one (m := a) (by omega)
    rw [← htwo] at h
    exact h3prod (h.trans (hq_dvd 2 h2mem))
  have hq_mod (p : ℕ) (hp : p ∈ n.primeFactors) : q p % 3 = 1 := by
    have h₀ : ¬ 3 ∣ q p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
    have h₁ : ¬ 3 ∣ q p + 1 := fun h => h3prod (h.trans (hq_dvd p hp))
    omega
  refine ⟨ha_even, ?_, fun p hp _ => hq_mod p hp⟩
  change 50 ≤ a
  have hq_odd (p : ℕ) (hp : p ∈ s) : Odd (q p) :=
    ((Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).odd_of_ne_two (ne_of_mem_erase hp)).pow
  have hpower : 2 ^ s.card ∣ 2 * n := by
    rw [← hprod]
    calc
      2 ^ s.card = ∏ p ∈ s, (2 : ℕ) := (prod_const 2).symm
      _ ∣ ∏ p ∈ s, (q p + 1) :=
        prod_dvd_prod_of_dvd _ _ fun p hp => even_iff_two_dvd.mp (hq_odd p hp).add_one
      _ ∣ ∏ p ∈ n.primeFactors, (q p + 1) := prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)
  have hcard : s.card ≤ a + 1 := by
    have h := (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) (by omega : 2 * n ≠ 0)).mp hpower
    simpa only [padicValNat_base_mul (by decide : 1 < 2) hn0, a] using h
  have ha_two : 2 ≤ a := by
    have ha_pos : 1 ≤ a :=
      (Nat.pow_dvd_iff_le_padicValNat (by decide : 2 ≠ 1) hn0).mp (by simpa using hn2)
    have := Nat.even_iff.mp ha_even
    omega
  have hprime (p : ℕ) (hp : p ∈ s) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)
  have hexp (p : ℕ) (hp : p ∈ s) : n.factorization p ≠ 0 :=
    ((hprime p hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase hp))).ne'
  have hinj : Set.InjOn q (s : Set ℕ) := by
    intro p hp r hr hpr
    have hdiv : p ∣ q p := dvd_pow_self p (hexp p hp)
    rw [hpr] at hdiv
    exact (Nat.prime_dvd_prime_iff_eq (hprime p hp) (hprime r hr)).mp
      ((hprime p hp).dvd_of_dvd_pow hdiv)
  have hbound : ∏ p ∈ s, abundancyFactor (q p) ≤ progressionProduct s.card := by
    let t := s.image q
    have ht (r : ℕ) (hr : r ∈ t) : 7 ≤ r ∧ r % 6 = 1 := by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      have hlt : 1 < q p := one_lt_pow₀ (hprime p hp).one_lt (hexp p hp)
      have hodd := Nat.odd_iff.mp (hq_odd p hp)
      have hmod := hq_mod p (mem_of_mem_erase hp)
      have hmod6 : q p % 6 = 1 := by omega
      exact ⟨by omega, hmod6⟩
    have h := prod_mod_six_le t 7 (by decide) ht
    simpa only [t, prod_image hinj, card_image_of_injOn hinj, progressionProduct] using h
  have hratio : ∏ p ∈ s, abundancyFactor (q p) = binaryRatio a := by
    have hnum : (2 ^ a + 1) * (∏ p ∈ s, (q p + 1)) = 2 * n := by
      simpa only [s, htwo] using (mul_prod_erase n.primeFactors (fun p => q p + 1) h2mem).trans hprod
    have hden : 2 ^ a * (∏ p ∈ s, q p) = n := by
      simpa only [s, htwo] using (mul_prod_erase n.primeFactors q h2mem).trans
        (prod_primeFactors_pow_self hn0)
    have hden_pos : 0 < ∏ p ∈ s, (q p : ℚ) := by
      exact prod_pos fun p hp => by exact_mod_cast (pow_pos (hprime p hp).pos (n.factorization p))
    unfold abundancyFactor binaryRatio
    rw [prod_div_distrib, div_eq_div_iff hden_pos.ne' (by positivity),
      mul_comm (∏ p ∈ s, ((q p : ℚ) + 1)), mul_assoc]
    exact_mod_cast hnum.trans (congrArg (2 * ·) hden.symm)
  by_contra! hsmall
  have contradict (m k : ℕ) (hm : m ≤ a) (hk : s.card ≤ k)
      (hcheck : progressionProduct k < binaryRatio m) : False := by
    have hle : binaryRatio a ≤ progressionProduct k :=
      hratio ▸ hbound.trans (progressionProduct_mono hk)
    exact (not_lt_of_ge ((binaryRatio_mono hm).trans hle)) hcheck
  by_cases hten : a < 10
  · exact contradict 2 10 ha_two (by omega) (by decide +kernel)
  · have h48 : a ≤ 48 := by
      have := Nat.even_iff.mp ha_even
      omega
    exact contradict 10 49 (by omega) (by omega) (by decide +kernel)
