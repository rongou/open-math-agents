import OMAStatements.S_mo_343847

/-!
Two conjectural congruences for Franel numbers — R1 Reduction

Source: https://mathoverflow.net/questions/343847 (Zhi-Wei Sun, CC BY-SA 4.0).

This reduction establishes unconditional `p`-adic integrality foundations for Franel sums and
Fermat quotients, verifies both of Zhi-Wei Sun's modulo-`p³` supercongruences unconditionally for
`p = 3` and `p = 5`, and decomposes the remaining primes `7 ≤ p` into the two individual
supercongruences:
1. `p`-adic valuation and integrality foundations:
   - `dvd_two_pow_pred_sub_one` and `fermatQuotient_isInt`: Fermat's little theorem implies
     `∃ q : ℤ, fermatQuotient p = q` for every odd prime `p`.
   - `coprime_summand_denom`: `Nat.Coprime p (k * 8 ^ k)` for every odd prime `p` and
     `1 ≤ k ≤ p - 1`.
   - `padicValRat_div_cube_nonneg_iff`: for `Nat.Coprime p b`,
     `0 ≤ padicValRat p (((a : ℚ) / (b : ℕ)) / (p : ℚ) ^ 3) ↔ (p : ℤ) ^ 3 ∣ a`.
2. Complete unconditional verification at `p = 3` and `p = 5`:
   - Exact evaluations `franel 0 = 1`, `franel 1 = 2`, `franel 2 = 10`, `franel 3 = 56`,
     `franel 4 = 346`, `fermatQuotient 3 = 1`, and `fermatQuotient 5 = 3`.
   - `sun_franel_three` (`81 / 8` and `-459 / 64 = -27 * 17 / 64`) and `sun_franel_five`
     (`1375 / 256 = 125 * 11 / 256` and `-15141625 / 24576 = -125 * 121133 / 24576`).
3. Two-way conjunction split for odd primes `7 ≤ p` (with `∃ q : ℤ, fermatQuotient p = q` supplied):
   - `H1`: Sun's first Franel-Bernoulli supercongruence modulo `p³` for `7 ≤ p`.
   - `H2`: Sun's second Franel-Fermat-quotient supercongruence modulo `p³` for `7 ≤ p`.
-/

namespace OMA.R_mo_343847_R1

open OMA.S_mo_343847

private lemma odd_prime_ne_two {p : ℕ} (hodd : Odd p) : p ≠ 2 := by
  rintro rfl
  rcases hodd with ⟨m, hm⟩
  omega

private lemma dvd_two_pow_pred_sub_one {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) :
    (p : ℤ) ∣ (2 : ℤ) ^ (p - 1) - 1 := by
  have hp_ne2 : p ≠ 2 := odd_prime_ne_two hodd
  have hnot_dvd : ¬ (p ∣ 2) := by
    intro hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.out.two_le
    omega
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    have hcast : ((2 : ℕ) : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr hnot_dvd
    simpa using hcast
  have hpow : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((2 : ℤ) ^ (p - 1) - 1) p).mp
  push_cast
  rw [hpow, sub_self]

private lemma fermatQuotient_isInt {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ q : ℤ, fermatQuotient p = q := by
  rcases @dvd_two_pow_pred_sub_one p (Fact.mk hp) hodd with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  unfold fermatQuotient
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcast : ((2 : ℚ) ^ (p - 1) - 1) = (p : ℚ) * (q : ℚ) := by
    exact_mod_cast hq
  rw [hcast, mul_div_cancel_left₀ (q : ℚ) hp_ne]

private lemma coprime_summand_denom {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    Nat.Coprime p (k * 8 ^ k) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_ne2 : p ≠ 2 := odd_prime_ne_two hodd
  have hnot_dvd_k : ¬ (p ∣ k) := by
    intro hdvd
    have hle : p ≤ k := Nat.le_of_dvd hk1 hdvd
    omega
  have hnot_dvd_2 : ¬ (p ∣ 2) := by
    intro hdvd
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hcop_k : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hnot_dvd_k
  have hcop_2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr hnot_dvd_2
  have hcop_8 : Nat.Coprime p 8 := by
    have h8 : (8 : ℕ) = 2 ^ 3 := by decide
    rw [h8]
    exact hcop_2.pow_right 3
  exact hcop_k.mul_right (hcop_8.pow_right k)

private lemma padicValRat_div_cube_nonneg_iff {p : ℕ} [hp : Fact p.Prime]
    {a : ℤ} {b : ℕ} (hcop : Nat.Coprime p b) :
    0 ≤ padicValRat p (((a : ℚ) / (b : ℕ)) / (p : ℚ) ^ 3) ↔ (p : ℤ) ^ 3 ∣ a := by
  have hb_ne0 : b ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hcop
    exact hp.out.ne_one hcop
  have hnot_dvd_b : ¬ (p ∣ b) := hp.out.coprime_iff_not_dvd.mp hcop
  have hval_b : padicValRat p (b : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnot_dvd_b, Nat.cast_zero]
  by_cases ha0 : a = 0
  · subst ha0
    simp
  · have ha_q : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    have hb_q : ((b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne0
    have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [padicValRat.div (div_ne_zero ha_q hb_q) (pow_ne_zero 3 hp_q),
      padicValRat.div ha_q hb_q, padicValRat.pow, padicValRat.self hp.out.one_lt,
      hval_b, sub_zero, padicValRat.of_int]
    have hdvd_iff : ((p : ℤ) ^ 3 ∣ a) ↔ p ^ 3 ∣ a.natAbs := by
      rw [← Int.natCast_pow, Int.ofNat_dvd_left]
    have hpow_val : p ^ 3 ∣ a.natAbs ↔ 3 ≤ padicValNat p a.natAbs := by
      rw [pow_dvd_iff_le_emultiplicity,
        ← padicValNat_eq_emultiplicity_of_ne_one hp.out.ne_one (Int.natAbs_ne_zero.mpr ha0),
        Nat.cast_le]
    rw [hdvd_iff, hpow_val]
    change (0 : ℤ) ≤ (padicValNat p a.natAbs : ℤ) - (3 : ℕ) * 1 ↔ 3 ≤ padicValNat p a.natAbs
    omega

private lemma franel_zero : franel 0 = 1 := by decide
private lemma franel_one : franel 1 = 2 := by decide
private lemma franel_two : franel 2 = 10 := by decide
private lemma franel_three : franel 3 = 56 := by decide
private lemma franel_four : franel 4 = 346 := by decide

private lemma fermatQuotient_three : fermatQuotient 3 = 1 := by
  unfold fermatQuotient
  norm_num

private lemma fermatQuotient_five : fermatQuotient 5 = 3 := by
  unfold fermatQuotient
  norm_num

private lemma sun_franel_three :
    (0 ≤ padicValRat 3
        ((∑ k ∈ Finset.Icc 1 (3 - 1), (franel (k - 1) : ℚ) / (k * 8 ^ (k - 1))
          - (-(3 : ℚ) ^ 2 * bernoulli (3 - 3))) / (3 : ℚ) ^ 3)) ∧
    (0 ≤ padicValRat 3
        ((∑ k ∈ Finset.Icc 1 (3 - 1), (franel k : ℚ) / (k * 8 ^ k)
          - (3 * fermatQuotient 3 - 3 / 2 * 3 * fermatQuotient 3 ^ 2
              + (3 : ℚ) ^ 2 * fermatQuotient 3 ^ 3)) / (3 : ℚ) ^ 3)) := by
  have hp3 : Nat.Prime 3 := by decide
  have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  refine ⟨?_, ?_⟩
  · have heq : (∑ k ∈ Finset.Icc 1 (3 - 1), (franel (k - 1) : ℚ) / (k * 8 ^ (k - 1))
        - (-(3 : ℚ) ^ 2 * bernoulli (3 - 3))) = ((81 : ℤ) : ℚ) / (8 : ℕ) := by
      rw [hIcc]
      simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton]
      norm_num [franel_zero, franel_one, bernoulli_zero]
    rw [heq]
    exact (@padicValRat_div_cube_nonneg_iff 3 (Fact.mk hp3) 81 8 (by decide)).mpr ⟨3, by norm_num⟩
  · have heq : (∑ k ∈ Finset.Icc 1 (3 - 1), (franel k : ℚ) / (k * 8 ^ k)
        - (3 * fermatQuotient 3 - 3 / 2 * 3 * fermatQuotient 3 ^ 2
            + (3 : ℚ) ^ 2 * fermatQuotient 3 ^ 3)) = ((-459 : ℤ) : ℚ) / (64 : ℕ) := by
      rw [hIcc]
      simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton]
      norm_num [franel_one, franel_two, fermatQuotient_three]
    rw [heq]
    exact (@padicValRat_div_cube_nonneg_iff 3 (Fact.mk hp3) (-459) 64 (by decide)).mpr
      ⟨-17, by norm_num⟩

private lemma sun_franel_five :
    (0 ≤ padicValRat 5
        ((∑ k ∈ Finset.Icc 1 (5 - 1), (franel (k - 1) : ℚ) / (k * 8 ^ (k - 1))
          - (-(5 : ℚ) ^ 2 * bernoulli (5 - 3))) / (5 : ℚ) ^ 3)) ∧
    (0 ≤ padicValRat 5
        ((∑ k ∈ Finset.Icc 1 (5 - 1), (franel k : ℚ) / (k * 8 ^ k)
          - (3 * fermatQuotient 5 - 3 / 2 * 5 * fermatQuotient 5 ^ 2
              + (5 : ℚ) ^ 2 * fermatQuotient 5 ^ 3)) / (5 : ℚ) ^ 3)) := by
  have hp5 : Nat.Prime 5 := by decide
  have hIcc : Finset.Icc 1 (5 - 1) = ({1, 2, 3, 4} : Finset ℕ) := by decide
  refine ⟨?_, ?_⟩
  · have heq : (∑ k ∈ Finset.Icc 1 (5 - 1), (franel (k - 1) : ℚ) / (k * 8 ^ (k - 1))
        - (-(5 : ℚ) ^ 2 * bernoulli (5 - 3))) = ((1375 : ℤ) : ℚ) / (256 : ℕ) := by
      rw [hIcc]
      have h1 : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) := by decide
      have h2 : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
      have h3 : (3 : ℕ) ∉ ({4} : Finset ℕ) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      have hb2 : bernoulli (5 - 3) = 1 / 6 := by
        simp [bernoulli_two]
      rw [hb2]
      norm_num [franel_zero, franel_one, franel_two, franel_three]
    rw [heq]
    exact (@padicValRat_div_cube_nonneg_iff 5 (Fact.mk hp5) 1375 256 (by decide)).mpr
      ⟨11, by norm_num⟩
  · have heq : (∑ k ∈ Finset.Icc 1 (5 - 1), (franel k : ℚ) / (k * 8 ^ k)
        - (3 * fermatQuotient 5 - 3 / 2 * 5 * fermatQuotient 5 ^ 2
            + (5 : ℚ) ^ 2 * fermatQuotient 5 ^ 3)) = ((-15141625 : ℤ) : ℚ) / (24576 : ℕ) := by
      rw [hIcc]
      have h1 : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) := by decide
      have h2 : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
      have h3 : (3 : ℕ) ∉ ({4} : Finset ℕ) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      norm_num [franel_one, franel_two, franel_three, franel_four, fermatQuotient_five]
    rw [heq]
    exact (@padicValRat_div_cube_nonneg_iff 5 (Fact.mk hp5) (-15141625) 24576 (by decide)).mpr
      ⟨-121133, by norm_num⟩

/-- Sun's first Franel-Bernoulli modulo-`p³` supercongruence for odd primes `7 ≤ p`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 7 ≤ p →
    0 ≤ padicValRat p
      ((∑ k ∈ Finset.Icc 1 (p - 1), (franel (k - 1) : ℚ) / (k * 8 ^ (k - 1))
        - (-(p : ℚ) ^ 2 * bernoulli (p - 3))) / (p : ℚ) ^ 3)

/-- Sun's second Franel-Fermat-quotient modulo-`p³` supercongruence for odd primes `7 ≤ p`
(with integrality `∃ q : ℤ, fermatQuotient p = q` supplied). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 7 ≤ p → (∃ q : ℤ, fermatQuotient p = q) →
    0 ≤ padicValRat p
      ((∑ k ∈ Finset.Icc 1 (p - 1), (franel k : ℚ) / (k * 8 ^ k)
        - (3 * fermatQuotient p - 3 / 2 * p * fermatQuotient p ^ 2
            + (p : ℚ) ^ 2 * fermatQuotient p ^ 3)) / (p : ℚ) ^ 3)

theorem main :
    H1 → H2 → type_of% @OMA.S_mo_343847.main := by
  intro h1 h2 p hp hodd
  by_cases hp7 : 7 ≤ p
  · exact ⟨h1 p hp hodd hp7, h2 p hp hodd hp7 (fermatQuotient_isInt hp hodd)⟩
  · have hp_le6 : p ≤ 6 := by omega
    have hp_ge2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exfalso
      rcases hodd with ⟨m, hm⟩
      omega
    · exact sun_franel_three
    · exfalso
      rcases hodd with ⟨m, hm⟩
      omega
    · exact sun_franel_five
    · exfalso
      rcases hodd with ⟨m, hm⟩
      omega

end OMA.R_mo_343847_R1
