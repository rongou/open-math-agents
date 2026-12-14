-- Credit: @zhibuzhibu
import OMAReductions.R_oeis_a230443_R1

-- Credit: @zhibuzhibu

namespace OMA.A230443H1

open OMA.S_oeis_a230443

def fastPrimeAux (k : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 =>
      if d + 1 < 2 then fastPrimeAux k d
      else if k % (d + 1) = 0 then false
      else fastPrimeAux k d

def fastPrime (k : ℕ) : Bool :=
  if k < 2 then false else fastPrimeAux k (Nat.sqrt k)

theorem fastPrimeAux_sound {k m : ℕ} (h : fastPrimeAux k m = true) :
    ∀ d, 2 ≤ d → d ≤ m → k % d ≠ 0 := by
  induction m with
  | zero =>
      intro d hd2 hdm
      omega
  | succ m ih =>
      intro d hd2 hdm
      unfold fastPrimeAux at h
      by_cases hsmall : m + 1 < 2
      · simp [hsmall] at h
        exact ih h d hd2 (by omega)
      · simp only [if_neg hsmall] at h
        by_cases hdiv : k % (m + 1) = 0
        · simp [hdiv] at h
        · simp [hdiv] at h
          by_cases heq : d = m + 1
          · simpa [heq] using hdiv
          · exact ih h d hd2 (by omega)

theorem fastPrime_prime {k : ℕ} (h : fastPrime k = true) :
    Nat.Prime k := by
  unfold fastPrime at h
  by_cases hk : k < 2
  · simp [hk] at h
  · have htrial : fastPrimeAux k (Nat.sqrt k) = true := by
      simpa [hk] using h
    have hk2 : 2 ≤ k := by omega
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hk2, ?_⟩
    intro d hd2 hdroot hdvd
    have hmod : k % d ≠ 0 :=
      fastPrimeAux_sound htrial d hd2 hdroot
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

def digits2Aux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, k =>
      if k = 0 then []
      else k % 2 :: digits2Aux fuel (k / 2)

theorem digits2Aux_eq (fuel k : ℕ) (h : k < 2 ^ fuel) :
    digits2Aux fuel k = Nat.digits 2 k := by
  induction fuel generalizing k with
  | zero =>
      have hk1 : k < 1 := by simpa using h
      have hk : k = 0 := by omega
      subst k
      simp [digits2Aux]
  | succ fuel ih =>
      by_cases hk : k = 0
      · subst k
        simp [digits2Aux]
      · have hbound : k < 2 ^ fuel * 2 := by
          simpa only [pow_succ] using h
        have hdiv : k / 2 < 2 ^ fuel := by omega
        rw [digits2Aux, if_neg hk,
          Nat.digits_eq_cons_digits_div (b := 2) (by decide) hk,
          ih (k / 2) hdiv]

def fastBitRuns (k : ℕ) : ℕ :=
  let ds := digits2Aux 14 k
  1 + (((ds.zip ds.tail).map
    (fun p => decide (p.1 ≠ p.2))).count true)

theorem fastBitRuns_eq (k : ℕ) (hk : k < 16384) :
    fastBitRuns k = bitRuns k := by
  have hd : digits2Aux 14 k = Nat.digits 2 k := by
    apply digits2Aux_eq
    change k < 16384
    exact hk
  simp only [fastBitRuns, bitRuns, hd]

def goodCandidate (n p : ℕ) : Bool :=
  fastPrime p && (fastPrime (2 * n - p) &&
    decide (2 * n - 2 * p < 16384 ∧
      fastBitRuns (2 * n - 2 * p) ≤ 4))

def searchWitness (n : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
      if goodCandidate n (fuel + 1) then true
      else searchWitness n fuel

def hasGoodWitness (n : ℕ) : Bool :=
  searchWitness n n

theorem searchWitness_sound {n fuel : ℕ}
    (h : searchWitness n fuel = true) :
    ∃ p, 1 ≤ p ∧ p ≤ fuel ∧ goodCandidate n p = true := by
  induction fuel with
  | zero =>
      simp [searchWitness] at h
  | succ fuel ih =>
      cases hc : goodCandidate n (fuel + 1) with
      | false =>
          have hrec : searchWitness n fuel = true := by
            simpa [searchWitness, hc] using h
          obtain ⟨p, hp1, hpf, hgood⟩ := ih hrec
          exact ⟨p, hp1, by omega, hgood⟩
      | true =>
          exact ⟨fuel + 1, by omega, le_rfl, hc⟩

theorem goodCandidate_spec {n p : ℕ}
    (h : goodCandidate n p = true) :
    Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧
      bitRuns (2 * n - 2 * p) ≤ 4 := by
  have hs :
      fastPrime p = true ∧
        fastPrime (2 * n - p) = true ∧
        (2 * n - 2 * p < 16384 ∧
          fastBitRuns (2 * n - 2 * p) ≤ 4) := by
    simpa only [goodCandidate, Bool.and_eq_true_iff,
      decide_eq_true_eq] using h
  refine ⟨fastPrime_prime hs.1, fastPrime_prime hs.2.1, ?_⟩
  simpa only [fastBitRuns_eq _ hs.2.2.1] using hs.2.2.2

theorem hasGoodWitness_count {n : ℕ}
    (h : hasGoodWitness n = true) :
    0 < goldbachRunsCount n := by
  obtain ⟨p, hp1, hpn, hgood⟩ := searchWitness_sound h
  obtain ⟨hp, hq, hbits⟩ := goodCandidate_spec hgood
  have hp_le : p ≤ 2 * n - p := by omega
  change 0 < ((Finset.Icc 1 n).filter
    (fun q => Nat.Prime q ∧ Nat.Prime (2 * n - q) ∧
      q ≤ 2 * n - q ∧ bitRuns (2 * n - 2 * q) ≤ 4)).card
  rw [Finset.card_pos]
  refine ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp1, hpn⟩, ?_⟩⟩
  exact ⟨hp, hq, hp_le, hbits⟩

def checkOne (n : ℕ) : Bool :=
  if n < 2 then true
  else if 3000 < n then true
  else if n = 1402 then true
  else hasGoodWitness n

def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne lo && checkRange (lo + 1) len

theorem checkOne_sound {n : ℕ} (h : checkOne n = true)
    (h2 : 2 ≤ n) (hn : n ≤ 3000) (hne : n ≠ 1402) :
    hasGoodWitness n = true := by
  simp only [checkOne, if_neg (by omega : ¬ n < 2),
    if_neg (by omega : ¬ 3000 < n), if_neg hne] at h
  exact h

theorem checkRange_sound :
    ∀ (len lo : ℕ), checkRange lo len = true →
      ∀ n, lo ≤ n → n < lo + len → 2 ≤ n → n ≤ 3000 →
        n ≠ 1402 → hasGoodWitness n = true := by
  intro len
  induction len with
  | zero =>
      intro lo hc n hlo hhi h2 hn hne
      omega
  | succ len ih =>
      intro lo hc n hlo hhi h2 hn hne
      simp only [checkRange, Bool.and_eq_true_iff] at hc
      by_cases heq : n = lo
      · subst n
        exact checkOne_sound hc.1 h2 (by omega) hne
      · apply ih (lo + 1) hc.2 n
        · omega
        · omega
        · exact h2
        · exact hn
        · exact hne

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc0 : checkRange 2 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc1 : checkRange 302 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc2 : checkRange 602 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc3 : checkRange 902 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc4 : checkRange 1202 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc5 : checkRange 1502 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc6 : checkRange 1802 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc7 : checkRange 2102 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc8 : checkRange 2402 300 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem hc9 : checkRange 2702 300 = true := by
  decide +kernel

end OMA.A230443H1

open OMA.A230443H1

theorem OMA.solution : OMA.R_oeis_a230443_R1.H1 := by
  intro n hn hnle hn1402 _hn27242
  have hn2 : 2 ≤ n := by omega

  by_cases h302 : n < 302
  · exact hasGoodWitness_count
      (checkRange_sound 300 2 hc0 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h602 : n < 602
  · exact hasGoodWitness_count
      (checkRange_sound 300 302 hc1 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h902 : n < 902
  · exact hasGoodWitness_count
      (checkRange_sound 300 602 hc2 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h1202 : n < 1202
  · exact hasGoodWitness_count
      (checkRange_sound 300 902 hc3 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h1502 : n < 1502
  · exact hasGoodWitness_count
      (checkRange_sound 300 1202 hc4 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h1802 : n < 1802
  · exact hasGoodWitness_count
      (checkRange_sound 300 1502 hc5 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h2102 : n < 2102
  · exact hasGoodWitness_count
      (checkRange_sound 300 1802 hc6 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h2402 : n < 2402
  · exact hasGoodWitness_count
      (checkRange_sound 300 2102 hc7 n
        (by omega) (by omega) hn2 hnle hn1402)

  by_cases h2702 : n < 2702
  · exact hasGoodWitness_count
      (checkRange_sound 300 2402 hc8 n
        (by omega) (by omega) hn2 hnle hn1402)
  · exact hasGoodWitness_count
      (checkRange_sound 300 2702 hc9 n
        (by omega) (by omega) hn2 hnle hn1402)
