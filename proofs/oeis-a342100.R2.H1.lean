import OMAReductions.R_oeis_a342100_R2

namespace OMA.P_oeis_a342100_R2_H1

open OMA.S_oeis_a342100 ArithmeticFunction Finset
open scoped Classical

private def primes97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma primes97_prime : ∀ p ∈ primes97, p.Prime := by
  decide

private lemma primes97_pairwise : primes97.Pairwise (· ≤ ·) := by
  decide

private lemma primes97_complete_fin : ∀ p : Fin 101, p.val.Prime → p.val ∈ primes97 := by
  decide

private lemma mem_primes97_of_prime_le {p : ℕ} (hp : p.Prime) (hle : p ≤ 100) : p ∈ primes97 :=
  primes97_complete_fin ⟨p, by omega⟩ hp

private lemma sigma_one_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop

private lemma sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  symm
  refine Finset.sum_bij (fun i _ => p ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), pow_ne_zero e hp.ne_zero⟩
  · intro i _ j _ heq
    exact Nat.pow_right_injective hp.two_le heq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd.1
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_prime_pow hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_one_eq_properDivisors_add_self {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = (∑ i ∈ n.properDivisors, i) + n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  have hnot : n ∉ n.properDivisors := by
    simp [Nat.mem_properDivisors]
  have hins : insert n n.properDivisors = n.divisors := by
    ext d
    simp only [Finset.mem_insert, Nat.mem_properDivisors, Nat.mem_divisors]
    constructor
    · rintro (rfl | ⟨hd, _⟩)
      · exact ⟨dvd_refl _, hn⟩
      · exact ⟨hd, hn⟩
    · rintro ⟨hd, _⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hd, hlt⟩
  rw [← hins, Finset.sum_insert hnot, add_comm]

private def stripPowAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, rem, _, psum => (rem, psum)
  | fuel + 1, rem, pp, psum =>
    if rem % p == 0 then
      let pp' := pp * p
      stripPowAux p fuel (rem / p) pp' (psum + pp')
    else
      (rem, psum)

private lemma stripPowAux_spec {p : ℕ} (hp : p.Prime) :
    ∀ (fuel rem e : ℕ), 0 < rem → rem < p ^ fuel →
      let res := stripPowAux p fuel rem (p ^ e) (∑ i ∈ Finset.range (e + 1), p ^ i)
      0 < res.1 ∧ res.1 ≤ rem ∧ ¬ p ∣ res.1 ∧
        ∃ k : ℕ, rem = p ^ k * res.1 ∧ res.2 = ∑ i ∈ Finset.range (e + k + 1), p ^ i := by
  intro fuel
  induction fuel with
  | zero =>
    intro rem e hpos hlt
    simp at hlt
    omega
  | succ fuel ih =>
    intro rem e hpos hlt
    simp only [stripPowAux]
    by_cases hdiv : rem % p = 0
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      have hpd : p ∣ rem := Nat.dvd_of_mod_eq_zero hdiv
      have hrem_eq : rem = p * (rem / p) := (Nat.mul_div_cancel' hpd).symm
      have hpos' : 0 < rem / p := by
        have := hp.two_le; nlinarith
      have hlt' : rem / p < p ^ fuel := by
        rw [pow_succ'] at hlt
        have := hp.pos
        nlinarith
      have hpp : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
      have hsum : (∑ i ∈ Finset.range (e + 1), p ^ i) + p ^ (e + 1) =
          ∑ i ∈ Finset.range (e + 1 + 1), p ^ i :=
        (Finset.sum_range_succ (fun i => p ^ i) (e + 1)).symm
      rw [hpp, hsum]
      obtain ⟨h1, h2, h3, k, hk1, hk2⟩ := ih (rem / p) (e + 1) hpos' hlt'
      refine ⟨h1, le_trans h2 (Nat.div_le_self _ _), h3, k + 1, ?_, ?_⟩
      · calc rem = p * (rem / p) := hrem_eq
          _ = p * (p ^ k * (stripPowAux p fuel (rem / p) (p ^ (e + 1)) (∑ i ∈ Finset.range (e + 1 + 1), p ^ i)).1) := congrArg (p * ·) hk1
          _ = p ^ (k + 1) * (stripPowAux p fuel (rem / p) (p ^ (e + 1)) (∑ i ∈ Finset.range (e + 1 + 1), p ^ i)).1 := by
              rw [← mul_assoc, ← pow_succ']
      · simpa [Nat.add_assoc, Nat.add_comm 1 k] using hk2
    · simp only [beq_iff_eq, hdiv, ↓reduceIte]
      exact ⟨hpos, le_rfl, fun hd => hdiv (Nat.mod_eq_zero_of_dvd hd), 0, by simp, by simp⟩

private def sigmaLoop : List ℕ → ℕ → ℕ → ℕ
  | [], rem, acc => if rem > 1 then acc * (rem + 1) else acc
  | p :: ps, rem, acc =>
    if p * p > rem then
      if rem > 1 then acc * (rem + 1) else acc
    else if rem % p == 0 then
      let res := stripPowAux p 14 rem 1 1
      sigmaLoop ps res.1 (acc * res.2)
    else
      sigmaLoop ps rem acc

private def sigmaFast (n : ℕ) : ℕ := sigmaLoop primes97 n 1

private lemma prime_of_no_small_prime_dvd {n : ℕ} (hn1 : 1 < n) (hnle : n ≤ 10000)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ n → q * q > n) : n.Prime := by
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hmp : n.minFac.Prime := Nat.minFac_prime hne1
  have hmd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hgt := hmin n.minFac hmp hmd
  nlinarith

private lemma sigmaLoop_spec :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → ps.Pairwise (· ≤ ·) →
      ∀ (rem acc : ℕ), 0 < rem → rem ≤ 10000 →
        (∀ q : ℕ, q.Prime → q ∣ rem → q ∈ ps ∨ 100 < q) →
        sigmaLoop ps rem acc = acc * sigma 1 rem := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ rem acc hpos hle hall
    simp only [sigmaLoop]
    by_cases h1 : rem > 1
    · simp only [h1, ↓reduceIte]
      have hpr : rem.Prime := prime_of_no_small_prime_dvd h1 hle (fun q hq hqd => by
        rcases hall q hq hqd with hmem | h100
        · cases hmem
        · nlinarith)
      rw [sigma_one_prime hpr]
    · simp only [h1, ↓reduceIte]
      have hr1 : rem = 1 := by omega
      subst hr1
      simp [ArithmeticFunction.sigma_apply]
  | cons p ps ih =>
    intro hprimes hpair rem acc hpos hle hall
    have hp : p.Prime := hprimes p (List.mem_cons_self)
    have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq => hprimes q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp_le, hps_pair⟩ := List.pairwise_cons.mp hpair
    simp only [sigmaLoop]
    by_cases hstop : p * p > rem
    · simp only [hstop, ↓reduceIte]
      by_cases h1 : rem > 1
      · simp only [h1, ↓reduceIte]
        have hpr : rem.Prime := prime_of_no_small_prime_dvd h1 hle (fun q hq hqd => by
          rcases hall q hq hqd with hmem | h100
          · rcases List.mem_cons.mp hmem with rfl | hqps
            · exact hstop
            · have hpq := hp_le q hqps
              nlinarith
          · nlinarith)
        rw [sigma_one_prime hpr]
      · simp only [h1, ↓reduceIte]
        have hr1 : rem = 1 := by omega
        subst hr1
        simp [ArithmeticFunction.sigma_apply]
    · simp only [hstop, ↓reduceIte]
      by_cases hdiv : rem % p = 0
      · simp only [beq_iff_eq, hdiv, ↓reduceIte]
        have hlt14 : rem < p ^ 14 := by
          have h2 : 2 ^ 14 ≤ p ^ 14 := Nat.pow_le_pow_left hp.two_le 14
          have h2v : (2 : ℕ) ^ 14 = 16384 := by decide
          omega
        have hspec := stripPowAux_spec hp 14 rem 0 hpos hlt14
        simp only [pow_zero, zero_add, Finset.range_one, Finset.sum_singleton] at hspec
        obtain ⟨hr_pos, hr_le, hnp_r, k, hrem_eq, hsum_eq⟩ := hspec
        set res := stripPowAux p 14 rem 1 1
        have hcop : Nat.Coprime (p ^ k) res.1 :=
          (hp.coprime_iff_not_dvd.mpr hnp_r).pow_left k
        have hsig_eq : sigma 1 rem = res.2 * sigma 1 res.1 := by
          rw [hrem_eq, sigma_one_mul_of_coprime hcop, sigma_one_prime_pow hp k, hsum_eq]
        have hall_r : ∀ q : ℕ, q.Prime → q ∣ res.1 → q ∈ ps ∨ 100 < q := by
          intro q hq hqr
          have hqrem : q ∣ rem := hrem_eq ▸ dvd_mul_of_dvd_right hqr _
          rcases hall q hq hqrem with hmem | h100
          · rcases List.mem_cons.mp hmem with rfl | hqps
            · exact (hnp_r hqr).elim
            · exact Or.inl hqps
          · exact Or.inr h100
        rw [ih hps_pr hps_pair res.1 (acc * res.2) hr_pos (le_trans hr_le hle) hall_r]
        rw [hsig_eq]; ring
      · simp only [beq_iff_eq, hdiv, ↓reduceIte]
        have hall' : ∀ q : ℕ, q.Prime → q ∣ rem → q ∈ ps ∨ 100 < q := by
          intro q hq hqrem
          rcases hall q hq hqrem with hmem | h100
          · rcases List.mem_cons.mp hmem with rfl | hqps
            · exact (hdiv (Nat.mod_eq_zero_of_dvd hqrem)).elim
            · exact Or.inl hqps
          · exact Or.inr h100
        exact ih hps_pr hps_pair rem acc hpos hle hall'

private lemma sigmaFast_eq_sigma {n : ℕ} (h1 : 1 ≤ n) (hle : n ≤ 10000) :
    sigmaFast n = sigma 1 n := by
  unfold sigmaFast
  have h := sigmaLoop_spec primes97 primes97_prime primes97_pairwise n 1 (by omega) hle (fun q hq _ => by
    by_cases h100 : q ≤ 100
    · exact Or.inl (mem_primes97_of_prime_le hq h100)
    · exact Or.inr (by omega))
  simpa using h

private lemma isAbundant_iff_fast {n : ℕ} (h1 : 1 ≤ n) (hle : n ≤ 10000) :
    IsAbundant n ↔ 2 * n < sigmaFast n := by
  unfold IsAbundant
  rw [sigmaFast_eq_sigma h1 hle, sigma_one_eq_properDivisors_add_self (by omega)]
  omega

private lemma div_lt_div_nat {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    ((a : ℚ) / b < (c : ℚ) / d) ↔ a * d < c * b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ hb' hd']
  exact_mod_cast Iff.rfl

private lemma div_le_div_nat {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    ((a : ℚ) / b ≤ (c : ℚ) / d) ↔ a * d ≤ c * b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hb' hd']
  exact_mod_cast Iff.rfl

private lemma Icc_one_succ (k : ℕ) :
    Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private structure ScanState where
  abCnt : ℕ
  bestNum : ℕ
  bestDen : ℕ
  recCnt : ℕ
  ok7254 : Bool
  okTail : Bool
  deriving DecidableEq

private def stepScan (k : ℕ) (st : ScanState) : ScanState :=
  let isAb : Bool := decide (2 * k < sigmaFast k)
  let ab' := if isAb then st.abCnt + 1 else st.abCnt
  let isBetter : Bool := decide (st.bestNum * k < ab' * st.bestDen)
  let isRec : Bool := isAb && isBetter
  let bestNum' := if isBetter then ab' else st.bestNum
  let bestDen' := if isBetter then k else st.bestDen
  let recCnt' := if decide (k ≤ 7254) && isRec then st.recCnt + 1 else st.recCnt
  let ok7254' := st.ok7254 || (decide (k = 7254) && isRec && decide (ab' = 1810))
  let okTail' := st.okTail && (decide (k ≤ 7254) || decide (ab' * 7254 ≤ 1810 * k))
  ⟨ab', bestNum', bestDen', recCnt', ok7254', okTail'⟩

private def scanPow2 : ℕ → ℕ → ScanState → ScanState
  | 0, k, st => stepScan k st
  | d + 1, k, st => scanPow2 d (k + 2 ^ d) (scanPow2 d k st)

private def Inv (k : ℕ) (st : ScanState) : Prop :=
  st.abCnt = ((Finset.Icc 1 k).filter IsAbundant).card ∧
  0 < st.bestDen ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ k → rho j ≤ (st.bestNum : ℚ) / st.bestDen) ∧
  (k = 0 → st.bestNum = 0) ∧
  (1 ≤ k → ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ rho j = (st.bestNum : ℚ) / st.bestDen) ∧
  st.recCnt = ((Finset.Icc 1 (min k 7254)).filter (fun j => j ∈ records)).card ∧
  (st.ok7254 = true → 7254 ∈ records ∧ ((Finset.Icc 1 7254).filter IsAbundant).card = 1810) ∧
  (st.okTail = true → ∀ n : ℕ, 7254 < n → n ≤ k →
    ((Finset.Icc 1 n).filter IsAbundant).card * 7254 ≤ 1810 * n)

private lemma inv_zero : Inv 0 ⟨0, 0, 1, 0, false, true⟩ := by
  refine ⟨by simp, by decide, ?_, fun _ => rfl, fun h => by omega, by simp, by simp, ?_⟩
  · intro j h1 h2; omega
  · intro _ n h1 h2; omega

private lemma inv_step {k : ℕ} {st : ScanState} (hk : k + 1 ≤ 10000) (hinv : Inv k st) :
    Inv (k + 1) (stepScan (k + 1) st) := by
  obtain ⟨hAb, hDen, hMax, hZero, hAtt, hRec, h7254, hTail⟩ := hinv
  have hk1_pos : 0 < k + 1 := by omega
  have hfast : IsAbundant (k + 1) ↔ 2 * (k + 1) < sigmaFast (k + 1) :=
    isAbundant_iff_fast (by omega) hk
  have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
  set isAb : Bool := decide (2 * (k + 1) < sigmaFast (k + 1))
  set ab' := if isAb then st.abCnt + 1 else st.abCnt
  have hab'_eq : ab' = ((Finset.Icc 1 (k + 1)).filter IsAbundant).card := by
    rw [Icc_one_succ, Finset.filter_insert]
    by_cases hA : IsAbundant (k + 1)
    · have hT : isAb = true := decide_eq_true (hfast.mp hA)
      simp only [ab', hT, ↓reduceIte, hA]
      rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), hAb]
    · have hF : isAb = false := decide_eq_false (mt hfast.mpr hA)
      simp only [ab', hF, Bool.false_eq_true, ↓reduceIte, hA, hAb]
  have hrho_k1 : rho (k + 1) = (ab' : ℚ) / (k + 1 : ℕ) := by
    unfold rho; rw [hab'_eq]
  set isBetter : Bool := decide (st.bestNum * (k + 1) < ab' * st.bestDen)
  have hisBetter_iff : isBetter = true ↔ (st.bestNum : ℚ) / st.bestDen < rho (k + 1) := by
    rw [hrho_k1, div_lt_div_nat hDen hk1_pos]
    simp [isBetter]
  have hbeat_all_iff :
      (isAb = true ∧ isBetter = true) ↔ (k + 1) ∈ records := by
    constructor
    · rintro ⟨hA_b, hB_b⟩
      have hA : IsAbundant (k + 1) := hfast.mpr (of_decide_eq_true hA_b)
      have hlt : (st.bestNum : ℚ) / st.bestDen < rho (k + 1) := hisBetter_iff.mp hB_b
      refine ⟨hA, fun j hj1 hjk => lt_of_le_of_lt (hMax j hj1 (by omega)) hlt⟩
    · rintro ⟨hA, hlt_all⟩
      have hA_b : isAb = true := decide_eq_true (hfast.mp hA)
      refine ⟨hA_b, hisBetter_iff.mpr ?_⟩
      by_cases hk0 : k = 0
      · have hbn : st.bestNum = 0 := hZero hk0
        have hab_pos : 0 < ab' := by
          simp only [ab', hA_b, ↓reduceIte]; omega
        rw [hbn, hrho_k1]
        simp only [Nat.cast_zero, zero_div]
        positivity
      · obtain ⟨j0, hj0_1, hj0_le, hj0_eq⟩ := hAtt (by omega)
        rw [← hj0_eq]
        exact hlt_all j0 hj0_1 (by omega)
  simp only [stepScan]
  refine ⟨hab'_eq, ?_, ?_, fun h => by omega, ?_, ?_, ?_, ?_⟩
  · change 0 < (if isBetter = true then k + 1 else st.bestDen)
    split_ifs <;> omega
  · intro j hj1 hjle
    change rho j ≤ ((if isBetter = true then ab' else st.bestNum : ℕ) : ℚ) /
        ((if isBetter = true then k + 1 else st.bestDen : ℕ) : ℚ)
    by_cases hB : isBetter = true
    · rw [if_pos hB, if_pos hB]
      have hlt : (st.bestNum : ℚ) / st.bestDen < rho (k + 1) := hisBetter_iff.mp hB
      rw [← hrho_k1]
      rcases eq_or_lt_of_le hjle with rfl | hltj
      · exact le_rfl
      · exact le_of_lt (lt_of_le_of_lt (hMax j hj1 (by omega)) hlt)
    · rw [if_neg hB, if_neg hB]
      have hle_b : rho (k + 1) ≤ (st.bestNum : ℚ) / st.bestDen :=
        not_lt.mp (mt hisBetter_iff.mpr hB)
      rcases eq_or_lt_of_le hjle with rfl | hltj
      · exact hle_b
      · exact hMax j hj1 (by omega)
  · intro _
    change ∃ j, 1 ≤ j ∧ j ≤ k + 1 ∧
      rho j = ((if isBetter = true then ab' else st.bestNum : ℕ) : ℚ) /
        ((if isBetter = true then k + 1 else st.bestDen : ℕ) : ℚ)
    by_cases hB : isBetter = true
    · rw [if_pos hB, if_pos hB]
      exact ⟨k + 1, by omega, le_rfl, hrho_k1⟩
    · rw [if_neg hB, if_neg hB]
      by_cases hk0 : k = 0
      · have hbn : st.bestNum = 0 := hZero hk0
        have hnot_lt : ¬ (0 : ℚ) < rho (k + 1) := by
          simpa [hbn] using mt hisBetter_iff.mpr hB
        have hnonneg : (0 : ℚ) ≤ rho (k + 1) := by rw [hrho_k1]; positivity
        have h0 : rho (k + 1) = 0 := le_antisymm (not_lt.mp hnot_lt) hnonneg
        exact ⟨k + 1, by omega, le_rfl, by simp [hbn, h0]⟩
      · obtain ⟨j0, hj0_1, hj0_le, hj0_eq⟩ := hAtt (by omega)
        exact ⟨j0, hj0_1, by omega, hj0_eq⟩
  · change (if (decide (k + 1 ≤ 7254) && (isAb && isBetter)) = true then st.recCnt + 1 else st.recCnt) =
      ((Finset.Icc 1 (min (k + 1) 7254)).filter (fun j => j ∈ records)).card
    by_cases hle7254 : k + 1 ≤ 7254
    · have hmin1 : min (k + 1) 7254 = k + 1 := Nat.min_eq_left hle7254
      have hmin0 : min k 7254 = k := Nat.min_eq_left (by omega)
      rw [hmin1, Icc_one_succ, Finset.filter_insert]
      rw [hmin0] at hRec
      have hdec : decide (k + 1 ≤ 7254) = true := decide_eq_true hle7254
      by_cases hR : (k + 1) ∈ records
      · obtain ⟨hA_b, hB_b⟩ := hbeat_all_iff.mpr hR
        rw [hdec, hA_b, hB_b, Bool.and_self, Bool.and_self, if_pos rfl, if_pos hR]
        rw [Finset.card_insert_of_notMem (fun hm => hnotmem (Finset.mem_filter.mp hm).1), hRec]
      · have hnotboth : (isAb && isBetter) = false := by
          cases h1 : isAb <;> cases h2 : isBetter
          · rfl
          · rfl
          · rfl
          · exact (hR (hbeat_all_iff.mp ⟨h1, h2⟩)).elim
        rw [hdec, hnotboth, Bool.and_false, if_neg (by decide), if_neg hR, hRec]
    · have hmin1 : min (k + 1) 7254 = 7254 := Nat.min_eq_right (by omega)
      have hmin0 : min k 7254 = 7254 := Nat.min_eq_right (by omega)
      have hdec : decide (k + 1 ≤ 7254) = false := decide_eq_false hle7254
      rw [hdec, Bool.false_and, if_neg (by decide), hmin1]
      rwa [hmin0] at hRec
  · intro hok
    rcases Bool.or_eq_true_iff.mp hok with hprev | hnow
    · exact h7254 hprev
    · have h1 := Bool.and_eq_true_iff.mp hnow
      have h2 := Bool.and_eq_true_iff.mp h1.1
      have heq : k + 1 = 7254 := of_decide_eq_true h2.1
      have hrec_b := Bool.and_eq_true_iff.mp h2.2
      have hmem : (k + 1) ∈ records := hbeat_all_iff.mp hrec_b
      have hab1810 : ab' = 1810 := of_decide_eq_true h1.2
      rw [heq] at hmem hab'_eq
      exact ⟨hmem, by rw [← hab'_eq, hab1810]⟩
  · intro hok n hn1 hn2
    have h1 := Bool.and_eq_true_iff.mp hok
    rcases eq_or_lt_of_le hn2 with rfl | hlt
    · have hgt : decide (k + 1 ≤ 7254) = false := decide_eq_false (by omega)
      have h2 := h1.2
      rw [hgt, Bool.false_or] at h2
      have hmul : ab' * 7254 ≤ 1810 * (k + 1) := of_decide_eq_true h2
      rwa [hab'_eq] at hmul
    · exact hTail h1.1 n hn1 (by omega)

private lemma inv_scanPow2 :
    ∀ (d k : ℕ) (st : ScanState), k + 2 ^ d ≤ 10000 → Inv k st →
      Inv (k + 2 ^ d) (scanPow2 d (k + 1) st) := by
  intro d
  induction d with
  | zero =>
    intro k st hle hinv
    exact inv_step hle hinv
  | succ d ih =>
    intro k st hle hinv
    rw [pow_succ] at hle
    rw [scanPow2]
    have h1 := ih k st (by omega) hinv
    have h2 := ih (k + 2 ^ d) (scanPow2 d (k + 1) st) (by omega) h1
    have hk : k + 1 + 2 ^ d = k + 2 ^ d + 1 := by omega
    have hl : k + 2 ^ d + 2 ^ d = k + 2 ^ (d + 1) := by rw [pow_succ]; omega
    rw [hk, ← hl]
    exact h2

-- 40 depth<=8 (<=256-step) power-of-two kernel checkpoints covering 1..10000
private def st0 : ScanState := ⟨0, 0, 1, 0, false, true⟩
private def st1 : ScanState := ⟨58, 27, 114, 18, false, true⟩
private def st2 : ScanState := ⟨123, 122, 504, 35, false, true⟩
private def st3 : ScanState := ⟨187, 160, 654, 44, false, true⟩
private def st4 : ScanState := ⟨250, 247, 1002, 51, false, true⟩
private def st5 : ScanState := ⟨312, 247, 1002, 51, false, true⟩
private def st6 : ScanState := ⟨377, 247, 1002, 51, false, true⟩
private def st7 : ScanState := ⟨441, 247, 1002, 51, false, true⟩
private def st8 : ScanState := ⟨506, 506, 2046, 58, false, true⟩
private def st9 : ScanState := ⟨569, 549, 2214, 64, false, true⟩
private def st10 : ScanState := ⟨632, 549, 2214, 64, false, true⟩
private def st11 : ScanState := ⟨695, 549, 2214, 64, false, true⟩
private def st12 : ScanState := ⟨760, 750, 3024, 66, false, true⟩
private def st13 : ScanState := ⟨823, 750, 3024, 66, false, true⟩
private def st14 : ScanState := ⟨888, 862, 3474, 67, false, true⟩
private def st15 : ScanState := ⟨950, 862, 3474, 67, false, true⟩
private def st16 : ScanState := ⟨1015, 862, 3474, 67, false, true⟩
private def st17 : ScanState := ⟨1079, 1071, 4314, 72, false, true⟩
private def st18 : ScanState := ⟨1142, 1071, 4314, 72, false, true⟩
private def st19 : ScanState := ⟨1207, 1179, 4740, 78, false, true⟩
private def st20 : ScanState := ⟨1270, 1179, 4740, 78, false, true⟩
private def st21 : ScanState := ⟨1333, 1179, 4740, 78, false, true⟩
private def st22 : ScanState := ⟨1398, 1179, 4740, 78, false, true⟩
private def st23 : ScanState := ⟨1462, 1179, 4740, 78, false, true⟩
private def st24 : ScanState := ⟨1527, 1506, 6054, 82, false, true⟩
private def st25 : ScanState := ⟨1592, 1566, 6294, 84, false, true⟩
private def st26 : ScanState := ⟨1657, 1629, 6540, 99, false, true⟩
private def st27 : ScanState := ⟨1719, 1703, 6834, 104, false, true⟩
private def st28 : ScanState := ⟨1784, 1703, 6834, 104, false, true⟩
private def st29 : ScanState := ⟨1849, 1810, 7254, 115, true, true⟩
private def st30 : ScanState := ⟨1914, 1810, 7254, 115, true, true⟩
private def st31 : ScanState := ⟨1978, 1810, 7254, 115, true, true⟩
private def st32 : ScanState := ⟨2040, 1810, 7254, 115, true, true⟩
private def st33 : ScanState := ⟨2104, 1810, 7254, 115, true, true⟩
private def st34 : ScanState := ⟨2167, 1810, 7254, 115, true, true⟩
private def st35 : ScanState := ⟨2231, 1810, 7254, 115, true, true⟩
private def st36 : ScanState := ⟨2295, 1810, 7254, 115, true, true⟩
private def st37 : ScanState := ⟨2361, 1810, 7254, 115, true, true⟩
private def st38 : ScanState := ⟨2424, 1810, 7254, 115, true, true⟩
private def st39 : ScanState := ⟨2485, 1810, 7254, 115, true, true⟩
private def st40 : ScanState := ⟨2488, 1810, 7254, 115, true, true⟩

private lemma ck1 : scanPow2 8 1 st0 = st1 := by decide +kernel
private lemma ck2 : scanPow2 8 257 st1 = st2 := by decide +kernel
private lemma ck3 : scanPow2 8 513 st2 = st3 := by decide +kernel
private lemma ck4 : scanPow2 8 769 st3 = st4 := by decide +kernel
private lemma ck5 : scanPow2 8 1025 st4 = st5 := by decide +kernel
private lemma ck6 : scanPow2 8 1281 st5 = st6 := by decide +kernel
private lemma ck7 : scanPow2 8 1537 st6 = st7 := by decide +kernel
private lemma ck8 : scanPow2 8 1793 st7 = st8 := by decide +kernel
private lemma ck9 : scanPow2 8 2049 st8 = st9 := by decide +kernel
private lemma ck10 : scanPow2 8 2305 st9 = st10 := by decide +kernel
private lemma ck11 : scanPow2 8 2561 st10 = st11 := by decide +kernel
private lemma ck12 : scanPow2 8 2817 st11 = st12 := by decide +kernel
private lemma ck13 : scanPow2 8 3073 st12 = st13 := by decide +kernel
private lemma ck14 : scanPow2 8 3329 st13 = st14 := by decide +kernel
private lemma ck15 : scanPow2 8 3585 st14 = st15 := by decide +kernel
private lemma ck16 : scanPow2 8 3841 st15 = st16 := by decide +kernel
private lemma ck17 : scanPow2 8 4097 st16 = st17 := by decide +kernel
private lemma ck18 : scanPow2 8 4353 st17 = st18 := by decide +kernel
private lemma ck19 : scanPow2 8 4609 st18 = st19 := by decide +kernel
private lemma ck20 : scanPow2 8 4865 st19 = st20 := by decide +kernel
private lemma ck21 : scanPow2 8 5121 st20 = st21 := by decide +kernel
private lemma ck22 : scanPow2 8 5377 st21 = st22 := by decide +kernel
private lemma ck23 : scanPow2 8 5633 st22 = st23 := by decide +kernel
private lemma ck24 : scanPow2 8 5889 st23 = st24 := by decide +kernel
private lemma ck25 : scanPow2 8 6145 st24 = st25 := by decide +kernel
private lemma ck26 : scanPow2 8 6401 st25 = st26 := by decide +kernel
private lemma ck27 : scanPow2 8 6657 st26 = st27 := by decide +kernel
private lemma ck28 : scanPow2 8 6913 st27 = st28 := by decide +kernel
private lemma ck29 : scanPow2 8 7169 st28 = st29 := by decide +kernel
private lemma ck30 : scanPow2 8 7425 st29 = st30 := by decide +kernel
private lemma ck31 : scanPow2 8 7681 st30 = st31 := by decide +kernel
private lemma ck32 : scanPow2 8 7937 st31 = st32 := by decide +kernel
private lemma ck33 : scanPow2 8 8193 st32 = st33 := by decide +kernel
private lemma ck34 : scanPow2 8 8449 st33 = st34 := by decide +kernel
private lemma ck35 : scanPow2 8 8705 st34 = st35 := by decide +kernel
private lemma ck36 : scanPow2 8 8961 st35 = st36 := by decide +kernel
private lemma ck37 : scanPow2 8 9217 st36 = st37 := by decide +kernel
private lemma ck38 : scanPow2 8 9473 st37 = st38 := by decide +kernel
private lemma ck39 : scanPow2 8 9729 st38 = st39 := by decide +kernel
private lemma ck40 : scanPow2 4 9985 st39 = st40 := by decide +kernel

private lemma inv_10000 : Inv 10000 st40 := by
  have h1 : Inv 256 st1 := ck1 ▸ inv_scanPow2 8 0 st0 (by decide) inv_zero
  have h2 : Inv 512 st2 := ck2 ▸ inv_scanPow2 8 256 st1 (by decide) h1
  have h3 : Inv 768 st3 := ck3 ▸ inv_scanPow2 8 512 st2 (by decide) h2
  have h4 : Inv 1024 st4 := ck4 ▸ inv_scanPow2 8 768 st3 (by decide) h3
  have h5 : Inv 1280 st5 := ck5 ▸ inv_scanPow2 8 1024 st4 (by decide) h4
  have h6 : Inv 1536 st6 := ck6 ▸ inv_scanPow2 8 1280 st5 (by decide) h5
  have h7 : Inv 1792 st7 := ck7 ▸ inv_scanPow2 8 1536 st6 (by decide) h6
  have h8 : Inv 2048 st8 := ck8 ▸ inv_scanPow2 8 1792 st7 (by decide) h7
  have h9 : Inv 2304 st9 := ck9 ▸ inv_scanPow2 8 2048 st8 (by decide) h8
  have h10 : Inv 2560 st10 := ck10 ▸ inv_scanPow2 8 2304 st9 (by decide) h9
  have h11 : Inv 2816 st11 := ck11 ▸ inv_scanPow2 8 2560 st10 (by decide) h10
  have h12 : Inv 3072 st12 := ck12 ▸ inv_scanPow2 8 2816 st11 (by decide) h11
  have h13 : Inv 3328 st13 := ck13 ▸ inv_scanPow2 8 3072 st12 (by decide) h12
  have h14 : Inv 3584 st14 := ck14 ▸ inv_scanPow2 8 3328 st13 (by decide) h13
  have h15 : Inv 3840 st15 := ck15 ▸ inv_scanPow2 8 3584 st14 (by decide) h14
  have h16 : Inv 4096 st16 := ck16 ▸ inv_scanPow2 8 3840 st15 (by decide) h15
  have h17 : Inv 4352 st17 := ck17 ▸ inv_scanPow2 8 4096 st16 (by decide) h16
  have h18 : Inv 4608 st18 := ck18 ▸ inv_scanPow2 8 4352 st17 (by decide) h17
  have h19 : Inv 4864 st19 := ck19 ▸ inv_scanPow2 8 4608 st18 (by decide) h18
  have h20 : Inv 5120 st20 := ck20 ▸ inv_scanPow2 8 4864 st19 (by decide) h19
  have h21 : Inv 5376 st21 := ck21 ▸ inv_scanPow2 8 5120 st20 (by decide) h20
  have h22 : Inv 5632 st22 := ck22 ▸ inv_scanPow2 8 5376 st21 (by decide) h21
  have h23 : Inv 5888 st23 := ck23 ▸ inv_scanPow2 8 5632 st22 (by decide) h22
  have h24 : Inv 6144 st24 := ck24 ▸ inv_scanPow2 8 5888 st23 (by decide) h23
  have h25 : Inv 6400 st25 := ck25 ▸ inv_scanPow2 8 6144 st24 (by decide) h24
  have h26 : Inv 6656 st26 := ck26 ▸ inv_scanPow2 8 6400 st25 (by decide) h25
  have h27 : Inv 6912 st27 := ck27 ▸ inv_scanPow2 8 6656 st26 (by decide) h26
  have h28 : Inv 7168 st28 := ck28 ▸ inv_scanPow2 8 6912 st27 (by decide) h27
  have h29 : Inv 7424 st29 := ck29 ▸ inv_scanPow2 8 7168 st28 (by decide) h28
  have h30 : Inv 7680 st30 := ck30 ▸ inv_scanPow2 8 7424 st29 (by decide) h29
  have h31 : Inv 7936 st31 := ck31 ▸ inv_scanPow2 8 7680 st30 (by decide) h30
  have h32 : Inv 8192 st32 := ck32 ▸ inv_scanPow2 8 7936 st31 (by decide) h31
  have h33 : Inv 8448 st33 := ck33 ▸ inv_scanPow2 8 8192 st32 (by decide) h32
  have h34 : Inv 8704 st34 := ck34 ▸ inv_scanPow2 8 8448 st33 (by decide) h33
  have h35 : Inv 8960 st35 := ck35 ▸ inv_scanPow2 8 8704 st34 (by decide) h34
  have h36 : Inv 9216 st36 := ck36 ▸ inv_scanPow2 8 8960 st35 (by decide) h35
  have h37 : Inv 9472 st37 := ck37 ▸ inv_scanPow2 8 9216 st36 (by decide) h36
  have h38 : Inv 9728 st38 := ck38 ▸ inv_scanPow2 8 9472 st37 (by decide) h37
  have h39 : Inv 9984 st39 := ck39 ▸ inv_scanPow2 8 9728 st38 (by decide) h38
  exact ck40 ▸ inv_scanPow2 4 9984 st39 (by decide) h39

theorem main_proof : OMA.R_oeis_a342100_R2.H1 := by
  obtain ⟨_, _, _, _, _, hRec, h7254, hTail⟩ := inv_10000
  obtain ⟨hmem7254, hab7254⟩ := h7254 rfl
  refine ⟨hmem7254, ?_, ?_⟩
  · have hset_eq :
        records ∩ Set.Icc 1 7254 =
          (((Finset.Icc 1 7254).filter (fun j => j ∈ records) : Finset ℕ) : Set ℕ) := by
      ext x
      rw [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc]
      exact ⟨fun ⟨hr, hi⟩ => ⟨hi, hr⟩, fun ⟨hi, hr⟩ => ⟨hr, hi⟩⟩
    rw [hset_eq, Set.ncard_coe_finset]
    have hmin : min 10000 7254 = 7254 := by decide
    rw [hmin] at hRec
    exact hRec.symm
  · intro n hn1 hn2
    have hmul := hTail rfl n hn1 hn2
    unfold rho
    rw [hab7254]
    exact (div_le_div_nat (by omega) (by omega)).mpr hmul

end OMA.P_oeis_a342100_R2_H1

theorem OMA.solution : OMA.R_oeis_a342100_R2.H1 :=
  OMA.P_oeis_a342100_R2_H1.main_proof
