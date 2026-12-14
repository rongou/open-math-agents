import OMAReductions.R_oeis_a342100_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace OeisA342100R1H1

open OMA.S_oeis_a342100

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private lemma smallPrimes_all_prime : ∀ p ∈ smallPrimes, p.Prime := by
  decide

private def findDiv : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | p :: ps, n =>
    if p < n && n % p == 0 then some p else findDiv ps n

private lemma findDiv_some {ps : List ℕ} {n p : ℕ} (h : findDiv ps n = some p) :
    p ∈ ps ∧ p < n ∧ p ∣ n := by
  induction ps with
  | nil => simp [findDiv] at h
  | cons q qs ih =>
    simp only [findDiv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    split_ifs at h with hq
    · cases h
      exact ⟨List.mem_cons_self, hq.1, Nat.dvd_of_mod_eq_zero hq.2⟩
    · obtain ⟨hm, hlt, hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem q hm, hlt, hd⟩

private lemma findDiv_none {ps : List ℕ} {n : ℕ} (h : findDiv ps n = none) :
    ∀ p ∈ ps, p < n → ¬ p ∣ n := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons q qs ih =>
    simp only [findDiv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    by_cases hq : q < n ∧ n % q = 0
    · simp [hq] at h
    · simp only [hq, ↓reduceIte] at h
      intro p hp hlt hdvd
      rcases List.mem_cons.mp hp with rfl | hqs
      · exact hq ⟨hlt, Nat.mod_eq_zero_of_dvd hdvd⟩
      · exact ih h p hqs hlt hdvd

private lemma prime_le_89_mem : ∀ p : ℕ, p ≤ 89 → p.Prime → p ∈ smallPrimes := by
  have hcheck : ∀ q ∈ List.range 90,
      2 ≤ q → findDiv smallPrimes q = none → q ∈ smallPrimes := by
    decide
  intro p hp hpr
  apply hcheck p (List.mem_range.mpr (by omega)) hpr.two_le
  cases hfd : findDiv smallPrimes p with
  | none => rfl
  | some q =>
    obtain ⟨hqmem, hqlt, hqdvd⟩ := findDiv_some hfd
    have hqp : q.Prime := smallPrimes_all_prime q hqmem
    rcases hpr.eq_one_or_self_of_dvd q hqdvd with h1 | h2
    · exact absurd h1 hqp.ne_one
    · omega

private lemma prime_of_findDiv_none {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 7254)
    (hnone : findDiv smallPrimes n = none) : n.Prime := by
  by_contra hnp
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin_sq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hmin_le : n.minFac ≤ 89 := by nlinarith
  have hmin_lt : n.minFac < n := by
    have hge2 := hmin_prime.two_le
    nlinarith
  have hmem := prime_le_89_mem n.minFac hmin_le hmin_prime
  exact findDiv_none hnone n.minFac hmem hmin_lt hmin_dvd

private def stripPow : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, n => (0, n)
  | fuel + 1, p, n =>
    if n % p == 0 then
      let res := stripPow fuel p (n / p)
      (res.1 + 1, res.2)
    else (0, n)

private lemma stripPow_spec (fuel p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (hfuel : n < 2 ^ fuel) :
    let res := stripPow fuel p n
    n = p ^ res.1 * res.2 ∧ ¬ p ∣ res.2 ∧ 1 ≤ res.2 := by
  induction fuel generalizing n with
  | zero => simp at hfuel; omega
  | succ f ih =>
    simp only [stripPow, beq_iff_eq]
    split_ifs with hd
    · have hdiv_pos : 1 ≤ n / p :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      have hdiv_lt : n / p < 2 ^ f := by
        have h1 : n / p ≤ n / 2 := Nat.div_le_div_left hp (by omega)
        have h2 : n < 2 * 2 ^ f := by simpa [pow_succ'] using hfuel
        omega
      obtain ⟨heq, hndvd, hpos⟩ := ih (n / p) hdiv_pos hdiv_lt
      refine ⟨?_, hndvd, hpos⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      calc n = p * (n / p) := hmul.symm
        _ = p * (p ^ (stripPow f p (n / p)).1 * (stripPow f p (n / p)).2) := by rw [← heq]
        _ = p ^ ((stripPow f p (n / p)).1 + 1) * (stripPow f p (n / p)).2 := by rw [pow_succ']; ring
    · refine ⟨by simp, fun h => hd (Nat.mod_eq_zero_of_dvd h), hn⟩

private def sigmaPP (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => sigmaPP p a * p + 1

private lemma sigmaPP_eq_sum_range (p a : ℕ) :
    sigmaPP p a = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  induction a with
  | zero => simp [sigmaPP]
  | succ k ih =>
    rw [sigmaPP, ih, Finset.sum_mul]
    rw [Finset.sum_range_succ' (f := fun i => p ^ i) (k + 1)]
    simp only [pow_succ, pow_zero]

private lemma sum_divisors_eq_sigma1 (n : ℕ) :
    (∑ d ∈ n.divisors, d) = ArithmeticFunction.sigma 1 n := by
  simp [ArithmeticFunction.sigma_apply]

private lemma sigmaPP_eq_sigma1_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigmaPP p a = ArithmeticFunction.sigma 1 (p ^ a) := by
  rw [sigmaPP_eq_sum_range, ← sum_divisors_eq_sigma1, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private def sigmaFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then n
    else
      match findDiv smallPrimes n with
      | none => n + 1
      | some p =>
        let res := stripPow 14 p n
        sigmaPP p res.1 * sigmaFast fuel res.2

private lemma sigmaFast_eq_sigma1 (fuel : ℕ) :
    ∀ n : ℕ, n ≤ 7254 → n < 2 ^ fuel → sigmaFast fuel n = ArithmeticFunction.sigma 1 n := by
  induction fuel with
  | zero =>
    intro n _ hlt
    simp at hlt
    subst hlt
    simp [sigmaFast]
  | succ f ih =>
    intro n hn hlt
    simp only [sigmaFast]
    split_ifs with hle1
    · interval_cases n <;> simp [ArithmeticFunction.sigma_apply]
    · cases hfd : findDiv smallPrimes n with
      | none =>
        dsimp only
        have hp : n.Prime := prime_of_findDiv_none (by omega) hn hfd
        rw [← sum_divisors_eq_sigma1, hp.divisors, Finset.sum_pair hp.ne_one.symm]
        omega
      | some p =>
        dsimp only
        obtain ⟨hpmem, hplt, hpdvd⟩ := findDiv_some hfd
        have hp : p.Prime := smallPrimes_all_prime p hpmem
        have hlt14 : n < 2 ^ 14 := by omega
        obtain ⟨heq, hndvd, hmpos⟩ := stripPow_spec 14 p n hp.two_le (by omega) hlt14
        set a := (stripPow 14 p n).1
        set m := (stripPow 14 p n).2
        have ha_pos : 1 ≤ a := by
          by_contra ha0
          have ha_eq : a = 0 := by omega
          rw [ha_eq, pow_zero, one_mul] at heq
          exact hndvd (heq ▸ hpdvd)
        have hm_lt : m < 2 ^ f := by
          have h2a : 2 ≤ p ^ a := by
            calc 2 ≤ p := hp.two_le
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
          have h2m : 2 * m ≤ n := by
            calc 2 * m ≤ p ^ a * m := Nat.mul_le_mul_right m h2a
              _ = n := heq.symm
          have hlt' : n < 2 * 2 ^ f := by simpa [pow_succ'] using hlt
          omega
        have hm_le : m ≤ 7254 := by
          have : m ≤ n := by
            calc m = 1 * m := (one_mul m).symm
              _ ≤ p ^ a * m := Nat.mul_le_mul_right m (Nat.one_le_pow a p hp.pos)
              _ = n := heq.symm
          omega
        have hcop : Nat.Coprime (p ^ a) m :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left a
        rw [ih m hm_le hm_lt, sigmaPP_eq_sigma1_pow hp a,
            ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ← heq]

private def isAbundantFast (n : ℕ) : Bool :=
  Nat.blt (2 * n) (sigmaFast 14 n)

private lemma isAbundantFast_iff {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 7254) :
    isAbundantFast n = true ↔ IsAbundant n := by
  simp only [isAbundantFast, Nat.blt_eq, IsAbundant]
  rw [sigmaFast_eq_sigma1 14 n hn (by omega), ← sum_divisors_eq_sigma1]
  have hsum : (∑ i ∈ n.properDivisors, i) + n = ∑ i ∈ n.divisors, i := by
    rw [← Nat.cons_self_properDivisors (by omega : n ≠ 0), Finset.sum_cons, add_comm]
  omega

/-- Binary-tree range checker (depth ≤ 13) for `[k, k + 2^d)`. -/
private def checkTree : ℕ → ℕ → ℕ → Option ℕ
  | 0, k, cnt =>
    if k < 7254 then
      let cnt' := if isAbundantFast k then cnt + 1 else cnt
      if Nat.blt (cnt' * 7254) (1810 * k) then some cnt' else none
    else some cnt
  | d + 1, k, cnt =>
    match checkTree d k cnt with
    | none => none
    | some cnt1 => checkTree d (k + 2 ^ d) cnt1

private def countAbundant (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter IsAbundant).card

private lemma countAbundant_succ (n : ℕ) :
    countAbundant (n + 1) = countAbundant n + if IsAbundant (n + 1) then 1 else 0 := by
  simp only [countAbundant]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp [Finset.mem_Icc]; omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp [Finset.mem_Icc]
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
  · rfl

private lemma checkTree_sound :
    ∀ (d k cnt finCnt : ℕ),
      1 ≤ k →
      countAbundant (min (k - 1) 7253) = cnt →
      checkTree d k cnt = some finCnt →
      countAbundant (min (k + 2 ^ d - 1) 7253) = finCnt ∧
      ∀ j, k ≤ j → j < k + 2 ^ d → j < 7254 → countAbundant j * 7254 < 1810 * j := by
  intro d
  induction d with
  | zero =>
    intro k cnt finCnt hk hcnt hchk
    simp only [checkTree, pow_zero] at hchk ⊢
    by_cases hlt : k < 7254
    · simp only [hlt, ↓reduceIte] at hchk
      set cnt' : ℕ := if isAbundantFast k = true then cnt + 1 else cnt
      by_cases hbound : cnt' * 7254 < 1810 * k
      · have hblt : Nat.blt (cnt' * 7254) (1810 * k) = true := Nat.blt_eq.mpr hbound
        simp only [hblt, ↓reduceIte, Option.some.injEq] at hchk
        subst hchk
        have hk_eq : k = (k - 1) + 1 := by omega
        have hmin1 : min (k - 1) 7253 = k - 1 := by omega
        have hmin2 : min (k + 1 - 1) 7253 = k := by omega
        rw [hmin1] at hcnt
        rw [hmin2]
        have hcnt_k : countAbundant k = cnt' := by
          conv_lhs => rw [hk_eq]
          rw [countAbundant_succ, ← hk_eq, hcnt]
          have hiff := isAbundantFast_iff hk (by omega)
          by_cases ha : IsAbundant k
          · simp [cnt', ha, hiff.mpr ha]
          · have hf : isAbundantFast k = false := by
              cases hb : isAbundantFast k
              · rfl
              · exact absurd (hiff.mp hb) ha
            simp [cnt', ha, hf]
        refine ⟨hcnt_k, fun j hj1 hj2 _ => ?_⟩
        have hjk : j = k := by omega
        subst hjk
        rw [hcnt_k]
        exact hbound
      · have hblt : Nat.blt (cnt' * 7254) (1810 * k) = false := by
          cases hb : Nat.blt (cnt' * 7254) (1810 * k)
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) hbound
        simp [hblt] at hchk
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      have hmin1 : min (k - 1) 7253 = 7253 := by omega
      have hmin2 : min (k + 1 - 1) 7253 = 7253 := by omega
      rw [hmin1] at hcnt
      rw [hmin2]
      exact ⟨hcnt, fun j hj1 _ hjlt => by omega⟩
  | succ d ih =>
    intro k cnt finCnt hk hcnt hchk
    simp only [checkTree] at hchk
    cases h1 : checkTree d k cnt with
    | none => rw [h1] at hchk; cases hchk
    | some cnt1 =>
      rw [h1] at hchk
      obtain ⟨hc1, hb1⟩ := ih k cnt cnt1 hk hcnt h1
      have hmid : k + 2 ^ d - 1 = (k + 2 ^ d) - 1 := rfl
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      obtain ⟨hc2, hb2⟩ := ih (k + 2 ^ d) cnt1 finCnt (by omega) (by simpa [hmid] using hc1) hchk
      have hpow : k + 2 ^ (d + 1) - 1 = k + 2 ^ d + 2 ^ d - 1 := by
        rw [pow_succ]; omega
      refine ⟨by simpa [hpow] using hc2, fun j hj1 hj2 hjlt => ?_⟩
      by_cases hleft : j < k + 2 ^ d
      · exact hb1 j hj1 hleft hjlt
      · exact hb2 j (by omega) (by rw [pow_succ] at hj2; omega) hjlt

private lemma tree1 : checkTree 11 1 0 = some 506 := by decide
private lemma tree2 : checkTree 11 2049 506 = some 1015 := by decide
private lemma tree3 : checkTree 11 4097 1015 = some 1527 := by decide
private lemma tree4 : checkTree 11 6145 1527 = some 1809 := by decide

private lemma abundant_7254_bool : isAbundantFast 7254 = true := by decide

theorem solution : OMA.R_oeis_a342100_R1.H1 := by
  have h0 : countAbundant (min (1 - 1) 7253) = 0 := by simp [countAbundant]
  obtain ⟨hc1, hb1⟩ := checkTree_sound 11 1 0 506 (by omega) h0 tree1
  obtain ⟨hc2, hb2⟩ := checkTree_sound 11 2049 506 1015 (by omega) (by simpa using hc1) tree2
  obtain ⟨hc3, hb3⟩ := checkTree_sound 11 4097 1015 1527 (by omega) (by simpa using hc2) tree3
  obtain ⟨hc4, hb4⟩ := checkTree_sound 11 6145 1527 1809 (by omega) (by simpa using hc3) tree4
  have hc7253 : countAbundant 7253 = 1809 := by simpa using hc4
  have hab7254 : IsAbundant 7254 := (isAbundantFast_iff (by omega) (by omega)).mp abundant_7254_bool
  have hc7254 : countAbundant 7254 = 1810 := by
    have := countAbundant_succ 7253
    rw [hc7253] at this
    simpa [hab7254] using this
  refine ⟨hab7254, fun j hj1 hjlt => ?_⟩
  have hnat : countAbundant j * 7254 < 1810 * j := by
    by_cases h1 : j < 2049
    · exact hb1 j hj1 h1 hjlt
    · by_cases h2 : j < 4097
      · exact hb2 j (by omega) h2 hjlt
      · by_cases h3 : j < 6145
        · exact hb3 j (by omega) h3 hjlt
        · exact hb4 j (by omega) (by omega) hjlt
  simp only [rho]
  change (countAbundant j : ℚ) / (j : ℚ) < (countAbundant 7254 : ℚ) / (7254 : ℚ)
  rw [hc7254, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hnat

end OeisA342100R1H1

theorem OMA.solution : OMA.R_oeis_a342100_R1.H1 := OeisA342100R1H1.solution
