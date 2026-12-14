import OMAReductions.R_oeis_a067603_R1

namespace OMA.P_oeis_a067603_R1_H1

open OMA.S_oeis_a067603

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137]

private def isPrimeFast (m : ℕ) : Bool :=
  if m < 2 then false
  else smallPrimes.all (fun p => decide (m == p) || decide (m % p != 0))

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  intro p hp
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma mem_smallPrimes_of_prime_le (p : ℕ) (hp : p.Prime) (hle : p ≤ 137) :
    p ∈ smallPrimes := by
  have h : ∀ k ≤ 137, (k ≥ 2 ∧ (List.range k).all (fun d => d < 2 || k % d != 0)) →
      k ∈ smallPrimes := by decide
  apply h p hle
  refine ⟨hp.two_le, ?_⟩
  rw [List.all_eq_true]
  intro d hd
  rw [List.mem_range] at hd
  by_cases hd2 : d < 2
  · simp [hd2]
  · simp only [hd2, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega

private lemma isPrimeFast_eq_true_iff {m : ℕ} (hm : m < 138 * 138) :
    isPrimeFast m = true ↔ m.Prime := by
  constructor
  · intro h
    unfold isPrimeFast at h
    by_cases hlt2 : m < 2
    · simp [hlt2] at h
    · simp only [hlt2, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne, ne_eq] at h
      by_contra hnp
      set d := m.minFac
      have hd_prime : d.Prime := Nat.minFac_prime (by omega)
      have hd_dvd : d ∣ m := Nat.minFac_dvd m
      have hd_sq : d ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
      have hd_le : d ≤ 137 := by nlinarith
      have hd_mem : d ∈ smallPrimes := mem_smallPrimes_of_prime_le d hd_prime hd_le
      rcases h d hd_mem with heq | hmod
      · exact hnp (heq ▸ hd_prime)
      · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hp
    unfold isPrimeFast
    have hge2 : ¬ m < 2 := by have := hp.two_le; omega
    simp only [hge2, ↓reduceIte, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne, ne_eq]
    intro p hpmem
    have hpp : p.Prime := smallPrimes_prime p hpmem
    by_cases heq : m = p
    · exact Or.inl heq
    · right
      intro hmod
      have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
      · exact hpp.ne_one h1
      · exact heq h2.symm

private def findNextPrime (x : ℕ) : ℕ → ℕ
  | 0 => x
  | fuel + 1 => if isPrimeFast x then x else findNextPrime (x + 1) fuel

private lemma findNextPrime_spec (x fuel : ℕ) (hbound : x + fuel < 138 * 138)
    (hprime : isPrimeFast (findNextPrime x fuel) = true) :
    let y := findNextPrime x fuel
    x ≤ y ∧ y.Prime ∧ (∀ z, x ≤ z → z < y → ¬ z.Prime) := by
  induction fuel generalizing x with
  | zero =>
    simp only [findNextPrime] at hprime ⊢
    exact ⟨le_rfl, (isPrimeFast_eq_true_iff (by omega)).mp hprime, fun z h1 h2 => by omega⟩
  | succ fuel ih =>
    simp only [findNextPrime] at hprime ⊢
    by_cases hx : isPrimeFast x = true
    · simp only [hx, ↓reduceIte] at hprime ⊢
      exact ⟨le_rfl, (isPrimeFast_eq_true_iff (by omega)).mp hx, fun z h1 h2 => by omega⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hprime ⊢
      have ⟨h1, h2, h3⟩ := ih (x + 1) (by omega) hprime
      refine ⟨by omega, h2, ?_⟩
      intro z hxz hzy hzp
      by_cases hzx : z = x
      · subst hzx
        exact hx ((isPrimeFast_eq_true_iff (by omega)).mpr hzp)
      · exact h3 z (by omega) hzy hzp

private def checkPair (n k : ℕ) : Bool :=
  let r := 2 * n * k - 1
  if !isPrimeFast r then true
  else
    let y := findNextPrime (r + 1) 60
    isPrimeFast y && decide (Nat.gcd (r + 1) (y + 1) ≠ 2 * n)

private def checkRange (n lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun i => checkPair n (lo + i))

private lemma checkPair_sound {n k : ℕ} (_hn : 1 ≤ n) (_hk : 1 ≤ k)
    (hbound : 2 * n * k + 60 < 138 * 138) (hchk : checkPair n k = true) :
    ∀ j : ℕ, 1 ≤ j → nthPrime j = 2 * n * k - 1 →
      Nat.gcd (nthPrime j + 1) (nthPrime (j + 1) + 1) ≠ 2 * n := by
  intro j hj hr
  have hr_prime : (2 * n * k - 1).Prime := by
    rw [← hr]; exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hr_fast : isPrimeFast (2 * n * k - 1) = true :=
    (isPrimeFast_eq_true_iff (by omega)).mpr hr_prime
  unfold checkPair at hchk
  simp only [hr_fast, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨hy_fast, hgcd_ne⟩
  have ⟨hy_ge, hy_prime, hy_min⟩ := findNextPrime_spec (2 * n * k - 1 + 1) 60 (by omega) hy_fast
  set y := findNextPrime (2 * n * k - 1 + 1) 60
  have hnext_eq : nthPrime (j + 1) = y := by
    have hgt : nthPrime j < nthPrime (j + 1) := OMA.R_oeis_a067603_R1.nthPrime_lt_next hj
    have hprime_next : (nthPrime (j + 1)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hle_y : nthPrime (j + 1) ≤ y := by
      by_contra hlt_y
      exact OMA.R_oeis_a067603_R1.not_prime_between hj (by omega) (by omega) hy_prime
    by_contra hne_y
    exact hy_min (nthPrime (j + 1)) (by omega) (by omega) hprime_next
  rw [hr, hnext_eq]
  exact hgcd_ne

private lemma checkRange_sound {n lo hi : ℕ} (hn : 1 ≤ n) (hlo : 1 ≤ lo)
    (hbound : 2 * n * hi + 60 < 138 * 138) (hchk : checkRange n lo hi = true) :
    ∀ k, lo ≤ k → k < hi → ∀ j, 1 ≤ j → nthPrime j = 2 * n * k - 1 →
      Nat.gcd (nthPrime j + 1) (nthPrime (j + 1) + 1) ≠ 2 * n := by
  intro k hklo hkhi j hj hr
  unfold checkRange at hchk
  rw [List.all_eq_true] at hchk
  have hmem : k - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have hpair := hchk (k - lo) hmem
  have heq : lo + (k - lo) = k := by omega
  rw [heq] at hpair
  have hmul : 2 * n * k ≤ 2 * n * hi := Nat.mul_le_mul_left (2 * n) (by omega)
  exact checkPair_sound hn (by omega) (by omega) hpair j hj hr

private lemma witness_from_pq {n p q : ℕ} (hn : 1 ≤ n) (hp_bound : p < 138 * 138)
    (hq_bound : q < 138 * 138) (hp_fast : isPrimeFast p = true) (hq_fast : isPrimeFast q = true)
    (hgap : q - p = 2 * n) (hdvd : 2 * n ∣ p + 1)
    (hno_between : (List.range (q - p - 1)).all (fun i => !isPrimeFast (p + 1 + i)) = true)
    (hbefore : ∀ k, 1 ≤ k → k < (p + 1) / (2 * n) → ∀ j, 1 ≤ j → nthPrime j = 2 * n * k - 1 →
      Nat.gcd (nthPrime j + 1) (nthPrime (j + 1) + 1) ≠ 2 * n) :
    ∃ j : ℕ, IsLeastGcd n j ∧ (nthPrime (j + 1) - nthPrime j = 2 * n ∧ 2 * n ∣ nthPrime j + 1) := by
  have hp : p.Prime := (isPrimeFast_eq_true_iff hp_bound).mp hp_fast
  have hq : q.Prime := (isPrimeFast_eq_true_iff hq_bound).mp hq_fast
  set j := Nat.count Nat.Prime p + 1 with hj_def
  have hj1 : 1 ≤ j := by omega
  have hp_eq : nthPrime j = p := by
    unfold nthPrime
    have : j - 1 = Nat.count Nat.Prime p := by omega
    rw [this]
    exact Nat.nth_count hp
  have hq_eq : nthPrime (j + 1) = q := by
    have hgt : nthPrime j < nthPrime (j + 1) := OMA.R_oeis_a067603_R1.nthPrime_lt_next hj1
    have hprime_next : (nthPrime (j + 1)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hle_q : nthPrime (j + 1) ≤ q := by
      by_contra hlt_q
      exact OMA.R_oeis_a067603_R1.not_prime_between hj1 (by omega) (by omega) hq
    by_contra hne_q
    rw [List.all_eq_true] at hno_between
    have hi : nthPrime (j + 1) - (p + 1) ∈ List.range (q - p - 1) :=
      List.mem_range.mpr (by omega)
    have hnf := hno_between _ hi
    have heq : p + 1 + (nthPrime (j + 1) - (p + 1)) = nthPrime (j + 1) := by omega
    rw [heq] at hnf
    have htf : isPrimeFast (nthPrime (j + 1)) = true :=
      (isPrimeFast_eq_true_iff (by omega)).mpr hprime_next
    simp [htf] at hnf
  refine ⟨j, ⟨hj1, ?_, ?_⟩, ?_, ?_⟩
  · rw [hp_eq, hq_eq]
    have hgcd_eq : (p + 1).gcd (q + 1) = (p + 1).gcd (q - p) := by
      have heqn : q + 1 = (q - p) + (p + 1) := by omega
      rw [heqn, Nat.gcd_add_self_right]
    rw [hgcd_eq, hgap, Nat.gcd_eq_right hdvd]
  · intro i hi1 hij hgcd
    have hri_lt : nthPrime i < p := by
      rw [← hp_eq]
      unfold nthPrime
      exact (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
    have hdvd_i : 2 * n ∣ nthPrime i + 1 := by
      rw [← hgcd]; exact Nat.gcd_dvd_left _ _
    rcases hdvd_i with ⟨k, hk⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk_lt : k < (p + 1) / (2 * n) := by
      rcases hdvd with ⟨K, hK⟩
      have hK_eq : (p + 1) / (2 * n) = K := by
        rw [hK, Nat.mul_div_cancel_left _ (by omega)]
      rw [hK_eq]
      have : 2 * n * k < 2 * n * K := by omega
      exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * n)).mp this
    exact hbefore k hk1 hk_lt i hi1 (by omega) hgcd
  · rw [hp_eq, hq_eq]; exact hgap
  · rw [hp_eq]; exact hdvd

-- Chunked range checks for n = 10 (1..876 in chunks of 100 so `decide` stays instant)
private lemma n10_c1 : checkRange 10 1 100 = true := by decide
private lemma n10_c2 : checkRange 10 100 200 = true := by decide
private lemma n10_c3 : checkRange 10 200 300 = true := by decide
private lemma n10_c4 : checkRange 10 300 400 = true := by decide
private lemma n10_c5 : checkRange 10 400 500 = true := by decide
private lemma n10_c6 : checkRange 10 500 600 = true := by decide
private lemma n10_c7 : checkRange 10 600 700 = true := by decide
private lemma n10_c8 : checkRange 10 700 800 = true := by decide
private lemma n10_c9 : checkRange 10 800 876 = true := by decide

private lemma n8_c1 : checkRange 8 1 110 = true := by decide
private lemma n8_c2 : checkRange 8 110 212 = true := by decide

private theorem proof_main : OMA.R_oeis_a067603_R1.H1 := by
  intro n h1 h10
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨
      n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness_from_pq (p := 3) (q := 5) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · exact witness_from_pq (p := 7) (q := 11) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · exact witness_from_pq (p := 23) (q := 29) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · exact witness_from_pq (p := 359) (q := 367) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · exact witness_from_pq (p := 139) (q := 149) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · exact witness_from_pq (p := 467) (q := 479) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · exact witness_from_pq (p := 293) (q := 307) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · refine witness_from_pq (p := 3391) (q := 3407) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide) ?_
    intro k hk1 hklt
    by_cases h110 : k < 110
    · exact checkRange_sound (by omega) (by omega) (by omega) n8_c1 k hk1 h110
    · exact checkRange_sound (by omega) (by omega) (by omega) n8_c2 k (by omega) hklt
  · exact witness_from_pq (p := 1259) (q := 1277) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide)
      (checkRange_sound (by omega) (by omega) (by omega) (by decide))
  · refine witness_from_pq (p := 17519) (q := 17539) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by omega) (by decide) (by decide) ?_
    intro k hk1 hklt
    by_cases h100 : k < 100
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c1 k hk1 h100
    by_cases h200 : k < 200
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c2 k (by omega) h200
    by_cases h300 : k < 300
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c3 k (by omega) h300
    by_cases h400 : k < 400
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c4 k (by omega) h400
    by_cases h500 : k < 500
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c5 k (by omega) h500
    by_cases h600 : k < 600
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c6 k (by omega) h600
    by_cases h700 : k < 700
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c7 k (by omega) h700
    by_cases h800 : k < 800
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c8 k (by omega) h800
    · exact checkRange_sound (by omega) (by omega) (by omega) n10_c9 k (by omega) hklt

end OMA.P_oeis_a067603_R1_H1

theorem OMA.solution : OMA.R_oeis_a067603_R1.H1 :=
  OMA.P_oeis_a067603_R1_H1.proof_main
