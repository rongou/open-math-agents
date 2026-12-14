import OMAStatements.S_oeis_a111183

/-!
The first 42 positive differences are witnessed by explicit consecutive prime pairs.
The prime ranks are checked in disjoint intervals using a bounded trial division test.
After this initial interval, an odd difference requires the index of the second prime to
be prime, while an even difference requires it to be composite.

See OEIS A111183 and Robert Israel's table for prior numerical values. The desk note
by @nijv records the parity observation. The finite witnesses here are kernel checked.

Credit: @Ho2ru.
-/

namespace A111183

private def screenPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239]

private theorem screenPrimes_sorted : screenPrimes.Pairwise (· ≤ ·) := by
  decide +kernel

private theorem screenPrimes_ge_two : ∀ p ∈ screenPrimes, 2 ≤ p := by
  decide +kernel

private def smallCandidate (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    (List.range 16).all (fun d => decide (d < 2 ∨ n ≤ d ∨ ¬ d ∣ n))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem screenPrimes_table :
    (List.range 240).filter smallCandidate = screenPrimes := by
  decide +kernel

private theorem screenPrimes_complete :
    ∀ p : Fin 240, Nat.Prime (p : ℕ) → (p : ℕ) ∈ screenPrimes := by
  intro p hp
  rw [← screenPrimes_table, List.mem_filter]
  refine ⟨List.mem_range.mpr p.isLt, ?_⟩
  rw [smallCandidate, Bool.and_eq_true]
  refine ⟨decide_eq_true hp.two_le, List.all_eq_true.mpr ?_⟩
  intro d _
  apply decide_eq_true
  by_cases hd : d ∣ (p : ℕ)
  · rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl le_rfl)
  · exact Or.inr (Or.inr hd)

/-- Stop testing when the next divisor would exceed the square-root bound. -/
private def noScreenFactor (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
      if n < p * p then true else decide (¬ p ∣ n) && noScreenFactor n ps

private theorem noScreenFactor_iff (n : ℕ) {ps : List ℕ} (hs : ps.Pairwise (· ≤ ·)) :
    noScreenFactor n ps = true ↔ ∀ p ∈ ps, p * p ≤ n → ¬ p ∣ n := by
  induction ps with
  | nil => simp [noScreenFactor]
  | cons q ps ih =>
      obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hs
      by_cases hq : n < q * q
      · rw [noScreenFactor, if_pos hq]
        constructor
        · intro _ p hp hpn
          have hqp : q ≤ p := by
            rcases List.mem_cons.mp hp with rfl | hp
            · exact le_rfl
            · exact hfirst p hp
          exact (not_le_of_gt (hq.trans_le (Nat.mul_le_mul hqp hqp)) hpn).elim
        · intro _
          rfl
      · simp only [noScreenFactor, if_neg hq, Bool.and_eq_true, decide_eq_true_eq, ih htail]
        constructor
        · rintro ⟨hhead, hrest⟩ p hp hpn
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hhead
          · exact hrest p hp hpn
        · intro h
          exact ⟨h q (by simp) (le_of_not_gt hq), fun p hp hpn => h p (by simp [hp]) hpn⟩

private def primeScreen (n : ℕ) : Bool :=
  decide (2 ≤ n) && noScreenFactor n screenPrimes

theorem primeScreen_eq_true {n : ℕ} (hn : n < 240 ^ 2) :
    primeScreen n = true ↔ n.Prime := by
  rw [primeScreen, Bool.and_eq_true, decide_eq_true_eq, noScreenFactor_iff n screenPrimes_sorted]
  constructor
  · rintro ⟨h2, hscreen⟩
    by_contra hprime
    have hsq : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hprime
    have hsmall : n.minFac < 240 := by
      by_contra! hlarge
      have hproduct : 240 * 240 ≤ n.minFac * n.minFac := Nat.mul_le_mul hlarge hlarge
      exact (not_le_of_gt hn) (by simpa only [pow_two] using hproduct.trans hsq)
    have hfacPrime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmem : n.minFac ∈ screenPrimes := screenPrimes_complete ⟨n.minFac, hsmall⟩ hfacPrime
    exact hscreen _ hmem hsq (Nat.minFac_dvd n)
  · intro hprime
    refine ⟨hprime.two_le, ?_⟩
    intro p hp hsq hdvd
    have h2 := screenPrimes_ge_two p hp
    have heq : p = n := (Nat.dvd_prime_two_le hprime h2).mp hdvd
    subst n
    have hmul : 2 * p ≤ p * p := Nat.mul_le_mul_right p h2
    omega

/-- Count in `[lo, lo + width)` using a balanced binary recursion of the supplied depth. -/
private def screenedCount (lo width : ℕ) : ℕ → ℕ
  | 0 => if width = 0 then 0 else if primeScreen lo then 1 else 0
  | depth + 1 =>
      let half := 2 ^ depth
      if width ≤ half then screenedCount lo width depth
      else screenedCount lo half depth + screenedCount (lo + half) (width - half) depth

theorem screenedCount_eq_count (lo width depth : ℕ) (hcapacity : width ≤ 2 ^ depth)
    (hbound : lo + width ≤ 240 ^ 2) :
    screenedCount lo width depth = Nat.count (fun i => Nat.Prime (lo + i)) width := by
  induction depth generalizing lo width with
  | zero =>
      have hwidth : width = 0 ∨ width = 1 := by
        simp at hcapacity
        omega
      rcases hwidth with rfl | rfl
      · simp [screenedCount]
      · have hscreen := primeScreen_eq_true (n := lo) (by omega)
        simp [screenedCount, Nat.count_one, hscreen]
  | succ depth ih =>
      by_cases hsmall : width ≤ 2 ^ depth
      · simpa only [screenedCount, if_pos hsmall] using ih lo width hsmall hbound
      · have hsplit : 2 ^ depth + (width - 2 ^ depth) = width := by omega
        have hright : width - 2 ^ depth ≤ 2 ^ depth := by
          rw [pow_succ] at hcapacity
          omega
        have hleftBound : lo + 2 ^ depth ≤ 240 ^ 2 := by omega
        have hrightBound : (lo + 2 ^ depth) + (width - 2 ^ depth) ≤ 240 ^ 2 := by omega
        simp only [screenedCount, if_neg hsmall]
        rw [ih lo (2 ^ depth) le_rfl hleftBound,
          ih (lo + 2 ^ depth) (width - 2 ^ depth) hright hrightBound]
        conv_rhs => rw [← hsplit]
        simpa only [Nat.add_assoc] using
          (Nat.count_add (fun i => Nat.Prime (lo + i)) (2 ^ depth) (width - 2 ^ depth)).symm

theorem count_add_screened (lo width depth : ℕ) (hcapacity : width ≤ 2 ^ depth)
    (hbound : lo + width ≤ 240 ^ 2) :
    Nat.count Nat.Prime (lo + width) =
      Nat.count Nat.Prime lo + screenedCount lo width depth := by
  rw [Nat.count_add, screenedCount_eq_count lo width depth hcapacity hbound]

open OMA.S_oeis_a111183

theorem gapFormula (x : ℕ) (_hx : 1 ≤ x) :
    g (x + 1) - g x =
      ((Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ)) -
        (if (x + 1).Prime then 1 else 0) := by
  have hcount : Nat.primeCounting (x + 1) =
      Nat.primeCounting x + (if (x + 1).Prime then 1 else 0) :=
    Nat.count_succ Nat.Prime (x + 1)
  have hcountInt : (Nat.primeCounting (x + 1) : ℤ) =
      (Nat.primeCounting x : ℤ) + (if (x + 1).Prime then 1 else 0) := by
    rw [hcount, Nat.cast_add]
    split_ifs <;> norm_num
  have hindex : x + 1 - 1 = x := by omega
  unfold g
  rw [hindex, hcountInt]
  ring

theorem gapOfPrime (x k : ℕ) (hx : 1 ≤ x) (hp : (x + 1).Prime)
    (hgap : (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) =
      2 * (k : ℤ)) :
    g (x + 1) - g x = 2 * (k : ℤ) - 1 := by
  rw [gapFormula x hx, hgap, if_pos hp]

theorem gapOfComposite (x k : ℕ) (hx : 1 ≤ x) (hp : ¬ (x + 1).Prime)
    (hgap : (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) =
      2 * (k : ℤ)) :
    g (x + 1) - g x = 2 * (k : ℤ) := by
  rw [gapFormula x hx, hgap, if_neg hp, sub_zero]

theorem nthPrimeGapModTwo (x : ℕ) (hx : 2 ≤ x) :
    ((Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ)) % 2 = 0 := by
  have hlarge := Nat.add_two_le_nth_prime x
  have hlargePrev := Nat.add_two_le_nth_prime (x - 1)
  obtain ⟨y, hy⟩ := (Nat.prime_nth_prime x).odd_of_ne_two (by omega)
  obtain ⟨z, hz⟩ := (Nat.prime_nth_prime (x - 1)).odd_of_ne_two (by omega)
  omega

theorem oddGapIffPrime (x : ℕ) (hx : 2 ≤ x) :
    Odd (g (x + 1) - g x) ↔ (x + 1).Prime := by
  rw [Int.odd_iff, gapFormula x (by omega)]
  have hgap := nthPrimeGapModTwo x hx
  constructor
  · intro hodd
    by_contra hp
    rw [if_neg hp, sub_zero] at hodd
    omega
  · intro hp
    rw [if_pos hp]
    omega

theorem firstGap : g 2 - g 1 = 0 := by
  change g (1 + 1) - g 1 = 0
  rw [gapFormula 1 (by decide), show (1 : ℕ) - 1 = 0 by decide,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two, if_pos Nat.prime_two]
  norm_num

private theorem witnessSound {n x p q : ℕ} {b : Bool}
    (hx : 1 ≤ x) (hpBound : p < 240 ^ 2) (hqBound : q < 240 ^ 2)
    (hxBound : x + 1 < 240 ^ 2)
    (hp : primeScreen p = true) (hq : primeScreen q = true)
    (hflag : primeScreen (x + 1) = b)
    (hleft : Nat.count Nat.Prime p = x - 1)
    (hright : Nat.count Nat.Prime q = x)
    (hvalue : (q : ℤ) - (p : ℤ) - (if b then 1 else 0) = (n : ℤ)) :
    ∃ t : ℕ, 1 ≤ t ∧ g (t + 1) - g t = n := by
  refine ⟨x, hx, ?_⟩
  have hpNth := Nat.nth_count ((primeScreen_eq_true hpBound).mp hp)
  have hqNth := Nat.nth_count ((primeScreen_eq_true hqBound).mp hq)
  rw [hleft] at hpNth
  rw [hright] at hqNth
  have hindex : (x + 1).Prime ↔ b = true := by
    rw [← primeScreen_eq_true hxBound, hflag]
  rw [gapFormula x hx, hpNth, hqNth]
  simpa only [hindex] using hvalue

-- Every value in the certified prefix is achieved by an explicit pair of consecutive primes.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem verifiedPrefix (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 42) :
    ∃ x : ℕ, 1 ≤ x ∧ g (x + 1) - g x = n := by
  have c0 : Nat.count Nat.Prime 0 = 0 := Nat.count_zero _
  have c3 : Nat.count Nat.Prime 3 = 1 := by
    change Nat.count Nat.Prime (0 + 3) = _
    rw [count_add_screened 0 3 2 (by decide) (by decide), c0,
      show screenedCount 0 3 2 = 1 by decide +kernel]
  have c5 : Nat.count Nat.Prime 5 = 2 := by
    change Nat.count Nat.Prime (3 + 2) = _
    rw [count_add_screened 3 2 1 (by decide) (by decide), c3,
      show screenedCount 3 2 1 = 1 by decide +kernel]
  have c7 : Nat.count Nat.Prime 7 = 3 := by
    change Nat.count Nat.Prime (5 + 2) = _
    rw [count_add_screened 5 2 1 (by decide) (by decide), c5,
      show screenedCount 5 2 1 = 1 by decide +kernel]
  have c11 : Nat.count Nat.Prime 11 = 4 := by
    change Nat.count Nat.Prime (7 + 4) = _
    rw [count_add_screened 7 4 2 (by decide) (by decide), c7,
      show screenedCount 7 4 2 = 1 by decide +kernel]
  have c19 : Nat.count Nat.Prime 19 = 7 := by
    change Nat.count Nat.Prime (11 + 8) = _
    rw [count_add_screened 11 8 3 (by decide) (by decide), c11,
      show screenedCount 11 8 3 = 3 by decide +kernel]
  have c23 : Nat.count Nat.Prime 23 = 8 := by
    change Nat.count Nat.Prime (19 + 4) = _
    rw [count_add_screened 19 4 2 (by decide) (by decide), c19,
      show screenedCount 19 4 2 = 1 by decide +kernel]
  have c29 : Nat.count Nat.Prime 29 = 9 := by
    change Nat.count Nat.Prime (23 + 6) = _
    rw [count_add_screened 23 6 3 (by decide) (by decide), c23,
      show screenedCount 23 6 3 = 1 by decide +kernel]
  have c53 : Nat.count Nat.Prime 53 = 15 := by
    change Nat.count Nat.Prime (29 + 24) = _
    rw [count_add_screened 29 24 5 (by decide) (by decide), c29,
      show screenedCount 29 24 5 = 6 by decide +kernel]
  have c59 : Nat.count Nat.Prime 59 = 16 := by
    change Nat.count Nat.Prime (53 + 6) = _
    rw [count_add_screened 53 6 3 (by decide) (by decide), c53,
      show screenedCount 53 6 3 = 1 by decide +kernel]
  have c89 : Nat.count Nat.Prime 89 = 23 := by
    change Nat.count Nat.Prime (59 + 30) = _
    rw [count_add_screened 59 30 5 (by decide) (by decide), c59,
      show screenedCount 59 30 5 = 7 by decide +kernel]
  have c97 : Nat.count Nat.Prime 97 = 24 := by
    change Nat.count Nat.Prime (89 + 8) = _
    rw [count_add_screened 89 8 3 (by decide) (by decide), c89,
      show screenedCount 89 8 3 = 1 by decide +kernel]
  have c113 : Nat.count Nat.Prime 113 = 29 := by
    change Nat.count Nat.Prime (97 + 16) = _
    rw [count_add_screened 97 16 4 (by decide) (by decide), c97,
      show screenedCount 97 16 4 = 5 by decide +kernel]
  have c127 : Nat.count Nat.Prime 127 = 30 := by
    change Nat.count Nat.Prime (113 + 14) = _
    rw [count_add_screened 113 14 4 (by decide) (by decide), c113,
      show screenedCount 113 14 4 = 1 by decide +kernel]
  have c139 : Nat.count Nat.Prime 139 = 33 := by
    change Nat.count Nat.Prime (127 + 12) = _
    rw [count_add_screened 127 12 4 (by decide) (by decide), c127,
      show screenedCount 127 12 4 = 3 by decide +kernel]
  have c149 : Nat.count Nat.Prime 149 = 34 := by
    change Nat.count Nat.Prime (139 + 10) = _
    rw [count_add_screened 139 10 4 (by decide) (by decide), c139,
      show screenedCount 139 10 4 = 1 by decide +kernel]
  have c181 : Nat.count Nat.Prime 181 = 41 := by
    change Nat.count Nat.Prime (149 + 32) = _
    rw [count_add_screened 149 32 5 (by decide) (by decide), c149,
      show screenedCount 149 32 5 = 7 by decide +kernel]
  have c191 : Nat.count Nat.Prime 191 = 42 := by
    change Nat.count Nat.Prime (181 + 10) = _
    rw [count_add_screened 181 10 4 (by decide) (by decide), c181,
      show screenedCount 181 10 4 = 1 by decide +kernel]
  have c199 : Nat.count Nat.Prime 199 = 45 := by
    change Nat.count Nat.Prime (191 + 8) = _
    rw [count_add_screened 191 8 3 (by decide) (by decide), c191,
      show screenedCount 191 8 3 = 3 by decide +kernel]
  have c211 : Nat.count Nat.Prime 211 = 46 := by
    change Nat.count Nat.Prime (199 + 12) = _
    rw [count_add_screened 199 12 4 (by decide) (by decide), c199,
      show screenedCount 199 12 4 = 1 by decide +kernel]
  have c223 : Nat.count Nat.Prime 223 = 47 := by
    change Nat.count Nat.Prime (211 + 12) = _
    rw [count_add_screened 211 12 4 (by decide) (by decide), c211,
      show screenedCount 211 12 4 = 1 by decide +kernel]
  have c293 : Nat.count Nat.Prime 293 = 61 := by
    change Nat.count Nat.Prime (223 + 70) = _
    rw [count_add_screened 223 70 7 (by decide) (by decide), c223,
      show screenedCount 223 70 7 = 14 by decide +kernel]
  have c307 : Nat.count Nat.Prime 307 = 62 := by
    change Nat.count Nat.Prime (293 + 14) = _
    rw [count_add_screened 293 14 4 (by decide) (by decide), c293,
      show screenedCount 293 14 4 = 1 by decide +kernel]
  have c359 : Nat.count Nat.Prime 359 = 71 := by
    change Nat.count Nat.Prime (307 + 52) = _
    rw [count_add_screened 307 52 6 (by decide) (by decide), c307,
      show screenedCount 307 52 6 = 9 by decide +kernel]
  have c367 : Nat.count Nat.Prime 367 = 72 := by
    change Nat.count Nat.Prime (359 + 8) = _
    rw [count_add_screened 359 8 3 (by decide) (by decide), c359,
      show screenedCount 359 8 3 = 1 by decide +kernel]
  have c523 : Nat.count Nat.Prime 523 = 98 := by
    change Nat.count Nat.Prime (367 + 156) = _
    rw [count_add_screened 367 156 8 (by decide) (by decide), c367,
      show screenedCount 367 156 8 = 26 by decide +kernel]
  have c541 : Nat.count Nat.Prime 541 = 99 := by
    change Nat.count Nat.Prime (523 + 18) = _
    rw [count_add_screened 523 18 5 (by decide) (by decide), c523,
      show screenedCount 523 18 5 = 1 by decide +kernel]
  have c887 : Nat.count Nat.Prime 887 = 153 := by
    change Nat.count Nat.Prime (541 + 346) = _
    rw [count_add_screened 541 346 9 (by decide) (by decide), c541,
      show screenedCount 541 346 9 = 54 by decide +kernel]
  have c907 : Nat.count Nat.Prime 907 = 154 := by
    change Nat.count Nat.Prime (887 + 20) = _
    rw [count_add_screened 887 20 5 (by decide) (by decide), c887,
      show screenedCount 887 20 5 = 1 by decide +kernel]
  have c1069 : Nat.count Nat.Prime 1069 = 179 := by
    change Nat.count Nat.Prime (907 + 162) = _
    rw [count_add_screened 907 162 8 (by decide) (by decide), c907,
      show screenedCount 907 162 8 = 25 by decide +kernel]
  have c1087 : Nat.count Nat.Prime 1087 = 180 := by
    change Nat.count Nat.Prime (1069 + 18) = _
    rw [count_add_screened 1069 18 5 (by decide) (by decide), c1069,
      show screenedCount 1069 18 5 = 1 by decide +kernel]
  have c1129 : Nat.count Nat.Prime 1129 = 188 := by
    change Nat.count Nat.Prime (1087 + 42) = _
    rw [count_add_screened 1087 42 6 (by decide) (by decide), c1087,
      show screenedCount 1087 42 6 = 8 by decide +kernel]
  have c1151 : Nat.count Nat.Prime 1151 = 189 := by
    change Nat.count Nat.Prime (1129 + 22) = _
    rw [count_add_screened 1129 22 5 (by decide) (by decide), c1129,
      show screenedCount 1129 22 5 = 1 by decide +kernel]
  have c1327 : Nat.count Nat.Prime 1327 = 216 := by
    change Nat.count Nat.Prime (1151 + 176) = _
    rw [count_add_screened 1151 176 8 (by decide) (by decide), c1151,
      show screenedCount 1151 176 8 = 27 by decide +kernel]
  have c1361 : Nat.count Nat.Prime 1361 = 217 := by
    change Nat.count Nat.Prime (1327 + 34) = _
    rw [count_add_screened 1327 34 6 (by decide) (by decide), c1327,
      show screenedCount 1327 34 6 = 1 by decide +kernel]
  have c1669 : Nat.count Nat.Prime 1669 = 262 := by
    change Nat.count Nat.Prime (1361 + 308) = _
    rw [count_add_screened 1361 308 9 (by decide) (by decide), c1361,
      show screenedCount 1361 308 9 = 45 by decide +kernel]
  have c1693 : Nat.count Nat.Prime 1693 = 263 := by
    change Nat.count Nat.Prime (1669 + 24) = _
    rw [count_add_screened 1669 24 5 (by decide) (by decide), c1669,
      show screenedCount 1669 24 5 = 1 by decide +kernel]
  have c1831 : Nat.count Nat.Prime 1831 = 281 := by
    change Nat.count Nat.Prime (1693 + 138) = _
    rw [count_add_screened 1693 138 8 (by decide) (by decide), c1693,
      show screenedCount 1693 138 8 = 18 by decide +kernel]
  have c1847 : Nat.count Nat.Prime 1847 = 282 := by
    change Nat.count Nat.Prime (1831 + 16) = _
    rw [count_add_screened 1831 16 4 (by decide) (by decide), c1831,
      show screenedCount 1831 16 4 = 1 by decide +kernel]
  have c1933 : Nat.count Nat.Prime 1933 = 294 := by
    change Nat.count Nat.Prime (1847 + 86) = _
    rw [count_add_screened 1847 86 7 (by decide) (by decide), c1847,
      show screenedCount 1847 86 7 = 12 by decide +kernel]
  have c1949 : Nat.count Nat.Prime 1949 = 295 := by
    change Nat.count Nat.Prime (1933 + 16) = _
    rw [count_add_screened 1933 16 4 (by decide) (by decide), c1933,
      show screenedCount 1933 16 4 = 1 by decide +kernel]
  have c2477 : Nat.count Nat.Prime 2477 = 366 := by
    change Nat.count Nat.Prime (1949 + 528) = _
    rw [count_add_screened 1949 528 10 (by decide) (by decide), c1949,
      show screenedCount 1949 528 10 = 71 by decide +kernel]
  have c2503 : Nat.count Nat.Prime 2503 = 367 := by
    change Nat.count Nat.Prime (2477 + 26) = _
    rw [count_add_screened 2477 26 5 (by decide) (by decide), c2477,
      show screenedCount 2477 26 5 = 1 by decide +kernel]
  have c2971 : Nat.count Nat.Prime 2971 = 428 := by
    change Nat.count Nat.Prime (2503 + 468) = _
    rw [count_add_screened 2503 468 9 (by decide) (by decide), c2503,
      show screenedCount 2503 468 9 = 61 by decide +kernel]
  have c2999 : Nat.count Nat.Prime 2999 = 429 := by
    change Nat.count Nat.Prime (2971 + 28) = _
    rw [count_add_screened 2971 28 5 (by decide) (by decide), c2971,
      show screenedCount 2971 28 5 = 1 by decide +kernel]
  have c3089 : Nat.count Nat.Prime 3089 = 441 := by
    change Nat.count Nat.Prime (2999 + 90) = _
    rw [count_add_screened 2999 90 7 (by decide) (by decide), c2999,
      show screenedCount 2999 90 7 = 12 by decide +kernel]
  have c3109 : Nat.count Nat.Prime 3109 = 442 := by
    change Nat.count Nat.Prime (3089 + 20) = _
    rw [count_add_screened 3089 20 5 (by decide) (by decide), c3089,
      show screenedCount 3089 20 5 = 1 by decide +kernel]
  have c3271 : Nat.count Nat.Prime 3271 = 461 := by
    change Nat.count Nat.Prime (3109 + 162) = _
    rw [count_add_screened 3109 162 8 (by decide) (by decide), c3109,
      show screenedCount 3109 162 8 = 19 by decide +kernel]
  have c3299 : Nat.count Nat.Prime 3299 = 462 := by
    change Nat.count Nat.Prime (3271 + 28) = _
    rw [count_add_screened 3271 28 5 (by decide) (by decide), c3271,
      show screenedCount 3271 28 5 = 1 by decide +kernel]
  have c3739 : Nat.count Nat.Prime 3739 = 521 := by
    change Nat.count Nat.Prime (3299 + 440) = _
    rw [count_add_screened 3299 440 9 (by decide) (by decide), c3299,
      show screenedCount 3299 440 9 = 59 by decide +kernel]
  have c3761 : Nat.count Nat.Prime 3761 = 522 := by
    change Nat.count Nat.Prime (3739 + 22) = _
    rw [count_add_screened 3739 22 5 (by decide) (by decide), c3739,
      show screenedCount 3739 22 5 = 1 by decide +kernel]
  have c4297 : Nat.count Nat.Prime 4297 = 589 := by
    change Nat.count Nat.Prime (3761 + 536) = _
    rw [count_add_screened 3761 536 10 (by decide) (by decide), c3761,
      show screenedCount 3761 536 10 = 67 by decide +kernel]
  have c4327 : Nat.count Nat.Prime 4327 = 590 := by
    change Nat.count Nat.Prime (4297 + 30) = _
    rw [count_add_screened 4297 30 5 (by decide) (by decide), c4297,
      show screenedCount 4297 30 5 = 1 by decide +kernel]
  have c5351 : Nat.count Nat.Prime 5351 = 707 := by
    change Nat.count Nat.Prime (4327 + 1024) = _
    rw [count_add_screened 4327 1024 10 (by decide) (by decide), c4327,
      show screenedCount 4327 1024 10 = 117 by decide +kernel]
  have c5381 : Nat.count Nat.Prime 5381 = 708 := by
    change Nat.count Nat.Prime (5351 + 30) = _
    rw [count_add_screened 5351 30 5 (by decide) (by decide), c5351,
      show screenedCount 5351 30 5 = 1 by decide +kernel]
  have c5531 : Nat.count Nat.Prime 5531 = 731 := by
    change Nat.count Nat.Prime (5381 + 150) = _
    rw [count_add_screened 5381 150 8 (by decide) (by decide), c5381,
      show screenedCount 5381 150 8 = 23 by decide +kernel]
  have c5557 : Nat.count Nat.Prime 5557 = 732 := by
    change Nat.count Nat.Prime (5531 + 26) = _
    rw [count_add_screened 5531 26 5 (by decide) (by decide), c5531,
      show screenedCount 5531 26 5 = 1 by decide +kernel]
  have c5591 : Nat.count Nat.Prime 5591 = 737 := by
    change Nat.count Nat.Prime (5557 + 34) = _
    rw [count_add_screened 5557 34 6 (by decide) (by decide), c5557,
      show screenedCount 5557 34 6 = 5 by decide +kernel]
  have c5623 : Nat.count Nat.Prime 5623 = 738 := by
    change Nat.count Nat.Prime (5591 + 32) = _
    rw [count_add_screened 5591 32 5 (by decide) (by decide), c5591,
      show screenedCount 5591 32 5 = 1 by decide +kernel]
  have c7671 : Nat.count Nat.Prime 7671 = 972 := by
    change Nat.count Nat.Prime (5623 + 2048) = _
    rw [count_add_screened 5623 2048 11 (by decide) (by decide), c5623,
      show screenedCount 5623 2048 11 = 234 by decide +kernel]
  have c9551 : Nat.count Nat.Prime 9551 = 1182 := by
    change Nat.count Nat.Prime (7671 + 1880) = _
    rw [count_add_screened 7671 1880 11 (by decide) (by decide), c7671,
      show screenedCount 7671 1880 11 = 210 by decide +kernel]
  have c9587 : Nat.count Nat.Prime 9587 = 1183 := by
    change Nat.count Nat.Prime (9551 + 36) = _
    rw [count_add_screened 9551 36 6 (by decide) (by decide), c9551,
      show screenedCount 9551 36 6 = 1 by decide +kernel]
  have c10799 : Nat.count Nat.Prime 10799 = 1314 := by
    change Nat.count Nat.Prime (9587 + 1212) = _
    rw [count_add_screened 9587 1212 11 (by decide) (by decide), c9587,
      show screenedCount 9587 1212 11 = 131 by decide +kernel]
  have c10831 : Nat.count Nat.Prime 10831 = 1315 := by
    change Nat.count Nat.Prime (10799 + 32) = _
    rw [count_add_screened 10799 32 5 (by decide) (by decide), c10799,
      show screenedCount 10799 32 5 = 1 by decide +kernel]
  have c12073 : Nat.count Nat.Prime 12073 = 1445 := by
    change Nat.count Nat.Prime (10831 + 1242) = _
    rw [count_add_screened 10831 1242 11 (by decide) (by decide), c10831,
      show screenedCount 10831 1242 11 = 130 by decide +kernel]
  have c12097 : Nat.count Nat.Prime 12097 = 1446 := by
    change Nat.count Nat.Prime (12073 + 24) = _
    rw [count_add_screened 12073 24 5 (by decide) (by decide), c12073,
      show screenedCount 12073 24 5 = 1 by decide +kernel]
  have c14145 : Nat.count Nat.Prime 14145 = 1664 := by
    change Nat.count Nat.Prime (12097 + 2048) = _
    rw [count_add_screened 12097 2048 11 (by decide) (by decide), c12097,
      show screenedCount 12097 2048 11 = 218 by decide +kernel]
  have c16141 : Nat.count Nat.Prime 16141 = 1878 := by
    change Nat.count Nat.Prime (14145 + 1996) = _
    rw [count_add_screened 14145 1996 11 (by decide) (by decide), c14145,
      show screenedCount 14145 1996 11 = 214 by decide +kernel]
  have c16183 : Nat.count Nat.Prime 16183 = 1879 := by
    change Nat.count Nat.Prime (16141 + 42) = _
    rw [count_add_screened 16141 42 6 (by decide) (by decide), c16141,
      show screenedCount 16141 42 6 = 1 by decide +kernel]
  have c17257 : Nat.count Nat.Prime 17257 = 1985 := by
    change Nat.count Nat.Prime (16183 + 1074) = _
    rw [count_add_screened 16183 1074 11 (by decide) (by decide), c16183,
      show screenedCount 16183 1074 11 = 106 by decide +kernel]
  have c17291 : Nat.count Nat.Prime 17291 = 1986 := by
    change Nat.count Nat.Prime (17257 + 34) = _
    rw [count_add_screened 17257 34 6 (by decide) (by decide), c17257,
      show screenedCount 17257 34 6 = 1 by decide +kernel]
  have c19333 : Nat.count Nat.Prime 19333 = 2190 := by
    change Nat.count Nat.Prime (17291 + 2042) = _
    rw [count_add_screened 17291 2042 11 (by decide) (by decide), c17291,
      show screenedCount 17291 2042 11 = 204 by decide +kernel]
  have c19373 : Nat.count Nat.Prime 19373 = 2191 := by
    change Nat.count Nat.Prime (19333 + 40) = _
    rw [count_add_screened 19333 40 6 (by decide) (by decide), c19333,
      show screenedCount 19333 40 6 = 1 by decide +kernel]
  have c21421 : Nat.count Nat.Prime 21421 = 2405 := by
    change Nat.count Nat.Prime (19373 + 2048) = _
    rw [count_add_screened 19373 2048 11 (by decide) (by decide), c19373,
      show screenedCount 19373 2048 11 = 214 by decide +kernel]
  have c22817 : Nat.count Nat.Prime 22817 = 2549 := by
    change Nat.count Nat.Prime (21421 + 1396) = _
    rw [count_add_screened 21421 1396 11 (by decide) (by decide), c21421,
      show screenedCount 21421 1396 11 = 144 by decide +kernel]
  have c22853 : Nat.count Nat.Prime 22853 = 2550 := by
    change Nat.count Nat.Prime (22817 + 36) = _
    rw [count_add_screened 22817 36 6 (by decide) (by decide), c22817,
      show screenedCount 22817 36 6 = 1 by decide +kernel]
  have c24901 : Nat.count Nat.Prime 24901 = 2751 := by
    change Nat.count Nat.Prime (22853 + 2048) = _
    rw [count_add_screened 22853 2048 11 (by decide) (by decide), c22853,
      show screenedCount 22853 2048 11 = 201 by decide +kernel]
  have c25261 : Nat.count Nat.Prime 25261 = 2787 := by
    change Nat.count Nat.Prime (24901 + 360) = _
    rw [count_add_screened 24901 360 9 (by decide) (by decide), c24901,
      show screenedCount 24901 360 9 = 36 by decide +kernel]
  have c25301 : Nat.count Nat.Prime 25301 = 2788 := by
    change Nat.count Nat.Prime (25261 + 40) = _
    rw [count_add_screened 25261 40 6 (by decide) (by decide), c25261,
      show screenedCount 25261 40 6 = 1 by decide +kernel]
  have c27349 : Nat.count Nat.Prime 27349 = 2991 := by
    change Nat.count Nat.Prime (25301 + 2048) = _
    rw [count_add_screened 25301 2048 11 (by decide) (by decide), c25301,
      show screenedCount 25301 2048 11 = 203 by decide +kernel]
  have c29397 : Nat.count Nat.Prime 29397 = 3193 := by
    change Nat.count Nat.Prime (27349 + 2048) = _
    rw [count_add_screened 27349 2048 11 (by decide) (by decide), c27349,
      show screenedCount 27349 2048 11 = 202 by decide +kernel]
  have c30593 : Nat.count Nat.Prime 30593 = 3301 := by
    change Nat.count Nat.Prime (29397 + 1196) = _
    rw [count_add_screened 29397 1196 11 (by decide) (by decide), c29397,
      show screenedCount 29397 1196 11 = 108 by decide +kernel]
  have c30631 : Nat.count Nat.Prime 30631 = 3302 := by
    change Nat.count Nat.Prime (30593 + 38) = _
    rw [count_add_screened 30593 38 6 (by decide) (by decide), c30593,
      show screenedCount 30593 38 6 = 1 by decide +kernel]
  have c32679 : Nat.count Nat.Prime 32679 = 3505 := by
    change Nat.count Nat.Prime (30631 + 2048) = _
    rw [count_add_screened 30631 2048 11 (by decide) (by decide), c30631,
      show screenedCount 30631 2048 11 = 203 by decide +kernel]
  have c34727 : Nat.count Nat.Prime 34727 = 3708 := by
    change Nat.count Nat.Prime (32679 + 2048) = _
    rw [count_add_screened 32679 2048 11 (by decide) (by decide), c32679,
      show screenedCount 32679 2048 11 = 203 by decide +kernel]
  have c34981 : Nat.count Nat.Prime 34981 = 3731 := by
    change Nat.count Nat.Prime (34727 + 254) = _
    rw [count_add_screened 34727 254 8 (by decide) (by decide), c34727,
      show screenedCount 34727 254 8 = 23 by decide +kernel]
  have c35023 : Nat.count Nat.Prime 35023 = 3732 := by
    change Nat.count Nat.Prime (34981 + 42) = _
    rw [count_add_screened 34981 42 6 (by decide) (by decide), c34981,
      show screenedCount 34981 42 6 = 1 by decide +kernel]
  have c37071 : Nat.count Nat.Prime 37071 = 3931 := by
    change Nat.count Nat.Prime (35023 + 2048) = _
    rw [count_add_screened 35023 2048 11 (by decide) (by decide), c35023,
      show screenedCount 35023 2048 11 = 199 by decide +kernel]
  have c39119 : Nat.count Nat.Prime 39119 = 4118 := by
    change Nat.count Nat.Prime (37071 + 2048) = _
    rw [count_add_screened 37071 2048 11 (by decide) (by decide), c37071,
      show screenedCount 37071 2048 11 = 187 by decide +kernel]
  have c41167 : Nat.count Nat.Prime 41167 = 4307 := by
    change Nat.count Nat.Prime (39119 + 2048) = _
    rw [count_add_screened 39119 2048 11 (by decide) (by decide), c39119,
      show screenedCount 39119 2048 11 = 189 by decide +kernel]
  have c43215 : Nat.count Nat.Prime 43215 = 4512 := by
    change Nat.count Nat.Prime (41167 + 2048) = _
    rw [count_add_screened 41167 2048 11 (by decide) (by decide), c41167,
      show screenedCount 41167 2048 11 = 205 by decide +kernel]
  have c45263 : Nat.count Nat.Prime 45263 = 4695 := by
    change Nat.count Nat.Prime (43215 + 2048) = _
    rw [count_add_screened 43215 2048 11 (by decide) (by decide), c43215,
      show screenedCount 43215 2048 11 = 183 by decide +kernel]
  have c47311 : Nat.count Nat.Prime 47311 = 4879 := by
    change Nat.count Nat.Prime (45263 + 2048) = _
    rw [count_add_screened 45263 2048 11 (by decide) (by decide), c45263,
      show screenedCount 45263 2048 11 = 184 by decide +kernel]
  have c49359 : Nat.count Nat.Prime 49359 = 5070 := by
    change Nat.count Nat.Prime (47311 + 2048) = _
    rw [count_add_screened 47311 2048 11 (by decide) (by decide), c47311,
      show screenedCount 47311 2048 11 = 191 by decide +kernel]
  have c51407 : Nat.count Nat.Prime 51407 = 5256 := by
    change Nat.count Nat.Prime (49359 + 2048) = _
    rw [count_add_screened 49359 2048 11 (by decide) (by decide), c49359,
      show screenedCount 49359 2048 11 = 186 by decide +kernel]
  have c53455 : Nat.count Nat.Prime 53455 = 5451 := by
    change Nat.count Nat.Prime (51407 + 2048) = _
    rw [count_add_screened 51407 2048 11 (by decide) (by decide), c51407,
      show screenedCount 51407 2048 11 = 195 by decide +kernel]
  have c55503 : Nat.count Nat.Prime 55503 = 5633 := by
    change Nat.count Nat.Prime (53455 + 2048) = _
    rw [count_add_screened 53455 2048 11 (by decide) (by decide), c53455,
      show screenedCount 53455 2048 11 = 182 by decide +kernel]
  have c56999 : Nat.count Nat.Prime 56999 = 5781 := by
    change Nat.count Nat.Prime (55503 + 1496) = _
    rw [count_add_screened 55503 1496 11 (by decide) (by decide), c55503,
      show screenedCount 55503 1496 11 = 148 by decide +kernel]
  have c57037 : Nat.count Nat.Prime 57037 = 5782 := by
    change Nat.count Nat.Prime (56999 + 38) = _
    rw [count_add_screened 56999 38 6 (by decide) (by decide), c56999,
      show screenedCount 56999 38 6 = 1 by decide +kernel]
  interval_cases n
  · exact witnessSound (n := 1) (x := 2) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c3 c5 (by decide)
  · exact witnessSound (n := 2) (x := 3) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c5 c7 (by decide)
  · exact witnessSound (n := 3) (x := 4) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c7 c11 (by decide)
  · exact witnessSound (n := 4) (x := 8) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c19 c23 (by decide)
  · exact witnessSound (n := 5) (x := 16) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c53 c59 (by decide)
  · exact witnessSound (n := 6) (x := 9) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c23 c29 (by decide)
  · exact witnessSound (n := 7) (x := 72) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c359 c367 (by decide)
  · exact witnessSound (n := 8) (x := 24) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c89 c97 (by decide)
  · exact witnessSound (n := 9) (x := 42) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c181 c191 (by decide)
  · exact witnessSound (n := 10) (x := 34) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c139 c149 (by decide)
  · exact witnessSound (n := 11) (x := 46) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c199 c211 (by decide)
  · exact witnessSound (n := 12) (x := 47) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c211 c223 (by decide)
  · exact witnessSound (n := 13) (x := 30) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c113 c127 (by decide)
  · exact witnessSound (n := 14) (x := 62) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c293 c307 (by decide)
  · exact witnessSound (n := 15) (x := 282) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c1831 c1847 (by decide)
  · exact witnessSound (n := 16) (x := 295) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c1933 c1949 (by decide)
  · exact witnessSound (n := 17) (x := 180) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c1069 c1087 (by decide)
  · exact witnessSound (n := 18) (x := 99) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c523 c541 (by decide)
  · exact witnessSound (n := 19) (x := 442) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c3089 c3109 (by decide)
  · exact witnessSound (n := 20) (x := 154) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c887 c907 (by decide)
  · exact witnessSound (n := 21) (x := 522) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c3739 c3761 (by decide)
  · exact witnessSound (n := 22) (x := 189) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c1129 c1151 (by decide)
  · exact witnessSound (n := 23) (x := 1446) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c12073 c12097 (by decide)
  · exact witnessSound (n := 24) (x := 263) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c1669 c1693 (by decide)
  · exact witnessSound (n := 25) (x := 732) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c5531 c5557 (by decide)
  · exact witnessSound (n := 26) (x := 367) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c2477 c2503 (by decide)
  · exact witnessSound (n := 27) (x := 462) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c3271 c3299 (by decide)
  · exact witnessSound (n := 28) (x := 429) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c2971 c2999 (by decide)
  · exact witnessSound (n := 29) (x := 708) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c5351 c5381 (by decide)
  · exact witnessSound (n := 30) (x := 590) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c4297 c4327 (by decide)
  · exact witnessSound (n := 31) (x := 738) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c5591 c5623 (by decide)
  · exact witnessSound (n := 32) (x := 1315) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c10799 c10831 (by decide)
  · exact witnessSound (n := 33) (x := 1986) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c17257 c17291 (by decide)
  · exact witnessSound (n := 34) (x := 217) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c1327 c1361 (by decide)
  · exact witnessSound (n := 35) (x := 2550) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c22817 c22853 (by decide)
  · exact witnessSound (n := 36) (x := 1183) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c9551 c9587 (by decide)
  · exact witnessSound (n := 37) (x := 5782) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c56999 c57037 (by decide)
  · exact witnessSound (n := 38) (x := 3302) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c30593 c30631 (by decide)
  · exact witnessSound (n := 39) (x := 2788) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c25261 c25301 (by decide)
  · exact witnessSound (n := 40) (x := 2191) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c19333 c19373 (by decide)
  · exact witnessSound (n := 41) (x := 3732) (b := true)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c34981 c35023 (by decide)
  · exact witnessSound (n := 42) (x := 1879) (b := false)
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) c16141 c16183 (by decide)

end A111183

namespace OMA.R_oeis_a111183_R1

open OMA.S_oeis_a111183 A111183

/-- The gaps accounting for odd differences above the verified range. -/
def H1 : Prop :=
  ∀ k : ℕ, 22 ≤ k → ∃ x : ℕ, 2 ≤ x ∧ (x + 1).Prime ∧
    (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) = 2 * (k : ℤ)

/-- The gaps accounting for even differences above the verified range. -/
def H2 : Prop :=
  ∀ k : ℕ, 22 ≤ k → ∃ x : ℕ, 2 ≤ x ∧ ¬ (x + 1).Prime ∧
    (Nat.nth Nat.Prime x : ℤ) - (Nat.nth Nat.Prime (x - 1) : ℤ) = 2 * (k : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a111183.main := by
  intro hOdd hEven n hn
  by_cases hSmall : n ≤ 42
  · exact A111183.verifiedPrefix n hn hSmall
  · by_cases hParity : n % 2 = 0
    · obtain ⟨x, hx, hp, hgap⟩ := hEven (n / 2) (by omega)
      have hOne : 1 ≤ x := by omega
      refine ⟨x, hOne, ?_⟩
      rw [gapOfComposite x (n / 2) hOne hp hgap]
      omega
    · obtain ⟨x, hx, hp, hgap⟩ := hOdd (n / 2 + 1) (by omega)
      have hOne : 1 ≤ x := by omega
      refine ⟨x, hOne, ?_⟩
      rw [gapOfPrime x (n / 2 + 1) hOne hp hgap]
      omega

private theorem witness_index_ge_two {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hvalue : g (x + 1) - g x = (n : ℤ)) : 2 ≤ x := by
  by_contra! h
  have hxOne : x = 1 := by omega
  subst x
  change g 2 - g 1 = (n : ℤ) at hvalue
  rw [firstGap] at hvalue
  omega

/-- Each of the two tail hypotheses also follows from the original conjecture. -/
theorem tails_of_full (full : type_of% @OMA.S_oeis_a111183.main) : H1 ∧ H2 := by
  constructor
  · intro k hk
    have hpos : 1 ≤ 2 * k - 1 := by omega
    obtain ⟨x, hx, hvalue⟩ := full (2 * k - 1) hpos
    have hxTwo := witness_index_ge_two hpos hx hvalue
    have hvalueInt : g (x + 1) - g x = 2 * (k : ℤ) - 1 := by
      rw [hvalue]
      omega
    have hp : (x + 1).Prime := (oddGapIffPrime x hxTwo).mp (by
      rw [hvalueInt, Int.odd_iff]
      omega)
    refine ⟨x, hxTwo, hp, ?_⟩
    rw [gapFormula x hx, if_pos hp] at hvalueInt
    omega
  · intro k hk
    have hpos : 1 ≤ 2 * k := by omega
    obtain ⟨x, hx, hvalue⟩ := full (2 * k) hpos
    have hxTwo := witness_index_ge_two hpos hx hvalue
    have hvalueInt : g (x + 1) - g x = 2 * (k : ℤ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hvalue
    have hp : ¬ (x + 1).Prime := by
      intro h
      have hOdd := (oddGapIffPrime x hxTwo).mpr h
      rw [hvalueInt, Int.odd_iff] at hOdd
      omega
    refine ⟨x, hxTwo, hp, ?_⟩
    rw [gapFormula x hx, if_neg hp, sub_zero] at hvalueInt
    exact hvalueInt

end OMA.R_oeis_a111183_R1
