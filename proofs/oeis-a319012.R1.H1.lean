import OMAReductions.R_oeis_a319012_R1

open OMA.S_oeis_a319012

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

private lemma smallPrimes_cover : ∀ q < 42, q.Prime → q ∈ smallPrimes := by decide +kernel
private lemma smallPrimes_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide +kernel

private def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimes.all (fun q => decide (p < q * q ∨ p % q ≠ 0))

private lemma isPrimeB_sound (p : ℕ) (hp : p < 1764) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨hp2, hall⟩
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  have hmf : p.minFac.Prime := Nat.minFac_prime h1
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 42 := by nlinarith
  have hmem : p.minFac ∈ smallPrimes := smallPrimes_cover p.minFac hlt hmf
  have hq := hall p.minFac hmem
  have hdvd : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  rcases hq with hlt2 | hne
  · nlinarith
  · exact hne hdvd

private lemma isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  by_cases hlt : p < q * q
  · exact Or.inl hlt
  · right
    intro hmod
    have hq2 := smallPrimes_ge2 q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
    · omega
    · nlinarith

private def primes256 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
  283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
  419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
  547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
  1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
  1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619
]

private def checkSeq : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | fuel + 1, m, _, [] => true
  | fuel + 1, m, c, p :: rest =>
    if isPrimeB m then
      decide (m = p ∧ m < 1764) && checkSeq fuel (m + 1) (c + 1) rest
    else
      decide (m < 1764) && checkSeq fuel (m + 1) c (p :: rest)

private lemma checkSeq_sound : ∀ (fuel m c : ℕ) (L : List ℕ),
    c = Nat.count Nat.Prime m →
    checkSeq fuel m c L = true →
    ∀ j : ℕ, j < L.length → Nat.nth Nat.Prime (c + j) = L.getD j 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro m c L _ h j hj
    cases L with
    | nil => simp at hj
    | cons _ _ => simp [checkSeq] at h
  | succ f ih =>
    intro m c L hc h j hj
    cases L with
    | nil => simp at hj
    | cons p rest =>
      simp only [checkSeq] at h
      split_ifs at h with hpb
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨⟨rfl, hmlt⟩, hrest⟩
        have hmp : m.Prime := isPrimeB_sound m hmlt hpb
        have hc' : c + 1 = Nat.count Nat.Prime (m + 1) := by
          rw [Nat.count_succ, if_pos hmp, hc]
        cases j with
        | zero =>
          simp only [Nat.add_zero, List.getD_cons_zero]
          rw [hc]
          exact Nat.nth_count hmp
        | succ j' =>
          simp only [List.getD_cons_succ]
          simp only [List.length_cons] at hj
          rw [show c + (j' + 1) = (c + 1) + j' by omega]
          exact ih (m + 1) (c + 1) rest hc' hrest j' (by omega)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨hmlt, hrest⟩
        have hnp : ¬ m.Prime := fun hp => hpb (isPrimeB_complete m hp)
        have hc' : c = Nat.count Nat.Prime (m + 1) := by
          rw [Nat.count_succ, if_neg hnp, hc, add_zero]
        exact ih (m + 1) c (p :: rest) hc' hrest j hj

private lemma primes256_ok : checkSeq 1624 0 0 primes256 = true := by decide +kernel
private lemma primes256_len : primes256.length = 256 := by decide +kernel

private lemma nth_prime_eq (k : ℕ) (hk : k < 256) :
    Nat.nth Nat.Prime k = primes256.getD k 0 := by
  have h := checkSeq_sound 1624 0 0 primes256 (by simp) primes256_ok k
  rw [primes256_len, Nat.zero_add] at h
  exact h hk

private def aB (T : List ℕ) (n : ℕ) : ℕ :=
  ((List.range n).map (fun j => T.getD (n * j + j) 0)).sum

private lemma a_eq_aB (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) : a n = aB primes256 n := by
  unfold a aB
  have h1 : ∑ i ∈ Finset.Icc 1 n, Nat.nth Nat.Prime (n * (i - 1) + i - 1) =
      ∑ j ∈ Finset.range n, Nat.nth Nat.Prime (n * j + j) := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi; simp only [Finset.mem_Icc] at hi
      congr 1; omega
  rw [h1]
  have h2 : ∑ j ∈ Finset.range n, Nat.nth Nat.Prime (n * j + j) =
      ∑ j ∈ Finset.range n, primes256.getD (n * j + j) 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    apply nth_prime_eq
    nlinarith
  rw [h2]
  have hsum : ∑ j ∈ Finset.range n, primes256.getD (n * j + j) 0 =
      ((List.range n).map (fun j => primes256.getD (n * j + j) 0)).sum := by
    have hnodup : (List.range n).Nodup := List.nodup_range
    have := List.sum_toFinset (fun j => primes256.getD (n * j + j) 0) hnodup
    simpa [List.toFinset_range] using this
  exact hsum

private def isNotSqB (v : ℕ) : Bool :=
  let r := Nat.sqrt v
  decide (r * r < v ∧ v < (r + 1) * (r + 1))

private lemma isNotSqB_sound (v : ℕ) (h : isNotSqB v = true) : ¬ IsSquare v := by
  simp only [isNotSqB, decide_eq_true_eq] at h
  rintro ⟨s, rfl⟩
  have hle : s ≤ Nat.sqrt (s * s) ∨ Nat.sqrt (s * s) + 1 ≤ s := by omega
  rcases hle with h1 | h2
  · nlinarith
  · nlinarith

private lemma check_non_sq :
    ([1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ).all
      (fun n => isNotSqB (aB primes256 n)) = true := by decide +kernel

private lemma val_2 : aB primes256 2 = 9 := by decide +kernel
private lemma val_3 : aB primes256 3 = 36 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a319012_R1.H1 := by
  intro n h1 h16
  rw [a_eq_aB n h1 h16]
  have hcases : n = 2 ∨ n = 3 ∨ n ∈ ([1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  rcases hcases with rfl | rfl | hmem
  · simp [val_2]; exact ⟨3, by norm_num⟩
  · simp [val_3]; exact ⟨6, by norm_num⟩
  · have hnsq : ¬ IsSquare (aB primes256 n) :=
      isNotSqB_sound _ (List.all_eq_true.mp check_non_sq n hmem)
    have hne : ¬ (n = 2 ∨ n = 3) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    exact ⟨fun h => absurd h hnsq, fun h => absurd h hne⟩
