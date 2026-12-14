import OMAReductions.R_oeis_a071330_R1

/-!
# Proof of oeis-a071330.R1.H1

We verify that every even integer `2 * n` with `1 ≤ n ≤ 3000` is a sum of two prime powers
(with `1` included as a prime power). For `n = 1`, `2 = 1 + 1` gives `k = 1`.
For `2 ≤ n ≤ 3000`, every `2 * n` is a sum of two primes `p + q` with `p ≤ n` drawn from
a 25-element list of small primes and `q = 2 * n - p ≤ 6000` certified prime via trial
division against the 21 primes `≤ 73` (`73 < √6000 < 79`), verified by balanced binary
tree recursion to keep kernel reduction shallow and fast.
-/

namespace OMA.P_oeis_a071330_R1_H1

open OMA.S_oeis_a071330

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

private def witnessPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 97, 103, 139]

private def isPrime77 (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes.all fun p => decide (m < p * p) || decide (m % p ≠ 0)

private def isCompOrSmallPrime (k : ℕ) : Bool :=
  decide (k < 2) || decide (77 < k) || decide (k ∈ smallPrimes) ||
    smallPrimes.any fun q => decide (q < k) && decide (k % q = 0)

private def checkCompTree (lo : ℕ) : ℕ → Bool
  | 0 => isCompOrSmallPrime lo
  | d + 1 => checkCompTree lo d && checkCompTree (lo + 2 ^ d) d

private lemma checkCompTree_sound {lo d k : ℕ} (h : checkCompTree lo d = true)
    (hlo : lo ≤ k) (hhi : k < lo + 2 ^ d) : isCompOrSmallPrime k = true := by
  induction d generalizing lo with
  | zero =>
    have hk : k = lo := by omega
    subst hk; exact h
  | succ d ih =>
    simp only [checkCompTree, Bool.and_eq_true] at h
    by_cases hmid : k < lo + 2 ^ d
    · exact ih h.1 hlo hmid
    · have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih h.2 (by omega) (by omega)

private lemma comp_tree_ok : checkCompTree 0 7 = true := by decide

private lemma smallPrimes_ge2 : ∀ q ∈ smallPrimes, 2 ≤ q := by decide

private lemma prime_le77_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 77) : p ∈ smallPrimes := by
  have h := checkCompTree_sound comp_tree_ok (by omega : 0 ≤ p) (by omega : p < 0 + 2 ^ 7)
  simp only [isCompOrSmallPrime, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  rcases h with ((hlt | hgt) | hmem) | ⟨q, hq_mem, hq_lt, hq_mod⟩
  · have := hp.two_le; omega
  · omega
  · exact hmem
  · have hq2 : 2 ≤ q := smallPrimes_ge2 q hq_mem
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hq_mod
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2 <;> omega

private lemma isPrime77_sound {m : ℕ} (hm : m ≤ 6000) (h : isPrime77 m = true) : m.Prime := by
  simp only [isPrime77, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hm2, hdiv⟩ := h
  by_contra hnp
  have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hle77 : m.minFac ≤ 77 := by nlinarith
  have hmem : m.minFac ∈ smallPrimes := prime_le77_mem hmf hle77
  have hcheck := hdiv m.minFac hmem
  rcases hcheck with hlt | hne
  · nlinarith
  · exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))

private lemma witnessPrimes_ok : witnessPrimes.all (fun p => decide (p ≤ 6000) && isPrime77 p) = true := by
  decide

private lemma witnessPrimes_prime {p : ℕ} (hp : p ∈ witnessPrimes) : p.Prime := by
  have h := List.all_eq_true.mp witnessPrimes_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact isPrime77_sound h.1 h.2

private def hasWitness (n : ℕ) : Bool :=
  witnessPrimes.any fun p => decide (p ≤ n) && isPrime77 (2 * n - p)

private lemma hasWitness_sound {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 3000) (h : hasWitness n = true) :
    0 < count (2 * n) := by
  classical
  simp only [hasWitness, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp_mem, hp_le, hq⟩ := h
  have hp : p.Prime := witnessPrimes_prime hp_mem
  have hq' : (2 * n - p).Prime := isPrime77_sound (by omega) hq
  have hp_pp : IsPrimePower p := Or.inr ⟨p, 1, hp, by omega, by simp⟩
  have hq_pp : IsPrimePower (2 * n - p) := Or.inr ⟨2 * n - p, 1, hq', by omega, by simp⟩
  have hmem : p ∈ (Finset.Icc 1 (2 * n / 2)).filter
      fun k => IsPrimePower k ∧ IsPrimePower (2 * n - k) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hp2 : 2 ≤ p := hp.two_le
    refine ⟨⟨by omega, by omega⟩, hp_pp, hq_pp⟩
  unfold count
  exact Finset.card_pos.mpr ⟨p, hmem⟩

private def checkTree (lo : ℕ) : ℕ → Bool
  | 0 => hasWitness lo
  | d + 1 => checkTree lo d && checkTree (lo + 2 ^ d) d

private lemma checkTree_sound {lo d n : ℕ} (h : checkTree lo d = true)
    (hlo : lo ≤ n) (hhi : n < lo + 2 ^ d) : hasWitness n = true := by
  induction d generalizing lo with
  | zero =>
    have hn : n = lo := by omega
    subst hn; exact h
  | succ d ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hmid : n < lo + 2 ^ d
    · exact ih h.1 hlo hmid
    · have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact ih h.2 (by omega) (by omega)

private lemma tree1 : checkTree 2 8 = true := by decide
private lemma tree2 : checkTree 258 8 = true := by decide
private lemma tree3 : checkTree 514 8 = true := by decide
private lemma tree4 : checkTree 770 8 = true := by decide
private lemma tree5 : checkTree 1026 8 = true := by decide
private lemma tree6 : checkTree 1282 8 = true := by decide
private lemma tree7 : checkTree 1538 8 = true := by decide
private lemma tree8 : checkTree 1794 8 = true := by decide
private lemma tree9 : checkTree 2050 8 = true := by decide
private lemma tree10 : checkTree 2306 8 = true := by decide
private lemma tree11 : checkTree 2562 8 = true := by decide
private lemma tree12 : checkTree 2745 8 = true := by decide

private lemma case_one : 0 < count (2 * 1) := by
  classical
  have h1 : IsPrimePower 1 := Or.inl rfl
  have hmem : 1 ∈ (Finset.Icc 1 (2 * 1 / 2)).filter
      fun k => IsPrimePower k ∧ IsPrimePower (2 * 1 - k) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, h1, h1⟩
  unfold count
  exact Finset.card_pos.mpr ⟨1, hmem⟩

end OMA.P_oeis_a071330_R1_H1

theorem OMA.solution : OMA.R_oeis_a071330_R1.H1 := by
  open OMA.P_oeis_a071330_R1_H1 in
  intro n hn1 hn2
  by_cases h1 : n = 1
  · subst h1; exact case_one
  have hw : hasWitness n = true := by
    by_cases c1 : n < 258
    · exact checkTree_sound tree1 (by omega) c1
    by_cases c2 : n < 514
    · exact checkTree_sound tree2 (by omega) c2
    by_cases c3 : n < 770
    · exact checkTree_sound tree3 (by omega) c3
    by_cases c4 : n < 1026
    · exact checkTree_sound tree4 (by omega) c4
    by_cases c5 : n < 1282
    · exact checkTree_sound tree5 (by omega) c5
    by_cases c6 : n < 1538
    · exact checkTree_sound tree6 (by omega) c6
    by_cases c7 : n < 1794
    · exact checkTree_sound tree7 (by omega) c7
    by_cases c8 : n < 2050
    · exact checkTree_sound tree8 (by omega) c8
    by_cases c9 : n < 2306
    · exact checkTree_sound tree9 (by omega) c9
    by_cases c10 : n < 2562
    · exact checkTree_sound tree10 (by omega) c10
    by_cases c11 : n < 2818
    · exact checkTree_sound tree11 (by omega) c11
    exact checkTree_sound tree12 (by omega) (by omega)
  exact hasWitness_sound hn1 hn2 hw
