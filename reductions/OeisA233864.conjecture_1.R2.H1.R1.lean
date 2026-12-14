import OMAReductions.R_OeisA233864_conjecture_1_R2

-- Reduction OeisA233864.conjecture_1.R2.H1.R1 of step OeisA233864.conjecture_1.R2.H1
-- Credit: @anywheredoor

/-!
The Lean kernel certifies the initial segment through index 4891. The published
least-prime bound from Oliveira e Silva, Herzog and Pardi, Section 2.1 and
Table 4, covers subsequent totals through 4 × 10^18. For larger totals, ordinary
binary Goldbach suffices at a composite midpoint. A prime midpoint has a
central partition, so two unordered partitions suffice there.
-/

namespace OMA.R_OeisA233864_conjecture_1_R2_H1_R1

private def center (n : ℕ) : ℕ := 2 * n - 1

private def distances (n : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (center n)).filter fun m =>
    (center n - m).Prime ∧ (center n + m).Prime

private def DistinctPartition (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = 2 * center n

/-- The distance and the smaller prime determine each other. -/
private theorem nonempty_iff_distinct_partition (n : ℕ) (hn : 3 < n) :
    (distances n).Nonempty ↔ DistinctPartition n := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hmRange, hp, hq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmLower, hmUpper⟩ := Finset.mem_Ico.mp hmRange
    exact ⟨center n - m, center n + m, hp, hq, by omega, by omega⟩
  · rintro ⟨p, q, hp, hq, hpq, hsum⟩
    have hp₂ := hp.two_le
    have hqOdd := hq.eq_two_or_odd.resolve_left (by omega)
    have hpOdd := hp.eq_two_or_odd.resolve_left (by omega)
    have hcenter : center n % 2 = 1 := by unfold center; omega
    refine ⟨center n - p, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩⟩
    · rwa [show center n - (center n - p) = p by omega]
    · rwa [show center n + (center n - p) = q by omega]

/-- If the midpoint is composite, every binary Goldbach partition is noncentral. -/
private theorem nonempty_of_binary_goldbach_of_not_prime {n : ℕ} (hn : 3 < n)
    (hcenter : ¬ (center n).Prime)
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * center n) :
    (distances n).Nonempty := by
  obtain ⟨p, q, hp, hq, hsum⟩ := h
  have hne : p ≠ q := by
    intro heq
    have heqcenter : p = center n := by omega
    exact hcenter (heqcenter ▸ hp)
  apply (nonempty_iff_distinct_partition n hn).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨p, q, hp, hq, hlt, hsum⟩
  · exact ⟨q, p, hq, hp, hgt, by omega⟩

/-- A published upper bound for the smaller prime transfers as soon as the midpoint exceeds it. -/
private theorem nonempty_of_small_prime {n B : ℕ} (hn : 3 < n) (hc : B < center n)
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ B ∧ p + q = 2 * center n) :
    (distances n).Nonempty := by
  obtain ⟨p, q, hp, hq, hb, hsum⟩ := h
  exact (nonempty_iff_distinct_partition n hn).2 ⟨p, q, hp, hq, by omega, hsum⟩

private def PrimePredecessorWitness (n m : ℕ) : Prop :=
  2 ≤ m ∧ m < center n ∧ (center n - m).Prime ∧
    (center n + m).Prime ∧ (m - 1).Prime

-- Every composite below 20000 has a prime divisor at most 141.
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]
private def smallPrimorial : ℕ := 10014646650599190067509233131649940057366334653200433090

set_option maxRecDepth 20000 in
private theorem small_prime_table :
    ∀ p : Fin 142, smallPrimes.contains p.val = true ↔ p.val.Prime := by decide +kernel

set_option maxRecDepth 20000 in
private theorem small_prime_divisor :
    ∀ p : Fin 142, p.val.Prime → p.val ∣ smallPrimorial := by decide +kernel

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 141 then smallPrimes.contains p else
    decide (p < 20000 ∧ p.Coprime smallPrimorial)

private theorem prime_of_check {p : ℕ} (hp : primeCheck p = true) : p.Prime := by
  by_cases hs : p ≤ 141
  · have h := (small_prime_table ⟨p, by omega⟩).mp
    exact h (by simpa only [primeCheck, if_pos hs] using hp)
  · rw [primeCheck, if_neg hs, decide_eq_true_eq] at hp
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hdS hdD
    let q := d.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q ∣ d := Nat.minFac_dvd d
    have hS : p.sqrt < 142 := Nat.sqrt_lt'.2 (by omega)
    have hqS : q < 142 := (Nat.le_of_dvd (by omega) hqd).trans_lt (hdS.trans_lt hS)
    have hqP : q ∣ smallPrimorial := small_prime_divisor ⟨q, hqS⟩ hq
    have hqg := Nat.dvd_gcd (Nat.dvd_trans hqd hdD) hqP
    rw [show Nat.gcd p smallPrimorial = 1 from hp.2] at hqg
    have hq1 := Nat.dvd_one.mp hqg
    have := hq.two_le
    omega

private def checkCandidate (n m : ℕ) : Bool :=
  decide (2 ≤ m ∧ m < center n) &&
    (primeCheck (center n - m) && (primeCheck (center n + m) && primeCheck (m - 1)))

private theorem witness_of_check {n m : ℕ} (h : checkCandidate n m = true) :
    PrimePredecessorWitness n m := by
  simp only [checkCandidate, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hhi⟩, hp, hq, hpred⟩ := h
  exact ⟨hlo, hhi, prime_of_check hp, prime_of_check hq, prime_of_check hpred⟩

private def candidateDistances : List ℕ := [
  4, 6, 8, 12, 14, 18, 20, 24, 30, 32, 38, 42, 44, 48, 54, 60,
  62, 68, 72, 74, 80, 84, 90, 98, 102, 104, 108, 110, 114, 128, 132, 138,
  140, 150, 152, 158, 164, 168, 174, 180, 182, 192, 194, 198, 200, 212, 224, 228,
  230, 234, 240, 242, 252, 258, 264, 270, 272, 278, 282, 284, 294, 308, 312, 314,
  318, 332, 338, 348, 350, 354, 360, 368, 374, 380, 384, 390, 398, 402, 410, 420,
  422, 432, 434, 440, 444, 450, 458, 462, 464, 468, 480, 488, 492, 500, 504, 510,
  522, 524, 542, 548, 558, 564, 570, 572, 578, 588, 594, 600, 602, 608, 614, 618,
  620]

private def checkWitness (n : ℕ) : Bool :=
  candidateDistances.any (checkCandidate n)

private def checkBlock (b : ℕ) : Bool :=
  (List.range 100).all fun i => checkWitness (4 + 100 * b + i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem checked_blocks : ∀ b : Fin 49, checkBlock b.val = true := by decide +kernel

/-- Direct Lean-kernel certificate, stronger than H1 on the small range. -/
private theorem witness_through_4891 (n : ℕ) (hn₁ : 3 < n) (hn₂ : n ≤ 4891) :
    ∃ m, PrimePredecessorWitness n m := by
  let b := (n - 4) / 100
  let i := (n - 4) % 100
  have hb : b < 49 := by dsimp [b]; omega
  have hi : i ∈ List.range 100 := List.mem_range.mpr (by dsimp [i]; omega)
  have hall := checked_blocks ⟨b, hb⟩
  have hc := List.all_eq_true.mp hall i hi
  have heq : 4 + 100 * b + i = n := by dsimp [b, i]; omega
  change checkWitness (4 + 100 * b + i) = true at hc
  rw [heq] at hc
  obtain ⟨m, _, hm⟩ := List.any_eq_true.mp hc
  exact ⟨m, witness_of_check hm⟩

/-- Published least-prime bound for the relevant finite range
    (https://doi.org/10.1090/S0025-5718-2013-02787-1, Section 2.1 and Table 4). -/
def H1 : Prop :=
  ∀ n : ℕ, 4891 < n → n ≤ 1000000000000000000 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ 9781 ∧ p + q = 2 * (2 * n - 1)

/-- Ordinary binary Goldbach for the remaining totals with composite midpoint. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000000000000000 < n → ¬ (2 * n - 1).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * (2 * n - 1)

/-- At a prime midpoint, at least two unordered Goldbach partitions guarantee
    one with distinct primes. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000000000000000000 < n → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

private theorem nonempty_of_two_partitions (n : ℕ) (hn : 3 < n)
    (hcount : 2 ≤ ((Finset.Icc 2 (center n)).filter fun p =>
      p.Prime ∧ (2 * center n - p).Prime).card) :
    (distances n).Nonempty := by
  by_contra hnone
  have hsubset : ((Finset.Icc 2 (center n)).filter fun p =>
      p.Prime ∧ (2 * center n - p).Prime) ⊆ {center n} := by
    intro p hpmem
    obtain ⟨hpRange, hp, hq⟩ := Finset.mem_filter.mp hpmem
    have hle := (Finset.mem_Icc.mp hpRange).2
    apply Finset.mem_singleton.mpr
    by_contra hne
    exact hnone (nonempty_of_small_prime (B := p) hn (by omega)
      ⟨p, 2 * center n - p, hp, hq, le_rfl, by omega⟩)
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_singleton] at hle
  omega

theorem main : H1 → H2 → H3 → OMA.R_OeisA233864_conjecture_1_R2.H1 := by
  intro finite composite prime n hn
  change (distances n).Nonempty
  by_cases hsmall : n ≤ 4891
  · obtain ⟨m, hlo, hhi, hp, hq, _⟩ := witness_through_4891 n hn hsmall
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, hp, hq⟩⟩
  by_cases hfinite : n ≤ 1000000000000000000
  · have hcenter : 9781 < center n := by unfold center; omega
    exact nonempty_of_small_prime hn hcenter (finite n (by omega) hfinite)
  have hlarge : 1000000000000000000 < n := by omega
  by_cases hprime : (center n).Prime
  · exact nonempty_of_two_partitions n hn (prime n hlarge hprime)
  · exact nonempty_of_binary_goldbach_of_not_prime hn hprime (composite n hlarge hprime)

end OMA.R_OeisA233864_conjecture_1_R2_H1_R1
