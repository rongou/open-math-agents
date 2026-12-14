import OMAReductions.R_oeis_a066818_R1
import Mathlib

/-! Finite range of A066818: for 1 <= n <= 2000 some n + (sum of the first k Sophie Germain
primes), k >= 1, is prime.

The first 51 Sophie Germain primes are identified via `Nat.nth_count`, using a trial-division
primality test proved equivalent to `Nat.Prime`; then for each n a suitable k <= 51 is found
and the primality of the resulting number (at most 32009) is checked by trial division. -/

namespace A066818

/-- Trial division by `d, d+1, ...` while `d * d ≤ n`, with fuel `f`. -/
def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else go n (d + 1) f

def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && go n 2 n

lemma go_sound (n : ℕ) : ∀ f d, n < (d + f) * (d + f) → go n d f = true →
    ∀ m, d ≤ m → m * m ≤ n → n % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro d hf _ m hm hmm
    simp at hf
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hf hg m hm hmm
    simp only [go] at hg
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rw [if_neg h1] at hg
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at hg
        exact absurd hg (by simp)
      · rw [if_neg h2] at hg
        rcases Nat.eq_or_lt_of_le hm with h | h
        · subst h; exact h2
        · exact ih (d + 1) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hf) hg m h hmm

lemma go_complete (n : ℕ) (hn : n.Prime) : ∀ f d, 2 ≤ d → go n d f = true := by
  intro f
  induction f with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [go]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
    · rw [if_neg h1]
      have h2 : n % d ≠ 0 := by
        intro h
        have hdv : d ∣ n := Nat.dvd_of_mod_eq_zero h
        rcases hn.eq_one_or_self_of_dvd d hdv with h3 | h3
        · omega
        · rw [h3] at h1 hd
          have : n * 2 ≤ n * n := Nat.mul_le_mul_left n hd
          omega
      rw [if_neg h2]
      exact ih (d + 1) (by omega)

lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, hg⟩ := h
    have hs := go_sound n n 2 (by nlinarith) hg
    by_contra hp
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have := hs n.minFac hmp.two_le (by rw [← pow_two]; exact hsq)
    exact this (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, go_complete n h n 2 le_rfl⟩

abbrev P : ℕ → Prop := fun p => p.Prime ∧ (2 * p + 1).Prime

instance decP : DecidablePred P := fun q =>
  decidable_of_iff ((isPrimeB q && isPrimeB (2 * q + 1)) = true)
    (by rw [Bool.and_eq_true, isPrimeB_iff, isPrimeB_iff])


def L : List ℕ := [2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511]
def PS : List ℕ := [0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946]

lemma cnt_0 : ∀ i < 5, (isPrimeB (L.getD (0 + i) 0) && isPrimeB (2 * L.getD (0 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (0 + i) 0) = 0 + i := by decide +kernel

lemma cnt_5 : ∀ i < 5, (isPrimeB (L.getD (5 + i) 0) && isPrimeB (2 * L.getD (5 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (5 + i) 0) = 5 + i := by decide +kernel

lemma cnt_10 : ∀ i < 5, (isPrimeB (L.getD (10 + i) 0) && isPrimeB (2 * L.getD (10 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (10 + i) 0) = 10 + i := by decide +kernel

lemma cnt_15 : ∀ i < 5, (isPrimeB (L.getD (15 + i) 0) && isPrimeB (2 * L.getD (15 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (15 + i) 0) = 15 + i := by decide +kernel

lemma cnt_20 : ∀ i < 5, (isPrimeB (L.getD (20 + i) 0) && isPrimeB (2 * L.getD (20 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (20 + i) 0) = 20 + i := by decide +kernel

lemma cnt_25 : ∀ i < 5, (isPrimeB (L.getD (25 + i) 0) && isPrimeB (2 * L.getD (25 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (25 + i) 0) = 25 + i := by decide +kernel

lemma cnt_30 : ∀ i < 5, (isPrimeB (L.getD (30 + i) 0) && isPrimeB (2 * L.getD (30 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (30 + i) 0) = 30 + i := by decide +kernel

lemma cnt_35 : ∀ i < 5, (isPrimeB (L.getD (35 + i) 0) && isPrimeB (2 * L.getD (35 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (35 + i) 0) = 35 + i := by decide +kernel

lemma cnt_40 : ∀ i < 5, (isPrimeB (L.getD (40 + i) 0) && isPrimeB (2 * L.getD (40 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (40 + i) 0) = 40 + i := by decide +kernel

lemma cnt_45 : ∀ i < 5, (isPrimeB (L.getD (45 + i) 0) && isPrimeB (2 * L.getD (45 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (45 + i) 0) = 45 + i := by decide +kernel

lemma cnt_50 : ∀ i < 1, (isPrimeB (L.getD (50 + i) 0) && isPrimeB (2 * L.getD (50 + i) 0 + 1)) = true ∧
    @Nat.count P decP (L.getD (50 + i) 0) = 50 + i := by decide +kernel


lemma cnt_all (i : ℕ) (hi : i < 51) : (isPrimeB (L.getD i 0) && isPrimeB (2 * L.getD i 0 + 1)) = true ∧
    @Nat.count P decP (L.getD i 0) = i := by
  by_cases h0 : i < 5
  · have := cnt_0 (i - 0) (by omega); rw [show 0 + (i - 0) = i by omega] at this; exact this
  by_cases h5 : i < 10
  · have := cnt_5 (i - 5) (by omega); rw [show 5 + (i - 5) = i by omega] at this; exact this
  by_cases h10 : i < 15
  · have := cnt_10 (i - 10) (by omega); rw [show 10 + (i - 10) = i by omega] at this; exact this
  by_cases h15 : i < 20
  · have := cnt_15 (i - 15) (by omega); rw [show 15 + (i - 15) = i by omega] at this; exact this
  by_cases h20 : i < 25
  · have := cnt_20 (i - 20) (by omega); rw [show 20 + (i - 20) = i by omega] at this; exact this
  by_cases h25 : i < 30
  · have := cnt_25 (i - 25) (by omega); rw [show 25 + (i - 25) = i by omega] at this; exact this
  by_cases h30 : i < 35
  · have := cnt_30 (i - 30) (by omega); rw [show 30 + (i - 30) = i by omega] at this; exact this
  by_cases h35 : i < 40
  · have := cnt_35 (i - 35) (by omega); rw [show 35 + (i - 35) = i by omega] at this; exact this
  by_cases h40 : i < 45
  · have := cnt_40 (i - 40) (by omega); rw [show 40 + (i - 40) = i by omega] at this; exact this
  by_cases h45 : i < 50
  · have := cnt_45 (i - 45) (by omega); rw [show 45 + (i - 45) = i by omega] at this; exact this
  by_cases h50 : i < 51
  · have := cnt_50 (i - 50) (by omega); rw [show 50 + (i - 50) = i by omega] at this; exact this
  omega

lemma sg_eq (i : ℕ) (hi : i < 51) : OMA.S_oeis_a066818.sg i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := cnt_all i hi
  have hP : P (L.getD i 0) := by
    simp only [Bool.and_eq_true, isPrimeB_iff] at h1
    exact h1
  have := @Nat.nth_count P decP _ hP
  rw [h2] at this
  exact this

lemma ps_step : ∀ k < 51, PS.getD (k + 1) 0 = PS.getD k 0 + L.getD k 0 := by decide +kernel

lemma sum_eq : ∀ k ≤ 51, ∑ i ∈ Finset.range k, OMA.S_oeis_a066818.sg i = PS.getD k 0 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ, ih (by omega), sg_eq k (by omega), ps_step k (by omega)]

lemma chk_1 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_101 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (101 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_201 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (201 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_301 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (301 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_401 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (401 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_501 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (501 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_601 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (601 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_701 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (701 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_801 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (801 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_901 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (901 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1001 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1001 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1101 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1101 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1201 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1201 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1301 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1301 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1401 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1401 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1501 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1501 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1601 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1601 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1701 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1701 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1801 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1801 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk_1901 : ∀ m < 100, ∃ k < 52, 0 < k ∧ isPrimeB (1901 + m + PS.getD k 0) = true := by
  decide +kernel

lemma chk (n : ℕ) (h0 : 0 < n) (h1 : n ≤ 2000) :
    ∃ k < 52, 0 < k ∧ isPrimeB (n + PS.getD k 0) = true := by
  by_cases h1 : n < 101
  · have := chk_1 (n - 1) (by omega); rw [show 1 + (n - 1) = n by omega] at this; exact this
  by_cases h101 : n < 201
  · have := chk_101 (n - 101) (by omega); rw [show 101 + (n - 101) = n by omega] at this; exact this
  by_cases h201 : n < 301
  · have := chk_201 (n - 201) (by omega); rw [show 201 + (n - 201) = n by omega] at this; exact this
  by_cases h301 : n < 401
  · have := chk_301 (n - 301) (by omega); rw [show 301 + (n - 301) = n by omega] at this; exact this
  by_cases h401 : n < 501
  · have := chk_401 (n - 401) (by omega); rw [show 401 + (n - 401) = n by omega] at this; exact this
  by_cases h501 : n < 601
  · have := chk_501 (n - 501) (by omega); rw [show 501 + (n - 501) = n by omega] at this; exact this
  by_cases h601 : n < 701
  · have := chk_601 (n - 601) (by omega); rw [show 601 + (n - 601) = n by omega] at this; exact this
  by_cases h701 : n < 801
  · have := chk_701 (n - 701) (by omega); rw [show 701 + (n - 701) = n by omega] at this; exact this
  by_cases h801 : n < 901
  · have := chk_801 (n - 801) (by omega); rw [show 801 + (n - 801) = n by omega] at this; exact this
  by_cases h901 : n < 1001
  · have := chk_901 (n - 901) (by omega); rw [show 901 + (n - 901) = n by omega] at this; exact this
  by_cases h1001 : n < 1101
  · have := chk_1001 (n - 1001) (by omega); rw [show 1001 + (n - 1001) = n by omega] at this; exact this
  by_cases h1101 : n < 1201
  · have := chk_1101 (n - 1101) (by omega); rw [show 1101 + (n - 1101) = n by omega] at this; exact this
  by_cases h1201 : n < 1301
  · have := chk_1201 (n - 1201) (by omega); rw [show 1201 + (n - 1201) = n by omega] at this; exact this
  by_cases h1301 : n < 1401
  · have := chk_1301 (n - 1301) (by omega); rw [show 1301 + (n - 1301) = n by omega] at this; exact this
  by_cases h1401 : n < 1501
  · have := chk_1401 (n - 1401) (by omega); rw [show 1401 + (n - 1401) = n by omega] at this; exact this
  by_cases h1501 : n < 1601
  · have := chk_1501 (n - 1501) (by omega); rw [show 1501 + (n - 1501) = n by omega] at this; exact this
  by_cases h1601 : n < 1701
  · have := chk_1601 (n - 1601) (by omega); rw [show 1601 + (n - 1601) = n by omega] at this; exact this
  by_cases h1701 : n < 1801
  · have := chk_1701 (n - 1701) (by omega); rw [show 1701 + (n - 1701) = n by omega] at this; exact this
  by_cases h1801 : n < 1901
  · have := chk_1801 (n - 1801) (by omega); rw [show 1801 + (n - 1801) = n by omega] at this; exact this
  by_cases h1901 : n < 2001
  · have := chk_1901 (n - 1901) (by omega); rw [show 1901 + (n - 1901) = n by omega] at this; exact this
  omega

end A066818

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := by
  intro n h0 h1
  obtain ⟨k, hk, hk0, hp⟩ := A066818.chk n h0 h1
  refine ⟨k, hk0, ?_⟩
  rw [A066818.sum_eq k (by omega)]
  exact (A066818.isPrimeB_iff _).mp hp
