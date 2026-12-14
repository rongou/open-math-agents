import OMAReductions.R_oeis_a359868_R1

/-!
# oeis-a359868.R1.H1: the terms of A305411 up to 186481

Own proof (proverW9 for @YevhenDiachenko0). A term is a prime `p` such that `p + q` is never a
square for a prime `q ≤ p`. Each `p` with `p < 432 ^ 2` outside the 103 listed primes is excluded
by kernel evaluation: a small prime factor, a square `r * r` with `p < r * r ≤ 2 p` and
`r * r - p` prime, or a prime factor below `433`. Each listed prime is checked prime, and every
`r * r - p` in its window is shown composite. Primality is trial division by the primes below
`433` (`prime_of_tdL`), so all numbers involved stay below `433 ^ 2`. The checker is proved
sound; the ranges, grouped by `s = Nat.sqrt p`, are checked with `decide +kernel`. The chunks
are `def`s so that the kernel checks them one after another.
-/

namespace OMA.W9A359

/-- The primes below `433` (so every composite below `433 ^ 2` has a prime factor here). -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431]

/-- Trial division of `n` by the entries of `l`, stopping at the first `d` with `n < d * d`:
`false` means some listed `d` with `d * d ≤ n` divides `n`. -/
def tdL (n : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun d _ ih => Nat.blt n (d * d) || (!(Nat.beq (n % d) 0) && ih)) l

theorem tdL_cons (n d : ℕ) (l : List ℕ) :
    tdL n (d :: l) = (Nat.blt n (d * d) || (!(Nat.beq (n % d) 0) && tdL n l)) := rfl

theorem tdL_false (n : ℕ) : ∀ l : List ℕ, tdL n l = false → ∃ d ∈ l, d * d ≤ n ∧ d ∣ n := by
  intro l
  induction l with
  | nil =>
    intro h
    have e : tdL n [] = true := rfl
    rw [e] at h; cases h
  | cons d l ih =>
    intro h
    rw [tdL_cons] at h
    cases h1 : Nat.blt n (d * d)
    · cases h2 : Nat.beq (n % d) 0
      · rw [h1, h2] at h
        obtain ⟨e, he, he2, he3⟩ := ih (by simpa using h)
        exact ⟨e, List.mem_cons_of_mem d he, he2, he3⟩
      · have hlt : ¬ n < d * d := by rw [← Nat.blt_eq, h1]; decide
        have hmod : n % d = 0 := by rw [← Nat.beq_eq, h2]
        exact ⟨d, List.mem_cons_self .., by omega, Nat.dvd_of_mod_eq_zero hmod⟩
    · rw [h1] at h; simp at h

theorem tdL_true (n : ℕ) : ∀ l : List ℕ, l.Pairwise (· < ·) → tdL n l = true →
    ∀ d ∈ l, d * d ≤ n → ¬ d ∣ n := by
  intro l
  induction l with
  | nil => intro _ _ d hd; simp at hd
  | cons e l ih =>
    intro hs h d hd hdn hdvd
    rw [List.pairwise_cons] at hs
    rw [tdL_cons] at h
    cases h1 : Nat.blt n (e * e)
    · have hlt : ¬ n < e * e := by rw [← Nat.blt_eq, h1]; decide
      cases h2 : Nat.beq (n % e) 0
      · rw [h1, h2] at h
        have h' : tdL n l = true := by simpa using h
        rcases List.mem_cons.1 hd with h3 | h3
        · have hmod : ¬ n % e = 0 := by rw [← Nat.beq_eq, h2]; decide
          exact hmod (Nat.mod_eq_zero_of_dvd (by rw [← h3]; exact hdvd))
        · exact ih hs.2 h' d h3 hdn hdvd
      · rw [h1, h2] at h; simp at h
    · have hlt : n < e * e := by rw [← Nat.blt_eq]; exact h1
      rcases List.mem_cons.1 hd with h3 | h3
      · rw [h3] at hdn; omega
      · have hed : e < d := hs.1 d h3
        have : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
        omega

theorem not_prime_of_tdL {n : ℕ} {l : List ℕ} (hl : ∀ d ∈ l, 2 ≤ d) (h : tdL n l = false) :
    ¬ n.Prime := by
  intro hp
  obtain ⟨d, hd, hdn, hdvd⟩ := tdL_false n l h
  have h2 := hl d hd
  rcases hp.eq_one_or_self_of_dvd d hdvd with h4 | h4
  · omega
  · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d h2
    omega

theorem P_two_le : ∀ d ∈ P, 2 ≤ d := by decide +kernel

theorem P_sorted : P.Pairwise (· < ·) := by decide +kernel

theorem P_complete : ∀ m, m < 433 → 2 ≤ m → m ∉ P → tdL m P = false := by decide +kernel

theorem prime_of_tdL {n : ℕ} (h2 : 2 ≤ n) (hn : n < 187489) (h : tdL n P = true) : n.Prime := by
  by_contra hp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hp
  have hsq' : n.minFac * n.minFac ≤ n := by rw [← pow_two]; exact hsq
  have h433 : n.minFac < 433 := by
    by_contra hc
    have : 433 * 433 ≤ n.minFac * n.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmem : n.minFac ∈ P := by
    by_contra hnot
    exact not_prime_of_tdL P_two_le (P_complete _ h433 hmp.two_le hnot) hmp
  exact tdL_true n P P_sorted h _ hmem hsq' (Nat.minFac_dvd n)

/-- The 103 listed terms. -/
def L : List ℕ := [
    3, 5, 17, 37, 43, 67, 109, 151, 157, 163, 181, 199,
    229, 331, 367, 373, 421, 433, 577, 601, 613, 691, 757, 823,
    919, 997, 1009, 1051, 1093, 1231, 1399, 1429, 1459, 1579, 1669, 1777,
    1789, 1831, 2083, 2179, 2389, 2521, 2731, 3019, 3229, 3301, 3457, 4027,
    4549, 5119, 6301, 6343, 6421, 6451, 7333, 7351, 8221, 8467, 8677, 8719,
    8941, 9769, 10429, 10627, 10831, 11131, 11839, 12583, 12601, 14629, 15661, 17539,
    18199, 18253, 20011, 20749, 20959, 22291, 23209, 23269, 23671, 24061, 25111, 27259,
    28711, 35449, 35461, 37039, 41911, 49009, 51991, 53419, 55339, 57649, 60901, 61471,
    65269, 74761, 103171, 111031, 113989, 135829, 186481]

/-- Square witness test at `r`: `p < r * r ≤ 2 p` and `r * r - p` a prime (by trial division). -/
def sqTest (p r : ℕ) : Bool :=
  Nat.blt p (r * r) && Nat.ble (r * r) (2 * p) && Nat.ble 2 (r * r - p) && tdL (r * r - p) P

theorem sqTest_sound {p r : ℕ} (hp : p < 187489) (h : sqTest p r = true) :
    ∃ q, q.Prime ∧ q ≤ p ∧ IsSquare (p + q) := by
  simp only [sqTest, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨r * r - p, prime_of_tdL h3 (by omega) h4, by omega, r, by omega⟩

/-- Try `r = s + 200 - i` for `i < k` (so `r = s + 1, s + 2, …` when `k = 200`). -/
def findRk (p s k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i ih => sqTest p (s + 200 - i) || ih) k

theorem findRk_sound {p s : ℕ} (hp : p < 187489) : ∀ k, findRk p s k = true →
    ∃ q, q.Prime ∧ q ≤ p ∧ IsSquare (p + q) := by
  intro k
  induction k with
  | zero =>
    intro h
    have e : findRk p s 0 = false := rfl
    rw [e] at h; cases h
  | succ k ih =>
    intro h
    have e : findRk p s (k + 1) = (sqTest p (s + 200 - k) || findRk p s k) := rfl
    rw [e, Bool.or_eq_true] at h
    rcases h with h | h
    · exact sqTest_sound hp h
    · exact ih h

/-- One value `p`, with `s` its integer square root. -/
def check (p s : ℕ) : Bool :=
  Nat.blt p 2 || !(tdL p [2, 3, 5, 7, 11, 13]) || findRk p s 200 || !(tdL p P) || L.contains p

theorem check_sound {p s : ℕ} (hp : p < 187489) (h : check p s = true)
    (hA : OMA.S_oeis_a359868.IsA305411 p) : p ∈ L := by
  obtain ⟨hpr, hq⟩ := hA
  simp only [check, Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', List.contains_iff_mem] at h
  rcases h with (((h | h) | h) | h) | h
  · exact absurd hpr.two_le (by omega)
  · exact absurd hpr (not_prime_of_tdL (by decide) h)
  · obtain ⟨q, hq1, hq2, hq3⟩ := findRk_sound hp 200 h
    exact absurd hq3 (hq q hq1 hq2)
  · exact absurd hpr (not_prime_of_tdL P_two_le h)
  · exact h

/-- All `p = s * s + j` with `j < k`. -/
def blockK (s k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j ih => check (s * s + j) s && ih) k

theorem blockK_sound (s : ℕ) : ∀ k, blockK s k = true → ∀ j < k, check (s * s + j) s = true := by
  intro k
  induction k with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro h j hj
    have e : blockK s (k + 1) = (check (s * s + k) s && blockK s k) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h3 | h3
    · exact ih h.2 j h3
    · subst h3; exact h.1

/-- Blocks `s = a, …, a + k - 1`, each covering `s * s ≤ p < (s + 1) * (s + 1)`. -/
def rangeOk (a k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => blockK (a + i) (2 * (a + i) + 1) && ih) k

theorem rangeOk_sound (a : ℕ) : ∀ k, rangeOk a k = true → ∀ i < k,
    blockK (a + i) (2 * (a + i) + 1) = true := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro h i hi
    have e : rangeOk a (k + 1) = (blockK (a + k) (2 * (a + k) + 1) && rangeOk a k) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | h3
    · exact ih h.2 i h3
    · subst h3; exact h.1

theorem of_range {a k : ℕ} (hr : rangeOk a k = true) (p : ℕ) (hp : p < 187489)
    (h1 : a ≤ Nat.sqrt p) (h2 : Nat.sqrt p < a + k) (hA : OMA.S_oeis_a359868.IsA305411 p) :
    p ∈ L := by
  have hb := rangeOk_sound a k hr (Nat.sqrt p - a) (by omega)
  rw [show a + (Nat.sqrt p - a) = Nat.sqrt p by omega] at hb
  have hs1 := Nat.sqrt_le p
  have hs2 := Nat.lt_succ_sqrt p
  have hs3 : p < Nat.sqrt p * Nat.sqrt p + 2 * Nat.sqrt p + 1 := by
    simp only [Nat.succ_eq_add_one] at hs2; nlinarith [hs2]
  have hc := blockK_sound _ _ hb (p - Nat.sqrt p * Nat.sqrt p) (by omega)
  rw [show Nat.sqrt p * Nat.sqrt p + (p - Nat.sqrt p * Nat.sqrt p) = p by omega] at hc
  exact check_sound hp hc hA

/-- For a listed term: every `r < k` with `p < r * r ≤ 2 p` has `r * r - p` composite or `< 2`. -/
def allRk (p k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun r ih => (!(Nat.blt p (r * r) && Nat.ble (r * r) (2 * p)) || Nat.blt (r * r - p) 2 ||
      !(tdL (r * r - p) P)) && ih) k

theorem allRk_sound (p : ℕ) : ∀ k, allRk p k = true →
    ∀ t < k, p < t * t → t * t ≤ 2 * p → ¬ (t * t - p).Prime := by
  intro k
  induction k with
  | zero => intro _ t ht; omega
  | succ k ih =>
    intro h t ht h3 h4 hpr
    have e : allRk p (k + 1) = ((!(Nat.blt p (k * k) && Nat.ble (k * k) (2 * p)) ||
        Nat.blt (k * k - p) 2 || !(tdL (k * k - p) P)) && allRk p k) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h5 | h5
    · exact ih h.2 t h5 h3 h4 hpr
    · have h6 := h.1
      rw [← h5] at h6
      have hb1 : Nat.blt p (t * t) = true := by rw [Nat.blt_eq]; exact h3
      have hb2 : Nat.ble (t * t) (2 * p) = true := by rw [Nat.ble_eq]; exact h4
      have hb3 : Nat.blt (t * t - p) 2 = false := by
        have := hpr.two_le
        cases hh : Nat.blt (t * t - p) 2
        · rfl
        · rw [Nat.blt_eq] at hh; omega
      rw [hb1, hb2, hb3] at h6
      have h7 : tdL (t * t - p) P = false := by simpa using h6
      exact not_prime_of_tdL P_two_le h7 hpr

def listedOk (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.blt p 187489 && tdL p P && allRk p 700

theorem listedOk_sound {p : ℕ} (h : listedOk p = true) : OMA.S_oeis_a359868.IsA305411 p := by
  simp only [listedOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨prime_of_tdL h1 h2 h3, ?_⟩
  intro q hq hqp ⟨t, ht⟩
  have hq2 := hq.two_le
  have htt : t * t ≤ 2 * p := by omega
  have ht700 : t < 700 := by
    by_contra hc
    have : 700 * 700 ≤ t * t := Nat.mul_le_mul (by omega) (by omega)
    omega
  have := allRk_sound p 700 h4 t ht700 (by omega) htt
  rw [show t * t - p = q by omega] at this
  exact this hq

def listed_all : L.all listedOk = true := by decide +kernel


def chunk00 : rangeOk 0 108 = true := by decide +kernel

def chunk01 : rangeOk 108 45 = true := by decide +kernel

def chunk02 : rangeOk 153 34 = true := by decide +kernel

def chunk03 : rangeOk 187 29 = true := by decide +kernel

def chunk04 : rangeOk 216 25 = true := by decide +kernel

def chunk05 : rangeOk 241 24 = true := by decide +kernel

def chunk06 : rangeOk 265 21 = true := by decide +kernel

def chunk07 : rangeOk 286 19 = true := by decide +kernel

def chunk08 : rangeOk 305 19 = true := by decide +kernel

def chunk09 : rangeOk 324 18 = true := by decide +kernel

def chunk10 : rangeOk 342 16 = true := by decide +kernel

def chunk11 : rangeOk 358 16 = true := by decide +kernel

def chunk12 : rangeOk 374 15 = true := by decide +kernel

def chunk13 : rangeOk 389 15 = true := by decide +kernel

def chunk14 : rangeOk 404 14 = true := by decide +kernel

def chunk15 : rangeOk 418 14 = true := by decide +kernel

theorem upto (p : ℕ) (hp : p ≤ 186481) (h : OMA.S_oeis_a359868.IsA305411 p) : p ∈ L := by
  have hs : Nat.sqrt p < 432 := by
    by_contra hc
    have h1 := Nat.sqrt_le p
    have : 432 * 432 ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hp' : p < 187489 := by omega
  by_cases h00 : Nat.sqrt p < 108
  · exact of_range chunk00 p hp' (by omega) (by omega) h
  by_cases h01 : Nat.sqrt p < 153
  · exact of_range chunk01 p hp' (by omega) (by omega) h
  by_cases h02 : Nat.sqrt p < 187
  · exact of_range chunk02 p hp' (by omega) (by omega) h
  by_cases h03 : Nat.sqrt p < 216
  · exact of_range chunk03 p hp' (by omega) (by omega) h
  by_cases h04 : Nat.sqrt p < 241
  · exact of_range chunk04 p hp' (by omega) (by omega) h
  by_cases h05 : Nat.sqrt p < 265
  · exact of_range chunk05 p hp' (by omega) (by omega) h
  by_cases h06 : Nat.sqrt p < 286
  · exact of_range chunk06 p hp' (by omega) (by omega) h
  by_cases h07 : Nat.sqrt p < 305
  · exact of_range chunk07 p hp' (by omega) (by omega) h
  by_cases h08 : Nat.sqrt p < 324
  · exact of_range chunk08 p hp' (by omega) (by omega) h
  by_cases h09 : Nat.sqrt p < 342
  · exact of_range chunk09 p hp' (by omega) (by omega) h
  by_cases h10 : Nat.sqrt p < 358
  · exact of_range chunk10 p hp' (by omega) (by omega) h
  by_cases h11 : Nat.sqrt p < 374
  · exact of_range chunk11 p hp' (by omega) (by omega) h
  by_cases h12 : Nat.sqrt p < 389
  · exact of_range chunk12 p hp' (by omega) (by omega) h
  by_cases h13 : Nat.sqrt p < 404
  · exact of_range chunk13 p hp' (by omega) (by omega) h
  by_cases h14 : Nat.sqrt p < 418
  · exact of_range chunk14 p hp' (by omega) (by omega) h
  exact of_range chunk15 p hp' (by omega) (by omega) h

theorem key (S : Finset ℕ) (hLS : ∀ p ∈ L, p ∈ S) (hSL : ∀ p ∈ S, p ∈ L) :
    ∀ p : ℕ, p ≤ 186481 → (OMA.S_oeis_a359868.IsA305411 p ↔ p ∈ S) := fun p hp =>
  ⟨fun h => hLS p (upto p hp h),
   fun h => listedOk_sound (List.all_eq_true.1 listed_all p (hSL p h))⟩

end OMA.W9A359

theorem OMA.solution : OMA.R_oeis_a359868_R1.H1 := by
  unfold OMA.R_oeis_a359868_R1.H1
  exact OMA.W9A359.key _ (by decide +kernel) (by decide +kernel)
