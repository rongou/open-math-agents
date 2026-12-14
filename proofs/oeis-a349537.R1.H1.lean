import OMAReductions.R_oeis_a349537_R1
import Mathlib

-- Certificate: a(n) for 3 <= n <= 128 takes 17 prime values (max 1777).
-- Admissibility of each value is checked with a bitmask of residues (linear in n);
-- every smaller modulus t has an explicit collision pair (i, j) with j at most the
-- first n of the block (kernel-checked in chunks of at most 50 rows).
namespace OMAW_A349537
open OMA.S_oeis_a349537

def f (k : ℕ) : ℕ := 33 * k ^ 2 * (k ^ 3 + 1)

def mk (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mk v k ||| 2 ^ (f (k + 1) % v)

def chk (v : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, acc, c + 1 => if Nat.testBit acc (f k % v) = true then false
      else chk v (k + 1) (acc ||| 2 ^ (f k % v)) c

def wit (s t : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | w :: r => if 1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ s ∧ f w.1 % t = f w.2 % t then
      wit s (t + 1) r else false

theorem mk_bit (v : ℕ) : ∀ k i, 1 ≤ i → i ≤ k → Nat.testBit (mk v k) (f i % v) = true := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    exact absurd hk (by omega)
  | succ k ih =>
    intro i hi hk
    have e : mk v (k + 1) = mk v k ||| 2 ^ (f (k + 1) % v) := rfl
    rw [e, Nat.testBit_or]
    by_cases hik : i = k + 1
    · rw [hik, Nat.testBit_two_pow_self, Bool.or_true]
    · rw [ih i hi (by omega), Bool.true_or]

theorem chk_sound (v : ℕ) : ∀ c k acc, chk v k acc c = true →
    (∀ i, 1 ≤ i → i < k → Nat.testBit acc (f i % v) = true) →
    ∀ j, k ≤ j → j < k + c → ∀ i, 1 ≤ i → i < j → f i % v ≠ f j % v := by
  intro c
  induction c with
  | zero =>
    intro k acc _ _ j h1 h2
    exact absurd h2 (by omega)
  | succ c ih =>
    intro k acc h hacc j h1 h2 i hi hij
    have h' : (if Nat.testBit acc (f k % v) = true then false
        else chk v (k + 1) (acc ||| 2 ^ (f k % v)) c) = true := h
    by_cases hc : Nat.testBit acc (f k % v) = true
    · rw [if_pos hc] at h'
      exact absurd h' (by decide)
    · rw [if_neg hc] at h'
      by_cases hjk : j = k
      · rw [hjk]
        intro heq
        have hb : Nat.testBit acc (f i % v) = true := hacc i hi (by omega)
        rw [heq] at hb
        exact hc hb
      · have hacc' : ∀ i', 1 ≤ i' → i' < k + 1 →
            Nat.testBit (acc ||| 2 ^ (f k % v)) (f i' % v) = true := by
          intro i' hi' hik'
          rw [Nat.testBit_or]
          by_cases hk : i' = k
          · rw [hk, Nat.testBit_two_pow_self, Bool.or_true]
          · rw [hacc i' hi' (by omega), Bool.true_or]
        exact ih (k + 1) (acc ||| 2 ^ (f k % v)) h' hacc' j (by omega) (by omega) i hi hij

theorem wit_sound (s : ℕ) : ∀ (L : List (ℕ × ℕ)) (t c : ℕ), L.length = c → wit s t L = true →
    ∀ u, t ≤ u → u < t + c →
      ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ s ∧ f i % u = f j % u := by
  intro L
  induction L with
  | nil =>
    intro t c hl _ u h1 h2
    have h0 : ([] : List (ℕ × ℕ)).length = 0 := rfl
    exact absurd h2 (by omega)
  | cons w r ih =>
    intro t c hl h u h1 h2
    have hl' : (w :: r).length = r.length + 1 := rfl
    have h' : (if 1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ s ∧ f w.1 % t = f w.2 % t then
        wit s (t + 1) r else false) = true := h
    by_cases hc : 1 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ s ∧ f w.1 % t = f w.2 % t
    · rw [if_pos hc] at h'
      by_cases hs : u = t
      · rw [hs]
        exact ⟨w.1, w.2, hc⟩
      · exact ih (t + 1) r.length rfl h' u (by omega) (by omega)
    · rw [if_neg hc] at h'
      exact absurd h' (by decide)

theorem pmono (s s' t : ℕ) (hs : s ≤ s')
    (h : ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ s ∧ f i % t = f j % t) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ s' ∧ f i % t = f j % t := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  exact ⟨i, j, h1, h2, by omega, h4⟩

theorem adm_of (v e : ℕ) (hv : 0 < v)
    (h : ∀ j, 1 ≤ j → j ≤ e → ∀ i, 1 ≤ i → i < j → f i % v ≠ f j % v) :
    IsAdmissible e v := by
  unfold IsAdmissible
  refine ⟨hv, ?_⟩
  intro i j hi hij hj hmod
  have hm : f i % v = f j % v := hmod
  exact h j (by omega) hj i hi hij hm

def W1 : List (ℕ × ℕ) :=
  [(1, 2), (1, 2), (1, 2), (2, 3), (1, 3), (1, 2)]

def W2 : List (ℕ × ℕ) :=
  [(3, 5), (2, 3), (2, 3), (1, 3), (1, 2), (2, 3)]

def W3 : List (ℕ × ℕ) :=
  [(4, 10), (3, 5), (1, 3), (2, 6), (1, 2), (2, 3), (6, 7), (3, 6), (3, 5), (1, 2), (3, 5), (2, 3), (1, 3), (4, 10), (2, 3), (3, 6), (2, 7), (1, 3)]

def W4 : List (ℕ × ℕ) :=
  [(8, 11), (2, 6), (1, 2), (1, 2), (3, 6), (2, 3), (5, 6), (6, 7), (4, 10), (3, 6)]

def W5 : List (ℕ × ℕ) :=
  [(1, 13), (3, 5), (4, 11), (2, 3), (3, 6), (3, 5), (3, 12), (2, 6), (1, 8), (1, 3), (1, 2), (4, 10), (1, 7), (2, 3), (1, 3), (3, 6), (6, 7), (2, 7), (2, 10), (3, 6)]

def W6 : List (ℕ × ℕ) :=
  [(12, 20), (8, 11), (3, 5), (6, 10), (4, 10), (1, 2), (1, 8), (6, 7), (3, 5), (3, 6), (1, 6), (2, 3)]

def W7 : List (ℕ × ℕ) :=
  [(12, 21), (5, 6), (1, 3), (6, 7), (3, 5), (4, 10), (8, 12), (6, 11), (2, 3), (1, 13), (1, 10), (3, 6), (9, 10), (4, 11), (2, 7), (2, 3), (5, 7), (3, 6), (10, 12), (8, 11), (8, 11), (3, 12), (8, 18), (2, 6), (5, 8), (1, 8), (2, 3), (10, 15)]

def W8 : List (ℕ × ℕ) :=
  [(17, 22), (1, 2), (6, 10), (4, 12), (3, 6), (1, 7), (11, 20), (2, 3), (7, 11), (1, 3), (5, 6), (6, 10), (9, 13), (6, 7), (8, 11), (2, 7), (4, 10), (2, 10), (6, 7), (3, 6), (1, 6), (12, 20), (1, 13), (8, 11), (1, 3), (3, 5), (4, 10), (6, 10), (4, 11), (4, 10), (2, 19), (2, 3), (6, 7), (1, 8), (3, 6), (10, 14)]

def W9 : List (ℕ × ℕ) :=
  [(18, 30), (3, 5), (6, 8), (3, 6), (3, 12), (1, 6), (4, 10), (2, 6), (2, 7), (12, 21), (1, 8), (12, 14), (3, 11), (1, 3), (1, 13), (1, 9), (5, 8), (3, 5), (8, 11), (4, 10), (4, 9), (8, 12), (1, 7), (10, 14), (3, 5), (2, 3), (16, 17), (1, 13), (1, 3), (1, 10), (11, 19), (3, 6), (12, 17), (9, 10), (8, 12), (4, 11), (1, 4), (2, 7), (5, 10), (2, 6), (2, 10), (5, 7), (18, 25), (3, 6), (3, 8), (10, 12), (12, 20), (10, 14), (4, 9), (8, 11)]

def W10 : List (ℕ × ℕ) :=
  [(1, 2), (3, 12), (3, 5), (8, 18), (3, 17), (6, 10), (2, 18), (5, 8), (4, 10), (4, 11), (3, 4), (2, 3), (9, 12), (8, 16), (1, 8), (17, 22), (6, 12), (6, 7), (1, 13), (6, 10), (3, 5), (4, 12), (6, 7), (3, 6), (4, 5), (2, 10), (1, 6), (11, 20), (9, 15), (2, 3), (12, 14), (7, 11), (12, 21), (3, 6), (10, 26), (5, 6), (11, 26), (6, 10), (5, 15), (9, 13), (1, 11), (6, 7), (1, 29), (8, 11), (3, 5), (3, 18)]

def W11 : List (ℕ × ℕ) :=
  [(17, 36), (4, 10), (10, 24), (2, 10), (8, 12), (6, 7), (10, 24), (6, 11), (9, 10), (1, 6), (2, 6), (12, 20), (1, 8), (1, 13), (4, 23), (19, 22), (1, 10), (1, 3), (2, 4), (3, 6), (3, 5), (4, 10), (9, 10), (12, 20), (18, 26), (4, 11), (5, 6), (4, 10), (6, 12), (2, 19), (6, 14), (2, 3), (9, 19), (6, 7), (5, 7), (8, 10), (19, 21), (3, 6), (11, 12), (10, 14), (10, 12), (18, 30), (1, 3), (8, 11), (5, 10), (6, 8), (8, 11), (3, 6), (21, 33), (3, 12)]

def W12 : List (ℕ × ℕ) :=
  [(5, 14), (6, 11), (8, 18), (4, 10), (10, 19), (2, 6), (7, 24), (2, 7), (5, 8), (22, 23), (20, 27), (1, 8), (21, 23), (11, 27), (2, 3), (3, 11), (8, 34), (10, 15), (4, 11), (1, 13), (17, 22), (8, 12), (15, 25), (5, 8), (25, 34), (3, 6), (6, 10), (8, 11), (5, 9), (4, 12), (9, 14), (4, 9), (3, 6), (8, 12), (13, 18), (1, 7), (2, 7), (8, 16), (11, 20), (3, 5), (6, 7), (2, 3), (10, 25), (16, 17), (7, 11), (10, 19), (3, 12), (1, 3), (7, 11), (4, 16)]

def W13 : List (ℕ × ℕ) :=
  [(5, 6), (11, 19), (1, 8), (6, 10), (1, 15), (12, 17), (9, 13), (10, 14), (8, 11), (8, 12), (11, 18), (14, 19), (8, 11), (1, 4), (10, 11), (2, 7)]

def W14 : List (ℕ × ℕ) :=
  [(22, 55), (5, 10), (4, 13), (2, 6), (17, 30), (2, 10), (1, 6), (3, 15), (6, 7), (18, 25), (1, 23), (3, 6), (5, 24), (3, 8), (1, 6), (10, 12), (4, 25), (12, 20), (11, 23), (10, 14), (1, 13), (4, 9), (12, 19), (8, 11), (2, 11), (1, 2), (1, 3), (23, 28), (25, 36), (3, 5), (25, 30), (8, 18), (4, 10), (3, 17), (17, 19), (6, 10), (3, 6), (2, 18), (9, 15), (3, 14), (1, 9), (4, 10), (10, 14), (8, 15), (2, 19), (3, 4), (18, 28), (2, 3), (5, 19), (9, 12)]

def W15 : List (ℕ × ℕ) :=
  [(6, 7), (8, 16), (3, 27), (1, 8), (10, 23), (19, 23), (3, 6), (6, 12), (5, 6), (10, 14), (10, 12), (1, 13), (18, 30), (6, 10), (3, 17), (3, 5), (14, 24), (4, 12), (6, 8), (6, 7), (4, 18), (3, 6), (6, 22), (4, 5), (3, 12), (2, 10), (5, 25), (1, 6), (12, 20), (11, 20), (4, 10), (9, 15), (4, 15), (2, 6), (33, 38), (12, 14), (2, 7), (7, 11), (18, 27), (12, 21), (16, 19), (3, 6), (2, 9), (10, 26), (21, 23), (12, 14), (5, 19), (11, 26), (3, 11), (6, 10)]

def W16 : List (ℕ × ℕ) :=
  [(18, 25), (5, 15), (1, 13), (9, 13), (1, 13), (1, 11), (12, 17), (1, 9), (10, 16), (1, 29), (5, 8), (8, 11), (2, 12), (3, 5), (12, 30), (16, 20), (8, 11), (17, 36), (2, 14), (4, 10), (1, 8), (10, 24), (4, 9), (2, 10), (4, 11), (8, 12), (11, 23), (6, 7), (1, 7), (10, 24), (13, 18), (10, 14), (3, 16), (9, 10), (3, 5), (10, 11), (13, 23), (2, 6), (8, 9), (12, 20), (16, 17), (1, 8), (7, 24), (1, 13), (8, 22), (4, 23), (3, 6), (6, 26), (10, 13), (1, 10)]

def W17 : List (ℕ × ℕ) :=
  [(20, 40), (10, 15), (11, 19), (2, 4), (1, 25), (3, 6), (17, 22), (3, 5), (12, 17), (4, 10), (2, 17), (9, 10), (12, 21), (8, 24), (8, 12), (18, 26), (10, 20), (4, 11), (3, 12), (5, 6), (1, 4), (10, 30), (23, 28), (6, 12), (1, 24), (2, 19), (5, 10), (6, 14), (14, 27), (2, 6), (4, 27), (9, 19), (3, 17), (6, 7), (23, 30), (5, 7), (17, 32), (7, 36), (18, 25), (19, 21), (1, 8), (3, 6), (2, 15), (11, 12), (3, 8), (10, 14), (3, 16), (10, 12)]

def W18 : List (ℕ × ℕ) :=
  [(12, 65), (18, 30), (12, 20), (1, 3), (7, 25), (10, 14), (12, 19), (5, 10), (4, 9), (6, 8), (15, 28), (8, 11), (13, 17), (10, 14), (1, 2), (21, 33), (23, 32), (3, 12), (15, 20), (5, 14), (3, 6), (6, 11), (20, 23), (8, 18), (28, 32), (4, 10), (3, 17), (10, 19), (15, 24), (2, 14), (18, 29), (7, 24), (2, 18), (2, 7), (3, 20), (5, 8), (1, 7), (11, 26), (4, 10), (20, 27), (23, 38), (4, 11), (6, 26), (21, 23), (3, 4), (11, 27), (3, 7), (2, 3), (10, 14), (3, 11)]

def W19 : List (ℕ × ℕ) :=
  [(9, 12), (8, 34), (25, 40), (8, 16), (12, 23), (4, 11), (2, 9), (1, 13), (1, 6), (17, 22), (4, 42), (6, 26), (6, 12), (15, 25), (12, 38), (2, 18), (49, 53), (25, 34), (1, 13), (3, 6), (18, 20), (6, 10), (6, 24), (8, 11), (3, 5), (5, 9), (5, 7), (4, 12), (45, 49), (9, 14), (6, 7), (24, 32), (5, 42), (3, 6), (17, 40), (8, 12), (4, 5), (13, 18), (4, 10), (2, 10), (10, 13), (2, 7), (6, 11), (4, 20), (22, 26), (11, 20), (24, 35), (10, 14), (9, 15), (6, 7)]

def W20 : List (ℕ × ℕ) :=
  [(26, 59), (2, 3), (2, 10), (10, 25), (12, 14), (26, 34), (32, 44), (7, 11), (10, 34), (22, 26), (12, 21), (3, 12), (4, 7), (3, 6), (20, 29), (7, 11), (10, 26), (4, 16), (5, 24), (5, 6), (15, 24), (11, 19), (11, 26), (1, 8), (12, 20), (6, 10), (12, 13), (1, 15), (5, 15), (23, 26), (13, 33), (9, 13), (3, 14), (10, 14), (1, 11), (8, 11), (30, 52), (8, 12), (2, 37), (11, 18), (1, 29), (16, 32), (12, 26), (8, 11), (9, 13), (10, 16), (3, 5), (10, 11), (6, 8), (3, 18)]

def W21 : List (ℕ × ℕ) :=
  [(16, 34), (22, 55), (17, 36), (10, 20), (14, 33), (4, 13), (8, 19), (6, 10), (10, 24), (17, 30), (20, 34), (2, 10), (18, 36), (1, 6), (8, 12), (13, 21), (8, 11), (6, 7), (4, 10), (23, 26), (10, 24), (1, 23), (6, 21), (6, 11), (6, 10), (5, 24), (9, 10), (3, 8), (5, 20), (1, 6), (52, 53), (6, 19), (2, 6), (4, 25), (23, 24), (12, 20), (5, 18), (11, 23), (1, 8), (10, 14), (1, 8), (1, 13), (6, 32), (3, 16), (4, 23), (12, 19), (18, 33), (19, 22), (3, 11), (2, 11)]

def W22 : List (ℕ × ℕ) :=
  [(1, 10), (6, 7), (8, 29), (1, 3), (19, 35), (22, 42), (2, 4), (25, 36), (1, 13), (3, 6), (13, 46), (25, 30), (3, 5), (6, 26), (31, 38), (4, 10), (17, 21), (6, 22), (9, 14), (17, 19), (25, 30), (12, 20), (8, 33), (3, 6), (18, 26), (2, 18), (26, 37), (9, 15), (6, 31), (3, 14), (5, 6), (1, 9), (3, 22), (4, 10), (1, 6), (10, 14), (6, 12), (8, 15), (4, 9), (2, 19), (1, 5), (3, 4), (6, 14), (18, 28), (29, 43), (2, 3), (3, 29), (5, 19), (9, 19), (22, 24)]

def W23 : List (ℕ × ℕ) :=
  [(21, 22), (6, 7), (8, 25), (8, 16), (3, 15), (3, 27), (12, 21), (8, 10), (10, 14), (10, 23), (19, 21), (21, 29), (1, 25), (3, 6), (21, 42), (6, 12), (11, 12), (5, 6), (1, 23), (10, 14), (4, 11), (10, 12), (10, 13), (1, 13), (36, 46), (18, 30), (20, 28), (6, 10), (1, 3), (3, 17), (3, 22), (8, 11), (7, 12), (14, 24), (5, 10), (4, 12), (8, 22), (6, 8), (9, 20), (6, 7), (8, 11), (4, 18), (21, 25), (3, 6), (2, 7), (6, 22), (21, 33), (34, 43), (12, 17), (3, 12)]

def W24 : List (ℕ × ℕ) :=
  [(5, 7), (2, 10), (5, 14), (5, 25), (1, 38), (6, 11), (25, 47), (12, 20), (8, 18), (26, 30), (28, 50), (4, 10)]

def W25 : List (ℕ × ℕ) :=
  [(46, 79), (14, 19), (10, 19), (4, 15), (8, 45), (2, 6), (14, 54), (33, 38), (7, 24), (12, 14), (8, 12), (2, 7), (13, 17), (27, 30), (5, 8), (18, 27), (5, 20), (22, 23), (31, 35), (16, 19), (20, 27), (6, 11), (5, 46), (2, 9), (12, 50), (10, 26), (21, 23), (21, 23), (2, 73), (11, 27), (4, 32), (5, 19), (2, 3), (11, 26), (18, 37), (3, 11), (23, 26), (6, 10), (8, 34), (18, 25), (14, 43), (15, 20), (8, 22), (1, 13), (4, 11), (15, 20), (3, 8), (1, 13), (6, 30), (7, 15)]

def W26 : List (ℕ × ℕ) :=
  [(21, 29), (12, 17), (2, 8), (8, 12), (1, 10), (10, 16), (15, 25), (1, 29), (10, 34), (5, 8), (7, 9), (10, 14), (25, 34), (2, 12), (10, 13), (3, 6), (4, 29), (12, 30), (8, 15), (27, 42), (13, 65), (8, 11), (4, 11), (12, 52), (5, 9), (2, 14), (9, 10), (12, 23), (27, 60), (1, 8), (9, 14), (10, 24), (12, 25), (4, 9), (10, 19), (2, 10), (3, 6), (4, 11), (12, 47), (8, 12), (4, 25), (11, 23), (13, 18), (10, 14), (46, 49), (1, 7), (6, 23), (10, 24), (2, 7), (13, 18)]

def W27 : List (ℕ × ℕ) :=
  [(27, 34), (8, 16), (42, 60), (3, 16), (11, 20), (22, 36), (19, 30), (3, 5), (9, 31), (10, 11), (6, 7), (13, 23), (28, 31), (2, 6), (12, 21), (8, 9), (10, 25), (12, 20), (3, 45), (16, 17), (5, 7), (11, 18), (17, 21), (7, 24), (7, 25), (10, 19), (16, 53), (8, 22), (3, 12), (4, 23), (14, 19), (3, 6), (7, 10), (6, 26), (7, 11), (10, 13), (11, 31), (4, 16), (16, 37), (20, 40), (5, 6), (8, 16), (10, 12), (11, 19), (1, 35), (2, 4), (1, 8), (1, 25), (12, 19), (6, 14)]

def W28 : List (ℕ × ℕ) :=
  [(22, 30), (17, 22), (1, 15), (8, 11), (27, 34), (12, 17), (5, 20), (8, 16), (15, 20), (2, 17), (6, 17), (10, 14), (20, 43), (12, 21), (8, 11), (22, 27), (5, 15), (8, 12), (10, 38), (18, 26), (11, 18), (10, 20), (25, 40), (14, 19), (9, 23), (3, 12), (8, 11), (12, 14), (16, 34), (1, 4), (6, 13), (10, 30), (10, 11), (23, 28), (13, 21), (6, 12), (8, 18), (1, 24), (22, 55), (2, 19), (30, 53), (5, 10), (14, 57), (6, 14), (2, 15), (14, 27), (4, 5), (2, 6), (20, 27), (4, 27)]

def W29 : List (ℕ × ℕ) :=
  [(17, 30), (23, 38), (16, 44), (3, 17), (16, 47), (6, 26), (1, 6), (23, 30), (5, 8), (3, 15), (3, 28), (17, 32), (3, 20), (30, 38), (15, 52), (18, 25), (10, 20), (7, 43), (1, 23), (1, 8), (29, 42), (3, 6), (37, 65), (2, 15), (5, 24), (11, 12), (6, 26), (3, 8), (12, 53), (2, 18), (6, 12), (3, 16), (12, 41), (10, 12), (59, 75), (12, 65), (4, 25), (18, 30), (37, 44), (12, 20), (27, 33), (10, 15), (11, 23), (7, 25), (2, 48), (10, 14), (25, 39), (12, 19), (5, 15), (23, 31)]

def W30 : List (ℕ × ℕ) :=
  [(46, 52), (4, 9), (17, 22), (2, 19), (12, 19), (15, 28), (11, 26), (8, 11), (8, 17), (13, 17), (2, 11), (10, 14), (23, 42), (1, 2), (41, 60), (21, 33), (5, 20), (23, 32), (1, 15), (23, 28), (21, 59), (15, 20), (25, 36), (14, 23), (6, 10), (3, 6), (1, 11), (6, 11), (25, 30), (20, 23), (16, 17), (8, 18), (26, 34), (28, 32), (4, 10), (4, 12), (35, 45), (3, 17), (12, 14), (10, 19), (17, 19), (15, 24), (5, 57), (2, 14), (56, 61), (18, 29), (3, 6), (7, 24), (16, 42), (2, 18)]

def W31 : List (ℕ × ℕ) :=
  [(1, 28), (3, 18), (9, 15), (3, 20), (42, 62), (3, 14), (12, 52), (1, 7), (1, 9), (11, 26), (28, 42), (4, 10), (22, 36), (20, 27), (10, 14), (23, 38), (10, 24), (8, 15), (11, 20), (6, 26), (10, 34), (6, 36), (21, 30), (3, 4), (12, 17), (14, 30), (18, 28), (3, 7), (25, 38), (2, 3), (16, 34), (10, 14), (5, 19), (3, 11), (11, 33), (9, 12), (10, 24), (8, 34), (5, 24), (25, 40), (7, 11), (8, 16), (45, 59), (12, 23), (3, 27), (4, 11), (9, 10), (2, 9), (17, 33), (23, 40)]

def W32 : List (ℕ × ℕ) :=
  [(10, 23), (1, 6), (19, 52), (19, 23), (3, 61), (4, 42), (6, 21), (6, 26)]

def W33 : List (ℕ × ℕ) :=
  [(47, 88), (6, 12), (19, 65), (28, 36), (5, 6), (12, 38), (15, 49), (2, 18), (5, 20), (49, 53), (10, 12), (43, 58), (18, 22), (1, 13), (14, 15), (6, 10), (18, 30), (18, 20), (4, 30), (6, 10), (11, 13), (6, 24), (3, 17), (6, 26), (44, 48), (3, 5), (9, 13), (5, 9), (14, 24), (5, 7), (23, 24), (4, 12), (34, 39), (45, 49), (6, 8), (2, 38), (18, 25), (6, 7), (45, 50), (24, 32), (4, 18), (5, 42), (10, 43), (3, 6), (13, 23), (17, 40), (6, 22), (8, 12), (8, 11), (4, 5)]

def W34 : List (ℕ × ℕ) :=
  [(26, 40), (27, 30), (3, 12), (4, 10), (31, 37), (2, 10), (9, 39), (10, 13), (5, 25), (2, 7), (14, 76), (6, 11), (3, 71), (22, 27), (12, 20), (22, 26), (7, 83), (11, 20), (18, 26), (24, 35), (4, 10), (10, 14), (29, 31), (9, 15), (25, 34), (6, 7), (4, 15), (26, 59), (3, 31), (2, 6), (16, 40), (2, 10), (33, 38), (10, 30), (43, 52), (12, 14), (7, 16), (26, 34), (3, 18), (32, 44), (6, 18), (7, 11), (6, 7), (10, 34), (18, 27), (22, 26), (13, 36), (12, 21), (14, 54), (3, 12)]

def W35 : List (ℕ × ℕ) :=
  [(16, 19), (4, 7), (10, 15), (3, 6), (11, 21), (20, 29), (2, 9), (7, 11), (10, 55), (10, 26), (2, 21), (4, 16), (21, 23), (5, 24), (5, 16), (12, 14), (9, 52), (15, 24), (5, 19), (11, 19), (3, 17), (11, 26), (20, 33), (19, 40), (3, 11), (12, 20), (9, 31), (6, 10), (73, 88), (12, 13), (18, 25), (4, 32), (1, 77), (5, 15), (45, 49), (10, 30), (1, 13), (13, 33), (15, 49), (9, 13), (34, 57), (3, 14), (1, 13), (10, 14), (62, 64), (1, 11), (44, 52), (8, 11), (12, 17), (30, 52)]

def W36 : List (ℕ × ℕ) :=
  [(36, 42), (8, 12), (9, 29), (2, 37), (10, 16), (11, 18), (33, 75), (1, 29), (1, 3), (16, 32), (3, 20), (12, 26), (17, 19), (8, 11), (69, 88), (9, 13), (2, 12), (11, 30), (5, 10), (3, 5), (47, 58), (10, 11), (12, 30), (6, 8), (26, 30), (16, 20), (17, 20), (16, 34), (8, 11), (22, 55), (4, 10), (17, 36), (18, 44), (20, 24), (2, 14), (14, 33), (13, 59), (2, 15), (21, 33), (8, 19), (1, 8), (6, 10), (6, 52), (10, 24), (3, 20), (7, 43), (24, 32), (20, 34), (5, 14), (2, 10)]

def W37 : List (ℕ × ℕ) :=
  [(3, 16), (18, 36), (4, 11), (6, 11), (5, 20), (8, 12), (1, 26), (36, 52), (11, 23), (8, 11), (36, 42), (6, 7), (25, 46), (4, 10), (9, 12), (10, 30), (1, 46), (10, 24), (10, 19), (24, 31), (13, 18), (6, 21)]

def W38 : List (ℕ × ℕ) :=
  [(67, 92), (6, 18), (2, 19), (6, 10), (3, 16), (12, 27), (1, 36), (9, 10), (59, 85), (3, 18), (3, 5), (5, 20), (23, 81), (10, 11)]

def W39 : List (ℕ × ℕ) :=
  [(18, 93), (52, 53), (13, 23), (10, 26), (27, 45), (2, 6), (36, 48), (11, 26), (8, 9), (23, 24), (6, 7), (12, 20), (33, 43), (5, 18), (18, 29), (11, 23), (30, 49), (1, 8), (38, 82), (8, 40), (7, 24), (1, 8), (25, 30), (1, 13), (12, 62), (6, 32), (8, 22), (14, 30), (18, 87), (4, 23), (29, 56), (12, 19), (3, 6), (18, 33), (7, 81), (6, 26), (35, 50), (3, 11), (10, 13), (2, 11), (15, 29), (1, 10), (13, 36), (10, 14), (20, 40), (8, 29), (3, 45), (10, 15), (8, 12), (19, 35)]

def W40 : List (ℕ × ℕ) :=
  [(9, 20), (22, 42), (14, 19), (2, 4), (18, 30), (10, 39), (1, 25), (1, 13), (41, 82), (3, 6), (13, 28), (13, 46), (17, 22), (14, 38), (27, 48), (3, 5), (8, 29), (6, 26), (12, 17), (31, 38), (29, 41), (4, 10), (15, 25), (17, 21), (2, 17), (6, 22), (6, 8), (9, 14), (20, 43), (7, 51), (12, 21), (25, 30), (25, 34), (8, 24), (8, 22), (8, 33), (8, 18), (3, 6), (32, 53), (18, 26), (9, 22), (2, 18), (10, 20), (26, 37), (10, 26), (23, 24), (23, 44), (6, 31), (3, 12), (43, 66)]

def W41 : List (ℕ × ℕ) :=
  [(16, 31), (5, 6), (5, 9), (1, 9), (1, 4), (3, 22), (25, 45), (10, 30), (3, 38), (1, 6), (23, 28), (10, 14), (9, 14), (6, 12)]

def W42 : List (ℕ × ℕ) :=
  [(36, 110), (10, 26), (1, 24), (4, 9), (25, 98), (2, 19), (12, 17), (1, 5), (5, 20), (12, 15), (38, 75), (6, 14), (27, 31), (18, 28), (14, 27), (29, 43), (4, 13), (2, 6), (13, 18), (3, 29), (4, 27), (26, 70), (7, 27), (9, 19), (31, 40), (19, 34), (3, 17), (21, 22), (2, 7), (6, 7), (1, 46), (8, 25), (23, 30), (8, 16), (62, 68), (3, 15), (1, 29), (3, 27), (17, 32), (12, 21), (47, 61), (7, 36), (2, 52), (10, 14), (23, 26), (10, 23), (69, 71), (19, 21), (8, 56), (8, 44)]

def W43 : List (ℕ × ℕ) :=
  [(1, 8), (1, 25), (48, 66), (3, 6), (68, 91), (21, 42), (2, 15), (7, 31), (30, 49), (11, 12), (31, 57), (12, 14), (3, 8), (1, 23), (16, 37), (10, 14), (17, 40), (4, 11), (3, 16), (10, 12), (27, 61), (10, 13), (3, 11), (10, 19), (12, 65), (36, 46), (9, 40), (18, 30), (10, 24), (20, 28), (12, 20), (6, 10), (5, 8), (1, 3), (4, 10), (34, 42), (7, 25), (3, 22), (1, 21), (10, 19), (1, 45), (7, 12), (12, 19), (14, 24), (1, 13), (5, 10), (15, 27), (4, 12), (9, 29), (8, 22)]

def W44 : List (ℕ × ℕ) :=
  [(57, 88), (6, 8), (63, 76), (9, 20), (15, 28), (1, 9), (10, 24), (8, 11), (65, 74), (4, 18), (13, 17), (21, 25), (22, 23), (10, 14), (5, 15), (2, 7), (5, 8), (6, 22), (13, 16), (21, 33), (22, 36), (34, 43), (23, 32), (12, 17), (2, 59), (3, 12), (4, 6), (5, 7), (15, 20), (2, 10), (31, 48), (5, 14), (10, 101), (5, 25), (3, 20), (1, 38), (4, 49), (6, 11), (8, 11), (25, 47), (20, 23), (12, 20), (9, 25), (8, 18), (36, 65), (26, 30), (28, 32), (28, 50), (11, 18), (4, 10)]

def W45 : List (ℕ × ℕ) :=
  [(9, 43), (46, 79), (3, 17), (14, 19), (8, 24), (10, 19), (9, 51), (4, 15), (15, 24), (8, 45), (4, 9), (2, 14), (23, 30), (14, 54), (18, 29), (16, 47), (11, 19), (7, 24), (10, 44), (6, 26), (2, 18), (8, 12), (29, 41), (2, 7), (37, 41), (13, 17), (3, 20), (27, 30), (19, 64), (5, 8), (32, 67), (18, 27), (1, 7), (5, 20), (22, 25), (11, 26), (18, 73), (31, 35), (12, 17), (16, 19), (13, 47), (20, 27), (1, 51), (10, 14), (23, 38), (5, 46), (64, 71), (3, 12), (7, 72), (12, 50)]

def W46 : List (ℕ × ℕ) :=
  [(6, 26), (10, 26), (16, 34), (21, 23), (3, 5), (7, 42), (12, 15), (2, 73), (20, 40), (11, 27)]

theorem wb1 : ∀ t, 1 ≤ t → t < 7 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 3 ∧ f i % t = f j % t := by
  have c1 : wit 3 1 W1 = true := by decide +kernel
  have s1 := wit_sound 3 W1 1 6 rfl c1
  intro t h1 h2
  exact s1 t (by omega) (by omega)

theorem wb2 : ∀ t, 7 ≤ t → t < 13 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 5 ∧ f i % t = f j % t := by
  have c2 : wit 5 7 W2 = true := by decide +kernel
  have s2 := wit_sound 5 W2 7 6 rfl c2
  intro t h1 h2
  exact s2 t (by omega) (by omega)

theorem wb3 : ∀ t, 13 ≤ t → t < 31 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 10 ∧ f i % t = f j % t := by
  have c3 : wit 10 13 W3 = true := by decide +kernel
  have s3 := wit_sound 10 W3 13 18 rfl c3
  intro t h1 h2
  exact s3 t (by omega) (by omega)

theorem wb4 : ∀ t, 31 ≤ t → t < 41 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 11 ∧ f i % t = f j % t := by
  have c4 : wit 11 31 W4 = true := by decide +kernel
  have s4 := wit_sound 11 W4 31 10 rfl c4
  intro t h1 h2
  exact s4 t (by omega) (by omega)

theorem wb5 : ∀ t, 41 ≤ t → t < 61 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 13 ∧ f i % t = f j % t := by
  have c5 : wit 13 41 W5 = true := by decide +kernel
  have s5 := wit_sound 13 W5 41 20 rfl c5
  intro t h1 h2
  exact s5 t (by omega) (by omega)

theorem wb6 : ∀ t, 61 ≤ t → t < 73 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 20 ∧ f i % t = f j % t := by
  have c6 : wit 20 61 W6 = true := by decide +kernel
  have s6 := wit_sound 20 W6 61 12 rfl c6
  intro t h1 h2
  exact s6 t (by omega) (by omega)

theorem wb7 : ∀ t, 73 ≤ t → t < 101 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 21 ∧ f i % t = f j % t := by
  have c7 : wit 21 73 W7 = true := by decide +kernel
  have s7 := wit_sound 21 W7 73 28 rfl c7
  intro t h1 h2
  exact s7 t (by omega) (by omega)

theorem wb8 : ∀ t, 101 ≤ t → t < 137 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 22 ∧ f i % t = f j % t := by
  have c8 : wit 22 101 W8 = true := by decide +kernel
  have s8 := wit_sound 22 W8 101 36 rfl c8
  intro t h1 h2
  exact s8 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb9 : ∀ t, 137 ≤ t → t < 233 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 30 ∧ f i % t = f j % t := by
  have c9 : wit 30 137 W9 = true := by decide +kernel
  have c10 : wit 30 187 W10 = true := by decide +kernel
  have s9 := wit_sound 30 W9 137 50 rfl c9
  have s10 := wit_sound 30 W10 187 46 rfl c10
  intro t h1 h2
  by_cases g9 : t < 187
  · exact s9 t (by omega) (by omega)
  exact s10 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb10 : ∀ t, 233 ≤ t → t < 349 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 36 ∧ f i % t = f j % t := by
  have c11 : wit 36 233 W11 = true := by decide +kernel
  have c12 : wit 36 283 W12 = true := by decide +kernel
  have c13 : wit 36 333 W13 = true := by decide +kernel
  have s11 := wit_sound 36 W11 233 50 rfl c11
  have s12 := wit_sound 36 W12 283 50 rfl c12
  have s13 := wit_sound 36 W13 333 16 rfl c13
  intro t h1 h2
  by_cases g11 : t < 283
  · exact s11 t (by omega) (by omega)
  by_cases g12 : t < 333
  · exact s12 t (by omega) (by omega)
  exact s13 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb11 : ∀ t, 349 ≤ t → t < 547 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 55 ∧ f i % t = f j % t := by
  have c14 : wit 55 349 W14 = true := by decide +kernel
  have c15 : wit 55 399 W15 = true := by decide +kernel
  have c16 : wit 55 449 W16 = true := by decide +kernel
  have c17 : wit 55 499 W17 = true := by decide +kernel
  have s14 := wit_sound 55 W14 349 50 rfl c14
  have s15 := wit_sound 55 W15 399 50 rfl c15
  have s16 := wit_sound 55 W16 449 50 rfl c16
  have s17 := wit_sound 55 W17 499 48 rfl c17
  intro t h1 h2
  by_cases g14 : t < 399
  · exact s14 t (by omega) (by omega)
  by_cases g15 : t < 449
  · exact s15 t (by omega) (by omega)
  by_cases g16 : t < 499
  · exact s16 t (by omega) (by omega)
  exact s17 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb12 : ∀ t, 547 ≤ t → t < 859 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 65 ∧ f i % t = f j % t := by
  have c18 : wit 65 547 W18 = true := by decide +kernel
  have c19 : wit 65 597 W19 = true := by decide +kernel
  have c20 : wit 65 647 W20 = true := by decide +kernel
  have c21 : wit 65 697 W21 = true := by decide +kernel
  have c22 : wit 65 747 W22 = true := by decide +kernel
  have c23 : wit 65 797 W23 = true := by decide +kernel
  have c24 : wit 65 847 W24 = true := by decide +kernel
  have s18 := wit_sound 65 W18 547 50 rfl c18
  have s19 := wit_sound 65 W19 597 50 rfl c19
  have s20 := wit_sound 65 W20 647 50 rfl c20
  have s21 := wit_sound 65 W21 697 50 rfl c21
  have s22 := wit_sound 65 W22 747 50 rfl c22
  have s23 := wit_sound 65 W23 797 50 rfl c23
  have s24 := wit_sound 65 W24 847 12 rfl c24
  intro t h1 h2
  by_cases g18 : t < 597
  · exact s18 t (by omega) (by omega)
  by_cases g19 : t < 647
  · exact s19 t (by omega) (by omega)
  by_cases g20 : t < 697
  · exact s20 t (by omega) (by omega)
  by_cases g21 : t < 747
  · exact s21 t (by omega) (by omega)
  by_cases g22 : t < 797
  · exact s22 t (by omega) (by omega)
  by_cases g23 : t < 847
  · exact s23 t (by omega) (by omega)
  exact s24 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb13 : ∀ t, 859 ≤ t → t < 1217 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 79 ∧ f i % t = f j % t := by
  have c25 : wit 79 859 W25 = true := by decide +kernel
  have c26 : wit 79 909 W26 = true := by decide +kernel
  have c27 : wit 79 959 W27 = true := by decide +kernel
  have c28 : wit 79 1009 W28 = true := by decide +kernel
  have c29 : wit 79 1059 W29 = true := by decide +kernel
  have c30 : wit 79 1109 W30 = true := by decide +kernel
  have c31 : wit 79 1159 W31 = true := by decide +kernel
  have c32 : wit 79 1209 W32 = true := by decide +kernel
  have s25 := wit_sound 79 W25 859 50 rfl c25
  have s26 := wit_sound 79 W26 909 50 rfl c26
  have s27 := wit_sound 79 W27 959 50 rfl c27
  have s28 := wit_sound 79 W28 1009 50 rfl c28
  have s29 := wit_sound 79 W29 1059 50 rfl c29
  have s30 := wit_sound 79 W30 1109 50 rfl c30
  have s31 := wit_sound 79 W31 1159 50 rfl c31
  have s32 := wit_sound 79 W32 1209 8 rfl c32
  intro t h1 h2
  by_cases g25 : t < 909
  · exact s25 t (by omega) (by omega)
  by_cases g26 : t < 959
  · exact s26 t (by omega) (by omega)
  by_cases g27 : t < 1009
  · exact s27 t (by omega) (by omega)
  by_cases g28 : t < 1059
  · exact s28 t (by omega) (by omega)
  by_cases g29 : t < 1109
  · exact s29 t (by omega) (by omega)
  by_cases g30 : t < 1159
  · exact s30 t (by omega) (by omega)
  by_cases g31 : t < 1209
  · exact s31 t (by omega) (by omega)
  exact s32 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb14 : ∀ t, 1217 ≤ t → t < 1439 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 88 ∧ f i % t = f j % t := by
  have c33 : wit 88 1217 W33 = true := by decide +kernel
  have c34 : wit 88 1267 W34 = true := by decide +kernel
  have c35 : wit 88 1317 W35 = true := by decide +kernel
  have c36 : wit 88 1367 W36 = true := by decide +kernel
  have c37 : wit 88 1417 W37 = true := by decide +kernel
  have s33 := wit_sound 88 W33 1217 50 rfl c33
  have s34 := wit_sound 88 W34 1267 50 rfl c34
  have s35 := wit_sound 88 W35 1317 50 rfl c35
  have s36 := wit_sound 88 W36 1367 50 rfl c36
  have s37 := wit_sound 88 W37 1417 22 rfl c37
  intro t h1 h2
  by_cases g33 : t < 1267
  · exact s33 t (by omega) (by omega)
  by_cases g34 : t < 1317
  · exact s34 t (by omega) (by omega)
  by_cases g35 : t < 1367
  · exact s35 t (by omega) (by omega)
  by_cases g36 : t < 1417
  · exact s36 t (by omega) (by omega)
  exact s37 t (by omega) (by omega)

theorem wb15 : ∀ t, 1439 ≤ t → t < 1453 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 92 ∧ f i % t = f j % t := by
  have c38 : wit 92 1439 W38 = true := by decide +kernel
  have s38 := wit_sound 92 W38 1439 14 rfl c38
  intro t h1 h2
  exact s38 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb16 : ∀ t, 1453 ≤ t → t < 1567 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 93 ∧ f i % t = f j % t := by
  have c39 : wit 93 1453 W39 = true := by decide +kernel
  have c40 : wit 93 1503 W40 = true := by decide +kernel
  have c41 : wit 93 1553 W41 = true := by decide +kernel
  have s39 := wit_sound 93 W39 1453 50 rfl c39
  have s40 := wit_sound 93 W40 1503 50 rfl c40
  have s41 := wit_sound 93 W41 1553 14 rfl c41
  intro t h1 h2
  by_cases g39 : t < 1503
  · exact s39 t (by omega) (by omega)
  by_cases g40 : t < 1553
  · exact s40 t (by omega) (by omega)
  exact s41 t (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem wb17 : ∀ t, 1567 ≤ t → t < 1777 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 110 ∧ f i % t = f j % t := by
  have c42 : wit 110 1567 W42 = true := by decide +kernel
  have c43 : wit 110 1617 W43 = true := by decide +kernel
  have c44 : wit 110 1667 W44 = true := by decide +kernel
  have c45 : wit 110 1717 W45 = true := by decide +kernel
  have c46 : wit 110 1767 W46 = true := by decide +kernel
  have s42 := wit_sound 110 W42 1567 50 rfl c42
  have s43 := wit_sound 110 W43 1617 50 rfl c43
  have s44 := wit_sound 110 W44 1667 50 rfl c44
  have s45 := wit_sound 110 W45 1717 50 rfl c45
  have s46 := wit_sound 110 W46 1767 10 rfl c46
  intro t h1 h2
  by_cases g42 : t < 1617
  · exact s42 t (by omega) (by omega)
  by_cases g43 : t < 1667
  · exact s43 t (by omega) (by omega)
  by_cases g44 : t < 1717
  · exact s44 t (by omega) (by omega)
  by_cases g45 : t < 1767
  · exact s45 t (by omega) (by omega)
  exact s46 t (by omega) (by omega)

theorem wup1 : ∀ t, 1 ≤ t → t < 7 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 3 ∧ f i % t = f j % t := by
  intro t h1 h2
  exact wb1 t h1 h2

theorem wup2 : ∀ t, 1 ≤ t → t < 13 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 5 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 7
  · exact pmono 3 5 t (by omega) (wup1 t h1 h)
  · exact wb2 t (by omega) h2

theorem wup3 : ∀ t, 1 ≤ t → t < 31 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 10 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 13
  · exact pmono 5 10 t (by omega) (wup2 t h1 h)
  · exact wb3 t (by omega) h2

theorem wup4 : ∀ t, 1 ≤ t → t < 41 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 11 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 31
  · exact pmono 10 11 t (by omega) (wup3 t h1 h)
  · exact wb4 t (by omega) h2

theorem wup5 : ∀ t, 1 ≤ t → t < 61 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 13 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 41
  · exact pmono 11 13 t (by omega) (wup4 t h1 h)
  · exact wb5 t (by omega) h2

theorem wup6 : ∀ t, 1 ≤ t → t < 73 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 20 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 61
  · exact pmono 13 20 t (by omega) (wup5 t h1 h)
  · exact wb6 t (by omega) h2

theorem wup7 : ∀ t, 1 ≤ t → t < 101 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 21 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 73
  · exact pmono 20 21 t (by omega) (wup6 t h1 h)
  · exact wb7 t (by omega) h2

theorem wup8 : ∀ t, 1 ≤ t → t < 137 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 22 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 101
  · exact pmono 21 22 t (by omega) (wup7 t h1 h)
  · exact wb8 t (by omega) h2

theorem wup9 : ∀ t, 1 ≤ t → t < 233 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 30 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 137
  · exact pmono 22 30 t (by omega) (wup8 t h1 h)
  · exact wb9 t (by omega) h2

theorem wup10 : ∀ t, 1 ≤ t → t < 349 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 36 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 233
  · exact pmono 30 36 t (by omega) (wup9 t h1 h)
  · exact wb10 t (by omega) h2

theorem wup11 : ∀ t, 1 ≤ t → t < 547 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 55 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 349
  · exact pmono 36 55 t (by omega) (wup10 t h1 h)
  · exact wb11 t (by omega) h2

theorem wup12 : ∀ t, 1 ≤ t → t < 859 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 65 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 547
  · exact pmono 55 65 t (by omega) (wup11 t h1 h)
  · exact wb12 t (by omega) h2

theorem wup13 : ∀ t, 1 ≤ t → t < 1217 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 79 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 859
  · exact pmono 65 79 t (by omega) (wup12 t h1 h)
  · exact wb13 t (by omega) h2

theorem wup14 : ∀ t, 1 ≤ t → t < 1439 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 88 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 1217
  · exact pmono 79 88 t (by omega) (wup13 t h1 h)
  · exact wb14 t (by omega) h2

theorem wup15 : ∀ t, 1 ≤ t → t < 1453 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 92 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 1439
  · exact pmono 88 92 t (by omega) (wup14 t h1 h)
  · exact wb15 t (by omega) h2

theorem wup16 : ∀ t, 1 ≤ t → t < 1567 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 93 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 1453
  · exact pmono 92 93 t (by omega) (wup15 t h1 h)
  · exact wb16 t (by omega) h2

theorem wup17 : ∀ t, 1 ≤ t → t < 1777 →
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ 110 ∧ f i % t = f j % t := by
  intro t h1 h2
  by_cases h : t < 1567
  · exact pmono 93 110 t (by omega) (wup16 t h1 h)
  · exact wb17 t (by omega) h2

theorem adm1 : IsAdmissible 4 7 := by
  have r1 : chk 7 1 (mk 7 0) 4 = true := by decide +kernel
  have u1 := chk_sound 7 4 1 (mk 7 0) r1 (fun i hi hik => mk_bit 7 0 i hi (by omega))
  apply adm_of 7 4 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm2 : IsAdmissible 9 13 := by
  have r1 : chk 13 1 (mk 13 0) 9 = true := by decide +kernel
  have u1 := chk_sound 13 9 1 (mk 13 0) r1 (fun i hi hik => mk_bit 13 0 i hi (by omega))
  apply adm_of 13 9 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm3 : IsAdmissible 10 31 := by
  have r1 : chk 31 1 (mk 31 0) 10 = true := by decide +kernel
  have u1 := chk_sound 31 10 1 (mk 31 0) r1 (fun i hi hik => mk_bit 31 0 i hi (by omega))
  apply adm_of 31 10 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm4 : IsAdmissible 12 41 := by
  have r1 : chk 41 1 (mk 41 0) 12 = true := by decide +kernel
  have u1 := chk_sound 41 12 1 (mk 41 0) r1 (fun i hi hik => mk_bit 41 0 i hi (by omega))
  apply adm_of 41 12 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm5 : IsAdmissible 19 61 := by
  have r1 : chk 61 1 (mk 61 0) 19 = true := by decide +kernel
  have u1 := chk_sound 61 19 1 (mk 61 0) r1 (fun i hi hik => mk_bit 61 0 i hi (by omega))
  apply adm_of 61 19 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm6 : IsAdmissible 20 73 := by
  have r1 : chk 73 1 (mk 73 0) 20 = true := by decide +kernel
  have u1 := chk_sound 73 20 1 (mk 73 0) r1 (fun i hi hik => mk_bit 73 0 i hi (by omega))
  apply adm_of 73 20 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm7 : IsAdmissible 21 101 := by
  have r1 : chk 101 1 (mk 101 0) 21 = true := by decide +kernel
  have u1 := chk_sound 101 21 1 (mk 101 0) r1 (fun i hi hik => mk_bit 101 0 i hi (by omega))
  apply adm_of 101 21 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm8 : IsAdmissible 29 137 := by
  have r1 : chk 137 1 (mk 137 0) 29 = true := by decide +kernel
  have u1 := chk_sound 137 29 1 (mk 137 0) r1 (fun i hi hik => mk_bit 137 0 i hi (by omega))
  apply adm_of 137 29 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

theorem adm9 : IsAdmissible 35 233 := by
  have r1 : chk 233 1 (mk 233 0) 35 = true := by decide +kernel
  have u1 := chk_sound 233 35 1 (mk 233 0) r1 (fun i hi hik => mk_bit 233 0 i hi (by omega))
  apply adm_of 233 35 (by norm_num)
  intro j hj1 hj2
  exact u1 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm10 : IsAdmissible 54 349 := by
  have r1 : chk 349 1 (mk 349 0) 50 = true := by decide +kernel
  have r2 : chk 349 51 (mk 349 50) 4 = true := by decide +kernel
  have u1 := chk_sound 349 50 1 (mk 349 0) r1 (fun i hi hik => mk_bit 349 0 i hi (by omega))
  have u2 := chk_sound 349 4 51 (mk 349 50) r2 (fun i hi hik => mk_bit 349 50 i hi (by omega))
  apply adm_of 349 54 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  exact u2 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm11 : IsAdmissible 64 547 := by
  have r1 : chk 547 1 (mk 547 0) 50 = true := by decide +kernel
  have r2 : chk 547 51 (mk 547 50) 14 = true := by decide +kernel
  have u1 := chk_sound 547 50 1 (mk 547 0) r1 (fun i hi hik => mk_bit 547 0 i hi (by omega))
  have u2 := chk_sound 547 14 51 (mk 547 50) r2 (fun i hi hik => mk_bit 547 50 i hi (by omega))
  apply adm_of 547 64 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  exact u2 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm12 : IsAdmissible 78 859 := by
  have r1 : chk 859 1 (mk 859 0) 50 = true := by decide +kernel
  have r2 : chk 859 51 (mk 859 50) 28 = true := by decide +kernel
  have u1 := chk_sound 859 50 1 (mk 859 0) r1 (fun i hi hik => mk_bit 859 0 i hi (by omega))
  have u2 := chk_sound 859 28 51 (mk 859 50) r2 (fun i hi hik => mk_bit 859 50 i hi (by omega))
  apply adm_of 859 78 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  exact u2 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm13 : IsAdmissible 87 1217 := by
  have r1 : chk 1217 1 (mk 1217 0) 50 = true := by decide +kernel
  have r2 : chk 1217 51 (mk 1217 50) 37 = true := by decide +kernel
  have u1 := chk_sound 1217 50 1 (mk 1217 0) r1 (fun i hi hik => mk_bit 1217 0 i hi (by omega))
  have u2 := chk_sound 1217 37 51 (mk 1217 50) r2 (fun i hi hik => mk_bit 1217 50 i hi (by omega))
  apply adm_of 1217 87 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  exact u2 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm14 : IsAdmissible 91 1439 := by
  have r1 : chk 1439 1 (mk 1439 0) 50 = true := by decide +kernel
  have r2 : chk 1439 51 (mk 1439 50) 41 = true := by decide +kernel
  have u1 := chk_sound 1439 50 1 (mk 1439 0) r1 (fun i hi hik => mk_bit 1439 0 i hi (by omega))
  have u2 := chk_sound 1439 41 51 (mk 1439 50) r2 (fun i hi hik => mk_bit 1439 50 i hi (by omega))
  apply adm_of 1439 91 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  exact u2 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm15 : IsAdmissible 92 1453 := by
  have r1 : chk 1453 1 (mk 1453 0) 50 = true := by decide +kernel
  have r2 : chk 1453 51 (mk 1453 50) 42 = true := by decide +kernel
  have u1 := chk_sound 1453 50 1 (mk 1453 0) r1 (fun i hi hik => mk_bit 1453 0 i hi (by omega))
  have u2 := chk_sound 1453 42 51 (mk 1453 50) r2 (fun i hi hik => mk_bit 1453 50 i hi (by omega))
  apply adm_of 1453 92 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  exact u2 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm16 : IsAdmissible 109 1567 := by
  have r1 : chk 1567 1 (mk 1567 0) 50 = true := by decide +kernel
  have r2 : chk 1567 51 (mk 1567 50) 50 = true := by decide +kernel
  have r3 : chk 1567 101 (mk 1567 100) 9 = true := by decide +kernel
  have u1 := chk_sound 1567 50 1 (mk 1567 0) r1 (fun i hi hik => mk_bit 1567 0 i hi (by omega))
  have u2 := chk_sound 1567 50 51 (mk 1567 50) r2 (fun i hi hik => mk_bit 1567 50 i hi (by omega))
  have u3 := chk_sound 1567 9 101 (mk 1567 100) r3 (fun i hi hik => mk_bit 1567 100 i hi (by omega))
  apply adm_of 1567 109 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  by_cases p2 : j < 101
  · exact u2 j (by omega) (by omega)
  exact u3 j (by omega) (by omega)

set_option maxHeartbeats 800000 in
theorem adm17 : IsAdmissible 128 1777 := by
  have r1 : chk 1777 1 (mk 1777 0) 50 = true := by decide +kernel
  have r2 : chk 1777 51 (mk 1777 50) 50 = true := by decide +kernel
  have r3 : chk 1777 101 (mk 1777 100) 28 = true := by decide +kernel
  have u1 := chk_sound 1777 50 1 (mk 1777 0) r1 (fun i hi hik => mk_bit 1777 0 i hi (by omega))
  have u2 := chk_sound 1777 50 51 (mk 1777 50) r2 (fun i hi hik => mk_bit 1777 50 i hi (by omega))
  have u3 := chk_sound 1777 28 101 (mk 1777 100) r3 (fun i hi hik => mk_bit 1777 100 i hi (by omega))
  apply adm_of 1777 128 (by norm_num)
  intro j hj1 hj2
  by_cases p1 : j < 51
  · exact u1 j (by omega) (by omega)
  by_cases p2 : j < 101
  · exact u2 j (by omega) (by omega)
  exact u3 j (by omega) (by omega)

theorem block (n m v s e : ℕ) (hadm : IsAdmissible e v) (hsn : s ≤ n) (hne : n ≤ e)
    (hw : ∀ t, 1 ≤ t → t < v → ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ s ∧ f i % t = f j % t)
    (hm : IsLeast {t : ℕ | IsAdmissible n t} m) : m = v := by
  have hadmn : IsAdmissible n v := by
    unfold IsAdmissible at hadm ⊢
    exact ⟨hadm.1, fun i j hi hij hj => hadm.2 i j hi hij (le_trans hj hne)⟩
  have hle : m ≤ v := hm.2 hadmn
  have hA : IsAdmissible n m := hm.1
  unfold IsAdmissible at hA
  by_contra hne'
  have hlt : m < v := by omega
  have hpos : 0 < m := hA.1
  obtain ⟨i, j, hi, hij, hj, hc⟩ := hw m (by omega) hlt
  exact hA.2 i j hi hij (by omega) hc

end OMAW_A349537

theorem OMA.solution : OMA.R_oeis_a349537_R1.H1 := by
  unfold OMA.R_oeis_a349537_R1.H1
  intro n m hn hn2 hm
  by_cases b1 : n ≤ 4
  · rw [OMAW_A349537.block n m 7 3 4 OMAW_A349537.adm1 (by omega) (by omega) OMAW_A349537.wup1 hm]
    norm_num
  by_cases b2 : n ≤ 9
  · rw [OMAW_A349537.block n m 13 5 9 OMAW_A349537.adm2 (by omega) (by omega) OMAW_A349537.wup2 hm]
    norm_num
  by_cases b3 : n ≤ 10
  · rw [OMAW_A349537.block n m 31 10 10 OMAW_A349537.adm3 (by omega) (by omega) OMAW_A349537.wup3 hm]
    norm_num
  by_cases b4 : n ≤ 12
  · rw [OMAW_A349537.block n m 41 11 12 OMAW_A349537.adm4 (by omega) (by omega) OMAW_A349537.wup4 hm]
    norm_num
  by_cases b5 : n ≤ 19
  · rw [OMAW_A349537.block n m 61 13 19 OMAW_A349537.adm5 (by omega) (by omega) OMAW_A349537.wup5 hm]
    norm_num
  by_cases b6 : n ≤ 20
  · rw [OMAW_A349537.block n m 73 20 20 OMAW_A349537.adm6 (by omega) (by omega) OMAW_A349537.wup6 hm]
    norm_num
  by_cases b7 : n ≤ 21
  · rw [OMAW_A349537.block n m 101 21 21 OMAW_A349537.adm7 (by omega) (by omega) OMAW_A349537.wup7 hm]
    norm_num
  by_cases b8 : n ≤ 29
  · rw [OMAW_A349537.block n m 137 22 29 OMAW_A349537.adm8 (by omega) (by omega) OMAW_A349537.wup8 hm]
    norm_num
  by_cases b9 : n ≤ 35
  · rw [OMAW_A349537.block n m 233 30 35 OMAW_A349537.adm9 (by omega) (by omega) OMAW_A349537.wup9 hm]
    norm_num
  by_cases b10 : n ≤ 54
  · rw [OMAW_A349537.block n m 349 36 54 OMAW_A349537.adm10 (by omega) (by omega) OMAW_A349537.wup10 hm]
    norm_num
  by_cases b11 : n ≤ 64
  · rw [OMAW_A349537.block n m 547 55 64 OMAW_A349537.adm11 (by omega) (by omega) OMAW_A349537.wup11 hm]
    norm_num
  by_cases b12 : n ≤ 78
  · rw [OMAW_A349537.block n m 859 65 78 OMAW_A349537.adm12 (by omega) (by omega) OMAW_A349537.wup12 hm]
    norm_num
  by_cases b13 : n ≤ 87
  · rw [OMAW_A349537.block n m 1217 79 87 OMAW_A349537.adm13 (by omega) (by omega) OMAW_A349537.wup13 hm]
    norm_num
  by_cases b14 : n ≤ 91
  · rw [OMAW_A349537.block n m 1439 88 91 OMAW_A349537.adm14 (by omega) (by omega) OMAW_A349537.wup14 hm]
    norm_num
  by_cases b15 : n ≤ 92
  · rw [OMAW_A349537.block n m 1453 92 92 OMAW_A349537.adm15 (by omega) (by omega) OMAW_A349537.wup15 hm]
    norm_num
  by_cases b16 : n ≤ 109
  · rw [OMAW_A349537.block n m 1567 93 109 OMAW_A349537.adm16 (by omega) (by omega) OMAW_A349537.wup16 hm]
    norm_num
  rw [OMAW_A349537.block n m 1777 110 128 OMAW_A349537.adm17 (by omega) (by omega) OMAW_A349537.wup17 hm]
  norm_num
