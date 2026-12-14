import OMAReductions.R_oeis_a339987_R1
import Mathlib


/-!
Proof of OMA.S_oeis_a339987.main: the Kauers-Koutschan recurrence and
Kotesovec asymptotic for labeled simple graphs on 2n vertices with
n-1 vertices of degree 3 and n+1 vertices of degree 1 (OEIS A339987).

The proof has three parts:
1. Algebraic inclusion-exclusion in a truncated multivariate polynomial ring
   expresses a(n) = C(2n, n-1) * b(n-1, n+1) as an explicit double sum.
2. Two elementary 2D recurrences for b(m, k) yield the Kauers-Koutschan
   recurrence via an explicit 18-term polynomial certificate.
3. Dominated convergence on the 3-fold expansion of b(n-1, n+1) combined with
   Stirling's formula yields the asymptotic with constant exp(-21/16).
-/

namespace OMA.A339987Proof

open OMA.S_oeis_a339987 Filter Topology

/-! ### Part 1: Explicit formula b(m, k), 2D recurrences, and KK recurrence -/

def dfact : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℚ) * dfact n

def P3 : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℚ) / 3 * P3 n

def P2 : ℕ → ℚ
  | 0 => 1
  | 1 => -1 / 2
  | n + 2 => (-1 / 2) * P2 (n + 1) - ((n + 1 : ℕ) : ℚ) / 2 * P2 n

def w3 (u : ℕ) : ℚ := P3 u / (u.factorial : ℚ)
def w2 (u : ℕ) : ℚ := P2 u / (u.factorial : ℚ)
def wr (r : ℕ) : ℚ := 1 / (6 ^ r * (r.factorial : ℚ))

lemma w3_mul_succ_succ (u : ℕ) : ((u + 2 : ℕ) : ℚ) * w3 (u + 2) = (1 / 3) * w3 u := by
  unfold w3
  rw [P3, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : (u.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  have h2 : ((u : ℚ) + 1) ≠ 0 := by positivity
  have h3 : ((u : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma w2_mul_one : (1 : ℚ) * w2 1 = (-1 / 2) * w2 0 := by
  unfold w2 P2; norm_num

lemma w2_mul_succ_succ (u : ℕ) :
    ((u + 2 : ℕ) : ℚ) * w2 (u + 2) = (-1 / 2) * w2 (u + 1) - (1 / 2) * w2 u := by
  unfold w2
  rw [P2, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have h1 : (u.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  have h2 : ((u : ℚ) + 1) ≠ 0 := by positivity
  have h3 : ((u : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma wr_mul_succ (r : ℕ) : ((r + 1 : ℕ) : ℚ) * wr (r + 1) = (1 / 6) * wr r := by
  unfold wr
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have h1 : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2 : ((r : ℚ) + 1) ≠ 0 := by positivity
  have h3 : (6 : ℚ) ^ r ≠ 0 := by positivity
  field_simp

def bHat (m k : ℕ) : ℚ :=
  ∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
    w3 u3 * w2 u2 * wr (m - u3 - u2) * dfact (3 * (m - u3 - u2) + u2 + k)

def b (m k : ℕ) : ℚ := (m.factorial : ℚ) * bHat m k

def bZ (m k : ℤ) : ℚ :=
  if 0 ≤ m ∧ 0 ≤ k then b m.toNat k.toNat else 0

lemma sum_u3_shift (m : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
      (u3 : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2) * f (m - u3 - u2) u2 =
    if 2 ≤ m then
      (1 / 3) * ∑ u3 ∈ Finset.range (m - 2 + 1), ∑ u2 ∈ Finset.range (m - 2 + 1 - u3),
        w3 u3 * w2 u2 * wr (m - 2 - u3 - u2) * f (m - 2 - u3 - u2) u2
    else 0 := by
  cases m with
  | zero => simp [w3, P3]
  | succ m =>
    cases m with
    | zero => simp [Finset.sum_range_succ, w3, P3]
    | succ m =>
      simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : w3 1 = 0 := by unfold w3 P3; norm_num
      simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u3 hu3 => ?_
      rw [Finset.mul_sum]
      have hsub : m + 1 + 1 + 1 - (u3 + 1 + 1) = m + 1 - u3 := by omega
      rw [hsub]
      refine Finset.sum_congr rfl fun u2 hu2 => ?_
      have hsub2 : m + 1 + 1 - (u3 + 1 + 1) - u2 = m - u3 - u2 := by omega
      rw [hsub2]
      have hw := w3_mul_succ_succ u3
      change ((u3 + 1 + 1 : ℕ) : ℚ) * w3 (u3 + 1 + 1) * _ * _ * _ = _
      rw [show u3 + 1 + 1 = u3 + 2 by omega, hw]
      ring

lemma sum_u2_shift (m : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
      (u2 : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2) * f (m - u3 - u2) u2 =
    (if 1 ≤ m then
      (-1 / 2) * ∑ u3 ∈ Finset.range (m - 1 + 1), ∑ u2 ∈ Finset.range (m - 1 + 1 - u3),
        w3 u3 * w2 u2 * wr (m - 1 - u3 - u2) * f (m - 1 - u3 - u2) (u2 + 1)
    else 0) +
    (if 2 ≤ m then
      (-1 / 2) * ∑ u3 ∈ Finset.range (m - 2 + 1), ∑ u2 ∈ Finset.range (m - 2 + 1 - u3),
        w3 u3 * w2 u2 * wr (m - 2 - u3 - u2) * f (m - 2 - u3 - u2) (u2 + 2)
    else 0) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm1 : 1 ≤ m + 1 := by omega
    simp only [hm1, ↓reduceIte, show m + 1 - 1 = m by omega]
    cases m with
    | zero =>
      simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, add_zero]
      simp [Finset.sum_range_succ, w2, P2]
      ring
    | succ m =>
      have hm2 : 2 ≤ m + 1 + 1 := by omega
      simp only [hm2, ↓reduceIte, show m + 1 + 1 - 2 = m by omega]
      -- Split outer sum at u3 = m+2 (where u2 = 0 only, so u2 * ... = 0)
      rw [Finset.sum_range_succ (n := m + 2)]
      have hlast : ∑ u2 ∈ Finset.range (m + 1 + 1 + 1 - (m + 2)),
          (u2 : ℚ) * w3 (m + 2) * w2 u2 * wr (m + 1 + 1 - (m + 2) - u2) *
            f (m + 1 + 1 - (m + 2) - u2) u2 = 0 := by
        have : m + 1 + 1 + 1 - (m + 2) = 1 := by omega
        rw [this]; simp
      rw [hlast, add_zero]
      -- Split u3 = m+1 in first RHS sum vs both
      rw [Finset.sum_range_succ (n := m + 1)]
      rw [Finset.sum_range_succ (n := m + 1)]
      rw [mul_add]
      -- Handle u3 = m + 1 term
      have hu3_last :
          ∑ u2 ∈ Finset.range (m + 1 + 1 + 1 - (m + 1)),
            (u2 : ℚ) * w3 (m + 1) * w2 u2 * wr (m + 1 + 1 - (m + 1) - u2) *
              f (m + 1 + 1 - (m + 1) - u2) u2 =
          (-1 / 2) * ∑ u2 ∈ Finset.range (m + 1 + 1 - (m + 1)),
            w3 (m + 1) * w2 u2 * wr (m + 1 - (m + 1) - u2) *
              f (m + 1 - (m + 1) - u2) (u2 + 1) := by
        have h1 : m + 1 + 1 + 1 - (m + 1) = 2 := by omega
        have h2 : m + 1 + 1 - (m + 1) = 1 := by omega
        rw [h1, h2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
          zero_mul, Nat.cast_one, one_mul, Nat.sub_self]
        have hw := w2_mul_one
        rw [one_mul] at hw
        rw [hw]; ring
      rw [hu3_last]
      have hcomb : ∀ (A B C D : ℚ), A = C + D → A + B = (C + B) + D := by intros; linarith
      apply hcomb
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u3 hu3 => ?_
      have hu3_lt : u3 < m + 1 := Finset.mem_range.mp hu3
      have hlen : m + 1 + 1 + 1 - u3 = (m - u3 + 1) + 2 := by omega
      have hlen1 : m + 1 + 1 - u3 = (m - u3 + 1) + 1 := by omega
      have hlen2 : m + 1 - u3 = m - u3 + 1 := by omega
      rw [hlen, hlen1, hlen2]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (n := m - u3 + 1)]
      rw [mul_add, Finset.mul_sum]
      -- u2 = 1 term
      have ht1 :
          ((0 + 1 : ℕ) : ℚ) * w3 u3 * w2 (0 + 1) * wr (m + 1 + 1 - u3 - (0 + 1)) *
            f (m + 1 + 1 - u3 - (0 + 1)) (0 + 1) =
          (-1 / 2) * (w3 u3 * w2 0 * wr (m + 1 - u3 - 0) * f (m + 1 - u3 - 0) (0 + 1)) := by
        have hsub : m + 1 + 1 - u3 - (0 + 1) = m + 1 - u3 - 0 := by omega
        rw [hsub]
        have hw := w2_mul_one
        simp only [Nat.zero_add, Nat.cast_one, one_mul] at hw ⊢
        rw [hw]; ring
      have hsub_u3 : m - u3 + 1 + 1 - (0 + 1) = m - u3 + 1 - 0 := by omega
      have ht1' :
          ((0 + 1 : ℕ) : ℚ) * w3 u3 * w2 (0 + 1) * wr (m - u3 + 1 + 1 - (0 + 1)) *
            f (m - u3 + 1 + 1 - (0 + 1)) (0 + 1) =
          (-1 / 2) * (w3 u3 * w2 0 * wr (m - u3 + 1 - 0) * f (m - u3 + 1 - 0) (0 + 1)) := by
        rw [hsub_u3]
        have hw := w2_mul_one
        simp only [Nat.zero_add, Nat.cast_one, one_mul] at hw ⊢
        rw [hw]; ring
      rw [ht1']
      -- Now match the remaining sums over u2 ∈ range (m - u3 + 1)
      have hadd : ∀ (X Y Z W : ℚ), X = Z + W → X + Y = (Z + Y) + W := by intros; linarith
      apply hadd
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u2 hu2 => ?_
      have hsub1 : m - u3 + 1 + 1 - (u2 + 1 + 1) = m - u3 - u2 := by omega
      have hsub2 : m - u3 + 1 - (u2 + 1) = m - u3 - u2 := by omega
      rw [hsub1, hsub2]
      have hw := w2_mul_succ_succ u2
      rw [show u2 + 1 + 1 = u2 + 2 by omega]
      have hmul : ((u2 + 2 : ℕ) : ℚ) * w3 u3 * w2 (u2 + 2) =
          w3 u3 * (((u2 + 2 : ℕ) : ℚ) * w2 (u2 + 2)) := by ring
      rw [hmul, hw]
      ring

lemma sum_r_shift (m : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
      ((m - u3 - u2 : ℕ) : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2) * f (m - u3 - u2) u2 =
    if 1 ≤ m then
      (1 / 6) * ∑ u3 ∈ Finset.range (m - 1 + 1), ∑ u2 ∈ Finset.range (m - 1 + 1 - u3),
        w3 u3 * w2 u2 * wr (m - 1 - u3 - u2) * f (m - 1 - u3 - u2 + 1) u2
    else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, show m + 1 - 1 = m by omega]
    rw [Finset.sum_range_succ (n := m + 1)]
    have hlast : ∑ u2 ∈ Finset.range (m + 1 + 1 - (m + 1)),
        ((m + 1 - (m + 1) - u2 : ℕ) : ℚ) * w3 (m + 1) * w2 u2 *
          wr (m + 1 - (m + 1) - u2) * f (m + 1 - (m + 1) - u2) u2 = 0 := by
      have : m + 1 + 1 - (m + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u3 hu3 => ?_
    have hu3_lt : u3 < m + 1 := Finset.mem_range.mp hu3
    have hlen : m + 1 + 1 - u3 = (m + 1 - u3) + 1 := by omega
    rw [hlen, Finset.sum_range_succ]
    have hlast2 : ((m + 1 - u3 - (m + 1 - u3) : ℕ) : ℚ) * w3 u3 * w2 (m + 1 - u3) *
        wr (m + 1 - u3 - (m + 1 - u3)) * f (m + 1 - u3 - (m + 1 - u3)) (m + 1 - u3) = 0 := by
      simp
    rw [hlast2, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u2 hu2 => ?_
    have hu2_lt : u2 < m + 1 - u3 := Finset.mem_range.mp hu2
    have hsub : m + 1 - u3 - u2 = (m - u3 - u2) + 1 := by omega
    rw [hsub]
    have hw := wr_mul_succ (m - u3 - u2)
    have hmul : (((m - u3 - u2 + 1 : ℕ) : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2 + 1)) =
        w3 u3 * w2 u2 * (((m - u3 - u2 + 1 : ℕ) : ℚ) * wr (m - u3 - u2 + 1)) := by ring
    rw [hmul, hw]
    ring

lemma bHat_eq1 (m k : ℕ) :
    ((m + 1 : ℕ) : ℚ) * bHat (m + 1) k =
    (1 / 6) * bHat m (k + 3) - (1 / 2) * bHat m (k + 1) +
    (if 1 ≤ m then (1 / 3) * bHat (m - 1) k - (1 / 2) * bHat (m - 1) (k + 2) else 0) := by
  have hsum : ((m + 1 : ℕ) : ℚ) * bHat (m + 1) k =
      ∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
        (((u3 : ℚ) + (u2 : ℚ) + ((m + 1 - u3 - u2 : ℕ) : ℚ)) *
          w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) * dfact (3 * (m + 1 - u3 - u2) + u2 + k)) := by
    unfold bHat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u3 hu3 => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u2 hu2 => ?_
    have hu3_le : u3 ≤ m + 1 := by have := Finset.mem_range.mp hu3; omega
    have hu2_le : u2 ≤ m + 1 - u3 := by have := Finset.mem_range.mp hu2; omega
    have hnat : u3 + u2 + (m + 1 - u3 - u2) = m + 1 := by omega
    have hcast : (u3 : ℚ) + (u2 : ℚ) + ((m + 1 - u3 - u2 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [hcast]
    ring
  rw [hsum]
  have hsplit :
      (∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
        ((u3 : ℚ) + (u2 : ℚ) + ((m + 1 - u3 - u2 : ℕ) : ℚ)) *
          w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) * dfact (3 * (m + 1 - u3 - u2) + u2 + k)) =
      (∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
        (u3 : ℚ) * w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) *
          dfact (3 * (m + 1 - u3 - u2) + u2 + k)) +
      (∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
        (u2 : ℚ) * w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) *
          dfact (3 * (m + 1 - u3 - u2) + u2 + k)) +
      (∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
        ((m + 1 - u3 - u2 : ℕ) : ℚ) * w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) *
          dfact (3 * (m + 1 - u3 - u2) + u2 + k)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun u2 _ => by ring
  rw [hsplit]
  let f : ℕ → ℕ → ℚ := fun r u2 => dfact (3 * r + u2 + k)
  change (∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
      (u3 : ℚ) * w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) * f (m + 1 - u3 - u2) u2) +
    (∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
      (u2 : ℚ) * w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) * f (m + 1 - u3 - u2) u2) +
    (∑ u3 ∈ Finset.range (m + 1 + 1), ∑ u2 ∈ Finset.range (m + 1 + 1 - u3),
      ((m + 1 - u3 - u2 : ℕ) : ℚ) * w3 u3 * w2 u2 * wr (m + 1 - u3 - u2) *
        f (m + 1 - u3 - u2) u2) = _
  rw [sum_u3_shift, sum_u2_shift, sum_r_shift]
  have h1 : 1 ≤ m + 1 := by omega
  have h2 : (2 ≤ m + 1) ↔ (1 ≤ m) := by omega
  simp only [h1, ↓reduceIte, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega, h2]
  have hf0 : ∀ r u2, f r u2 = dfact (3 * r + u2 + k) := fun _ _ => rfl
  have hf1 : ∀ r u2, f r (u2 + 1) = dfact (3 * r + u2 + (k + 1)) := fun r u2 => by
    dsimp [f]; congr 1; omega
  have hf2 : ∀ r u2, f r (u2 + 2) = dfact (3 * r + u2 + (k + 2)) := fun r u2 => by
    dsimp [f]; congr 1; omega
  have hf3 : ∀ r u2, f (r + 1) u2 = dfact (3 * r + u2 + (k + 3)) := fun r u2 => by
    dsimp [f]; congr 1; omega
  simp only [hf2, hf1, hf3, hf0]
  change (if 1 ≤ m then (1 / 3) * bHat (m - 1) k else 0) +
    ((-1 / 2) * bHat m (k + 1) + (if 1 ≤ m then (-1 / 2) * bHat (m - 1) (k + 2) else 0)) +
    (1 / 6) * bHat m (k + 3) = _
  split_ifs <;> ring

lemma bHat_eq2 (m k : ℕ) :
    bHat m (k + 1) =
    (if 1 ≤ k then (k : ℚ) * bHat m (k - 1) else 0) +
    (if 1 ≤ m then (1 / 2) * bHat (m - 1) (k + 2) - (1 / 2) * bHat (m - 1) k else 0) +
    (if 2 ≤ m then (-1 / 2) * bHat (m - 2) (k + 1) else 0) := by
  have hstep : ∀ N : ℕ, dfact (N + 1) = if 1 ≤ N then (N : ℚ) * dfact (N - 1) else 0 := by
    intro N
    cases N with
    | zero => simp [dfact]
    | succ N =>
      simp only [show 1 ≤ N + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [dfact]
  have h1 : bHat m (k + 1) =
      ∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
        (3 * ((m - u3 - u2 : ℕ) : ℚ) + (u2 : ℚ) + (k : ℚ)) *
          w3 u3 * w2 u2 * wr (m - u3 - u2) *
          (if 1 ≤ 3 * (m - u3 - u2) + u2 + k then dfact (3 * (m - u3 - u2) + u2 + k - 1) else 0) := by
    unfold bHat
    refine Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun u2 _ => ?_
    have harg : 3 * (m - u3 - u2) + u2 + (k + 1) = (3 * (m - u3 - u2) + u2 + k) + 1 := by omega
    rw [harg, hstep]
    split_ifs with h
    · push_cast; ring
    · have h0 : 3 * (m - u3 - u2) + u2 + k = 0 := by omega
      have hb : u2 = 0 := by omega
      have hc : k = 0 := by omega
      simp [hb, hc]
  rw [h1]
  have hsplit :
      (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
        (3 * ((m - u3 - u2 : ℕ) : ℚ) + (u2 : ℚ) + (k : ℚ)) *
          w3 u3 * w2 u2 * wr (m - u3 - u2) *
          (if 1 ≤ 3 * (m - u3 - u2) + u2 + k then dfact (3 * (m - u3 - u2) + u2 + k - 1) else 0)) =
      3 * (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
        ((m - u3 - u2 : ℕ) : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2) *
          (if 1 ≤ 3 * (m - u3 - u2) + u2 + k then dfact (3 * (m - u3 - u2) + u2 + k - 1) else 0)) +
      (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
        (u2 : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2) *
          (if 1 ≤ 3 * (m - u3 - u2) + u2 + k then dfact (3 * (m - u3 - u2) + u2 + k - 1) else 0)) +
      (k : ℚ) * (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
        w3 u3 * w2 u2 * wr (m - u3 - u2) *
          (if 1 ≤ 3 * (m - u3 - u2) + u2 + k then dfact (3 * (m - u3 - u2) + u2 + k - 1) else 0)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun u2 _ => by ring
  rw [hsplit]
  let f : ℕ → ℕ → ℚ := fun r u2 => if 1 ≤ 3 * r + u2 + k then dfact (3 * r + u2 + k - 1) else 0
  change 3 * (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
      ((m - u3 - u2 : ℕ) : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2) * f (m - u3 - u2) u2) +
    (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
      (u2 : ℚ) * w3 u3 * w2 u2 * wr (m - u3 - u2) * f (m - u3 - u2) u2) +
    (k : ℚ) * (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
      w3 u3 * w2 u2 * wr (m - u3 - u2) * f (m - u3 - u2) u2) = _
  rw [sum_r_shift, sum_u2_shift]
  have hf_r : ∀ r u2, f (r + 1) u2 = dfact (3 * r + u2 + (k + 2)) := fun r u2 => by
    dsimp [f]
    rw [if_pos (by omega)]
    congr 1; omega
  have hf_u1 : ∀ r u2, f r (u2 + 1) = dfact (3 * r + u2 + k) := fun r u2 => by
    dsimp [f]
    rw [if_pos (by omega)]
    congr 1; omega
  have hf_u2 : ∀ r u2, f r (u2 + 2) = dfact (3 * r + u2 + (k + 1)) := fun r u2 => by
    dsimp [f]
    rw [if_pos (by omega)]
    congr 1; omega
  have hk_term : (k : ℚ) * (∑ u3 ∈ Finset.range (m + 1), ∑ u2 ∈ Finset.range (m + 1 - u3),
      w3 u3 * w2 u2 * wr (m - u3 - u2) * f (m - u3 - u2) u2) =
      if 1 ≤ k then (k : ℚ) * bHat m (k - 1) else 0 := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      congr 1
  rw [hk_term]
  simp only [hf_u2, hf_r, hf_u1]
  change 3 * (if 1 ≤ m then (1 / 6) * bHat (m - 1) (k + 2) else 0) +
    ((if 1 ≤ m then (-1 / 2) * bHat (m - 1) k else 0) +
     (if 2 ≤ m then (-1 / 2) * bHat (m - 2) (k + 1) else 0)) +
    (if 1 ≤ k then (k : ℚ) * bHat m (k - 1) else 0) = _
  split_ifs <;> ring

lemma bZ_eq1 (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    6 * bZ (m + 1) k - bZ m (k + 3) + 3 * bZ m (k + 1) -
      2 * (m : ℚ) * bZ (m - 1) k + 3 * (m : ℚ) * bZ (m - 1) (k + 2) = 0 := by
  lift m to ℕ using hm
  lift k to ℕ using hk
  have h1 := bHat_eq1 m k
  have hmul : (6 : ℚ) * (m.factorial : ℚ) * (((m + 1 : ℕ) : ℚ) * bHat (m + 1) k) =
      6 * (m.factorial : ℚ) * ((1 / 6) * bHat m (k + 3) - (1 / 2) * bHat m (k + 1) +
        (if 1 ≤ m then (1 / 3) * bHat (m - 1) k - (1 / 2) * bHat (m - 1) (k + 2) else 0)) := by
    rw [h1]
  have hbm1 : bZ ((m : ℤ) + 1) k = ((m + 1).factorial : ℚ) * bHat (m + 1) k := by
    unfold bZ b
    rw [if_pos ⟨by omega, by omega⟩]
    congr 1 <;> omega
  have hbm0 : ∀ j : ℕ, bZ (m : ℤ) ((k : ℤ) + j) = (m.factorial : ℚ) * bHat m (k + j) := fun j => by
    unfold bZ b
    rw [if_pos ⟨by omega, by omega⟩]
    congr 1 <;> omega
  have hbmm1 : ∀ j : ℕ, ((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) ((k : ℤ) + j) =
      if 1 ≤ m then (m.factorial : ℚ) * bHat (m - 1) (k + j) else 0 := fun j => by
    cases m with
    | zero => simp
    | succ m =>
      simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      unfold bZ b
      rw [if_pos ⟨by omega, by omega⟩]
      have hto : ((m + 1 : ℕ) - 1 : ℤ).toNat = m := by omega
      have htk : ((k : ℤ) + j).toNat = k + j := by omega
      rw [hto, htk, Nat.factorial_succ]
      push_cast; ring
  have hbm0_3 := hbm0 3
  have hbm0_1 := hbm0 1
  have hz0 := hbmm1 0
  have hz2 := hbmm1 2
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at hbm0_3 hbm0_1 hz0 hz2
  rw [hbm1, hbm0_3, hbm0_1]
  have heq : 6 * (((m + 1).factorial : ℚ) * bHat (m + 1) k) -
      (m.factorial : ℚ) * bHat m (k + 3) + 3 * ((m.factorial : ℚ) * bHat m (k + 1)) -
      2 * ((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) k +
      3 * ((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) ((k : ℤ) + 2) =
      6 * ((m.factorial : ℚ) * (((m + 1 : ℕ) : ℚ) * bHat (m + 1) k)) -
      (m.factorial : ℚ) * bHat m (k + 3) + 3 * ((m.factorial : ℚ) * bHat m (k + 1)) -
      2 * (((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) k) +
      3 * (((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) ((k : ℤ) + 2)) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [heq, hz0, hz2, h1]
  split_ifs <;> ring

lemma bZ_eq2 (m k : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ k) :
    2 * bZ m (k + 1) - 2 * (k : ℚ) * bZ m (k - 1) -
      (m : ℚ) * bZ (m - 1) (k + 2) + (m : ℚ) * bZ (m - 1) k +
      (m : ℚ) * ((m : ℚ) - 1) * bZ (m - 2) (k + 1) = 0 := by
  lift m to ℕ using hm
  lift k to ℕ using hk
  have h2 := bHat_eq2 m k
  have hbm0 : bZ (m : ℤ) ((k : ℤ) + 1) = (m.factorial : ℚ) * bHat m (k + 1) := by
    unfold bZ b
    rw [if_pos ⟨by omega, by omega⟩]
    congr 1 <;> omega
  have hbmk : ((k : ℤ) : ℚ) * bZ (m : ℤ) ((k : ℤ) - 1) =
      if 1 ≤ k then (k : ℚ) * (m.factorial : ℚ) * bHat m (k - 1) else 0 := by
    cases k with
    | zero => simp
    | succ k =>
      simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      unfold bZ b
      rw [if_pos ⟨by omega, by omega⟩]
      have htk : ((k + 1 : ℕ) - 1 : ℤ).toNat = k := by omega
      rw [Int.toNat_natCast, htk]; push_cast; ring
  have hbmm1 : ∀ j : ℕ, ((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) ((k : ℤ) + j) =
      if 1 ≤ m then (m.factorial : ℚ) * bHat (m - 1) (k + j) else 0 := fun j => by
    cases m with
    | zero => simp
    | succ m =>
      simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
      unfold bZ b
      rw [if_pos ⟨by omega, by omega⟩]
      have hto : ((m + 1 : ℕ) - 1 : ℤ).toNat = m := by omega
      have htk : ((k : ℤ) + j).toNat = k + j := by omega
      rw [hto, htk, Nat.factorial_succ]; push_cast; ring
  have hbmm2 : ((m : ℤ) : ℚ) * (((m : ℤ) : ℚ) - 1) * bZ ((m : ℤ) - 2) ((k : ℤ) + 1) =
      if 2 ≤ m then (m.factorial : ℚ) * bHat (m - 2) (k + 1) else 0 := by
    cases m with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ m =>
        simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega]
        unfold bZ b
        rw [if_pos ⟨by omega, by omega⟩]
        have hto : ((m + 1 + 1 : ℕ) - 2 : ℤ).toNat = m := by omega
        have htk : ((k : ℤ) + 1).toNat = k + 1 := by omega
        rw [hto, htk, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hz0 := hbmm1 0
  have hz2 := hbmm1 2
  simp only [Nat.cast_zero, add_zero, Nat.cast_ofNat] at hz0 hz2
  have heq : 2 * bZ (m : ℤ) ((k : ℤ) + 1) - 2 * ((k : ℤ) : ℚ) * bZ (m : ℤ) ((k : ℤ) - 1) -
      ((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) ((k : ℤ) + 2) +
      ((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) k +
      ((m : ℤ) : ℚ) * (((m : ℤ) : ℚ) - 1) * bZ ((m : ℤ) - 2) ((k : ℤ) + 1) =
      2 * bZ (m : ℤ) ((k : ℤ) + 1) - 2 * (((k : ℤ) : ℚ) * bZ (m : ℤ) ((k : ℤ) - 1)) -
      (((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) ((k : ℤ) + 2)) +
      (((m : ℤ) : ℚ) * bZ ((m : ℤ) - 1) k) +
      (((m : ℤ) : ℚ) * (((m : ℤ) : ℚ) - 1) * bZ ((m : ℤ) - 2) ((k : ℤ) + 1)) := by ring
  rw [heq, hbm0, hbmk, hz0, hz2, hbmm2, h2]
  split_ifs <;> ring

def u (m s : ℤ) : ℚ := bZ m (m + 2 * s)

lemma u_eq1 (m s : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ m + 2 * s + 1) :
    6 * u (m + 1) s - u m (s + 2) + 3 * u m (s + 1) -
      2 * (m : ℚ) * u (m - 1) (s + 1) + 3 * (m : ℚ) * u (m - 1) (s + 2) = 0 := by
  have h := bZ_eq1 m (m + 2 * s + 1) hm hk
  unfold u
  convert h using 2 <;> ring_nf

lemma u_eq2 (m s : ℤ) (hm : 0 ≤ m) (hk : 0 ≤ m + 2 * s - 1) :
    2 * u m s - 2 * ((m + 2 * s - 1 : ℤ) : ℚ) * u m (s - 1) -
      (m : ℚ) * u (m - 1) (s + 1) + (m : ℚ) * u (m - 1) s +
      (m : ℚ) * ((m : ℚ) - 1) * u (m - 2) (s + 1) = 0 := by
  have h := bZ_eq2 m (m + 2 * s - 1) hm hk
  unfold u
  convert h using 2 <;> ring_nf

lemma u_kk_recurrence (k : ℕ) (hk : 1 ≤ k) :
    let n : ℚ := k
    let m : ℤ := (k : ℤ) - 1
    (556272 * n + 2374752 * n ^ 2 + 4257596 * n ^ 3 + 4192956 * n ^ 4 + 2487540 * n ^ 5 +
      912852 * n ^ 6 + 202848 * n ^ 7 + 25008 * n ^ 8 + 1312 * n ^ 9) * u m 1 +
    (-1777428 - 7823982 * n - 14488718 * n ^ 2 - 14742426 * n ^ 3 - 9024534 * n ^ 4 -
      3408888 * n ^ 5 - 777432 * n ^ 6 - 98064 * n ^ 7 - 5248 * n ^ 8) * u (m + 1) 1 +
    (-16398432 - 64246272 * n - 106391128 * n ^ 2 - 97537832 * n ^ 3 - 54281896 * n ^ 4 -
      18817592 * n ^ 5 - 3975136 * n ^ 6 - 468512 * n ^ 7 - 23616 * n ^ 8) * u (m + 2) 1 +
    (12660480 + 42269736 * n + 57711056 * n ^ 2 + 42001176 * n ^ 3 + 17686544 * n ^ 4 +
      4327008 * n ^ 5 + 571328 * n ^ 6 + 31488 * n ^ 7) * u (m + 3) 1 +
    (-2405808 - 6874284 * n - 7613420 * n ^ 2 - 4201056 * n ^ 3 - 1226000 * n ^ 4 -
      180384 * n ^ 5 - 10496 * n ^ 6) * u (m + 4) 1 +
    (44604 + 107340 * n + 90528 * n ^ 2 + 31728 * n ^ 3 + 3936 * n ^ 4) * u (m + 5) 1 = 0 := by
  intro n m
  have e1 := u_eq1 m 2 (by omega) (by omega)
  have e2 := u_eq1 (m + 1) 0 (by omega) (by omega)
  have e3 := u_eq1 (m + 1) 1 (by omega) (by omega)
  have e4 := u_eq1 (m + 1) 2 (by omega) (by omega)
  have e5 := u_eq2 (m + 1) 2 (by omega) (by omega)
  have e6 := u_eq2 (m + 1) 3 (by omega) (by omega)
  have e7 := u_eq1 (m + 2) 1 (by omega) (by omega)
  have e8 := u_eq2 (m + 2) 1 (by omega) (by omega)
  have e9 := u_eq1 (m + 2) 2 (by omega) (by omega)
  have e10 := u_eq2 (m + 2) 2 (by omega) (by omega)
  have e11 := u_eq2 (m + 2) 3 (by omega) (by omega)
  have e12 := u_eq1 (m + 3) 1 (by omega) (by omega)
  have e13 := u_eq1 (m + 3) 2 (by omega) (by omega)
  have e14 := u_eq2 (m + 3) 2 (by omega) (by omega)
  have e15 := u_eq2 (m + 3) 3 (by omega) (by omega)
  have e16 := u_eq1 (m + 4) 1 (by omega) (by omega)
  have e17 := u_eq2 (m + 4) 2 (by omega) (by omega)
  have e18 := u_eq2 (m + 4) 3 (by omega) (by omega)
  have hm_cast : (m : ℚ) = n - 1 := by simp [m, n]
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega,
    show m + 1 - 2 = m - 1 by omega, show m + 2 - 2 = m by omega,
    show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 1 + 1 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega,
    show m + 3 + 1 = m + 4 by omega, show m + 4 + 1 = m + 5 by omega]
    at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  push_cast at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  rw [hm_cast] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18
  linear_combination
    (43818 * n + 174743 * n ^ 2 + 285327 * n ^ 3 + 246957 * n ^ 4 + 122427 * n ^ 5 +
      34812 * n ^ 6 + 5268 * n ^ 7 + 328 * n ^ 8) * e1 +
    (-278136 - 1187376 * n - 2128798 * n ^ 2 - 2096478 * n ^ 3 - 1243770 * n ^ 4 -
      456426 * n ^ 5 - 101424 * n ^ 6 - 12504 * n ^ 7 - 656 * n ^ 8) * e2 +
    (-581988 - 2601154 * n - 4897584 * n ^ 2 - 5071860 * n ^ 3 - 3161364 * n ^ 4 -
      1215906 * n ^ 5 - 282216 * n ^ 6 - 36200 * n ^ 7 - 1968 * n ^ 8) * e3 +
    (-162294 - 667193 * n - 1128641 * n ^ 2 - 1017019 * n ^ 3 - 527165 * n ^ 4 -
      157276 * n ^ 5 - 25028 * n ^ 6 - 1640 * n ^ 7) * e4 +
    (87636 + 349486 * n + 570654 * n ^ 2 + 493914 * n ^ 3 + 244854 * n ^ 4 +
      69624 * n ^ 5 + 10536 * n ^ 6 + 656 * n ^ 7) * e5 +
    (-131454 - 524229 * n - 855981 * n ^ 2 - 740871 * n ^ 3 - 367281 * n ^ 4 -
      104436 * n ^ 5 - 15804 * n ^ 6 - 984 * n ^ 7) * e6 +
    (974100 + 3355510 * n + 4754306 * n ^ 2 + 3608202 * n ^ 3 + 1590082 * n ^ 4 +
      408112 * n ^ 5 + 56616 * n ^ 6 + 3280 * n ^ 7) * e7 +
    (-417204 - 1572462 * n - 2406966 * n ^ 2 - 1941234 * n ^ 3 - 895038 * n ^ 4 -
      237120 * n ^ 5 - 33576 * n ^ 6 - 1968 * n ^ 7) * e8 +
    (140778 + 446229 * n + 563046 * n ^ 2 + 363251 * n ^ 3 + 126748 * n ^ 4 +
      22732 * n ^ 5 + 1640 * n ^ 6) * e9 +
    (1509012 + 5309550 * n + 7696574 * n ^ 2 + 5978882 * n ^ 3 + 2695734 * n ^ 4 +
      707056 * n ^ 5 + 100072 * n ^ 6 + 5904 * n ^ 7) * e10 +
    (399246 + 1252847 * n + 1562422 * n ^ 2 + 994721 * n ^ 3 + 341920 * n ^ 4 +
      60284 * n ^ 5 + 4264 * n ^ 6) * e11 +
    (-296892 - 848172 * n - 939412 * n ^ 2 - 518660 * n ^ 3 - 151600 * n ^ 4 -
      22384 * n ^ 5 - 1312 * n ^ 6) * e12 +
    (-11151 - 30552 * n - 31577 * n ^ 2 - 15476 * n ^ 3 - 3628 * n ^ 4 - 328 * n ^ 5) * e13 +
    (-681588 - 2077350 * n - 2503052 * n ^ 2 - 1534586 * n ^ 3 - 507688 * n ^ 4 -
      86296 * n ^ 5 - 5904 * n ^ 6) * e14 +
    (-92691 - 249024 * n - 250717 * n ^ 2 - 118796 * n ^ 3 - 26708 * n ^ 4 -
      2296 * n ^ 5) * e15 +
    (7434 + 17890 * n + 15088 * n ^ 2 + 5288 * n ^ 3 + 656 * n ^ 4) * e16 +
    (52038 + 140098 * n + 141396 * n ^ 2 + 67192 * n ^ 3 + 15168 * n ^ 4 + 1312 * n ^ 5) * e17 +
    (3717 + 8945 * n + 7544 * n ^ 2 + 2644 * n ^ 3 + 328 * n ^ 4) * e18

lemma choose_step (k : ℕ) (hk : 1 ≤ k) :
    (Nat.choose (2 * (k + 1)) k : ℚ) =
      (2 * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) / ((k : ℚ) * ((k : ℚ) + 2)) *
        (Nat.choose (2 * k) (k - 1) : ℚ) := by
  have h1 : (Nat.choose (2 * k) (k - 1) : ℚ) * ((k - 1).factorial : ℚ) * ((k + 1).factorial : ℚ) =
      ((2 * k).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ 2 * k by omega)
    rw [show 2 * k - (k - 1) = k + 1 by omega] at this
    exact_mod_cast this
  have h2 : (Nat.choose (2 * (k + 1)) k : ℚ) * (k.factorial : ℚ) * ((k + 2).factorial : ℚ) =
      ((2 * (k + 1)).factorial : ℚ) := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * (k + 1) by omega)
    rw [show 2 * (k + 1) - k = k + 2 by omega] at this
    exact_mod_cast this
  have hk_fact : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    cases k with
    | zero => omega
    | succ k' => simp [Nat.factorial_succ]
  have hk2_fact : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2k_fact : ((2 * (k + 1)).factorial : ℚ) =
      (2 * ((k : ℚ) + 1)) * (2 * (k : ℚ) + 1) * ((2 * k).factorial : ℚ) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hne1 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne4 : ((k : ℚ) + 2) ≠ 0 := by positivity
  rw [hk_fact, hk2_fact, h2k_fact] at h2
  rw [← h1] at h2
  field_simp
  have h3 : (Nat.choose (2 * (k + 1)) k : ℚ) * ((k : ℚ) * ((k : ℚ) + 2)) *
      (((k - 1).factorial : ℚ) * ((k + 1).factorial : ℚ)) =
      2 * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1) * (Nat.choose (2 * k) (k - 1) : ℚ) *
      (((k - 1).factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
    linear_combination h2
  have hprod : ((k - 1).factorial : ℚ) * ((k + 1).factorial : ℚ) ≠ 0 := mul_ne_zero hne1 hne2
  exact mul_right_cancel₀ hprod (by linear_combination h3)

lemma recurrence_of_formula (ha : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (Nat.choose (2 * n) (n - 1) : ℚ) * b (n - 1) (n + 1))
    (k : ℕ) (hk : 1 ≤ k) : recurrence k := by
  unfold recurrence
  dsimp only
  suffices hq :
      32 * (1 + (k : ℚ)) * (2 + (k : ℚ)) * (1 + 2 * (k : ℚ)) * (3 + 2 * (k : ℚ)) *
        (5 + 2 * (k : ℚ)) * (7 + 2 * (k : ℚ)) * (9 + 2 * (k : ℚ)) *
        (11589 + 10844 * (k : ℚ) + 3300 * (k : ℚ) ^ 2 + 328 * (k : ℚ) ^ 3) * (a k : ℚ) -
      8 * (2 + (k : ℚ)) * (3 + 2 * (k : ℚ)) * (5 + 2 * (k : ℚ)) * (7 + 2 * (k : ℚ)) *
        (9 + 2 * (k : ℚ)) *
        (148119 + 232328 * (k : ℚ) + 129460 * (k : ℚ) ^ 2 + 30664 * (k : ℚ) ^ 3 +
          2624 * (k : ℚ) ^ 4) * (a (k + 1) : ℚ) -
      16 * (3 + (k : ℚ)) * (5 + 2 * (k : ℚ)) * (7 + 2 * (k : ℚ)) * (9 + 2 * (k : ℚ)) *
        (341634 + 712135 * (k : ℚ) + 569267 * (k : ℚ) ^ 2 + 219308 * (k : ℚ) ^ 3 +
          40852 * (k : ℚ) ^ 4 + 2952 * (k : ℚ) ^ 5) * (a (k + 2) : ℚ) +
      8 * (4 + (k : ℚ)) * (7 + 2 * (k : ℚ)) * (9 + 2 * (k : ℚ)) *
        (527520 + 1057879 * (k : ℚ) + 818282 * (k : ℚ) ^ 2 + 306380 * (k : ℚ) ^ 3 +
          55672 * (k : ℚ) ^ 4 + 3936 * (k : ℚ) ^ 5) * (a (k + 3) : ℚ) -
      2 * (5 + (k : ℚ)) * (9 + 2 * (k : ℚ)) *
        (601452 + 1117119 * (k : ℚ) + 786236 * (k : ℚ) ^ 2 + 264028 * (k : ℚ) ^ 3 +
          42472 * (k : ℚ) ^ 4 + 2624 * (k : ℚ) ^ 5) * (a (k + 4) : ℚ) +
      3 * (4 + (k : ℚ)) * (6 + (k : ℚ)) *
        (3717 + 5228 * (k : ℚ) + 2316 * (k : ℚ) ^ 2 + 328 * (k : ℚ) ^ 3) * (a (k + 5) : ℚ) = 0 by
    exact_mod_cast hq
  have ha0 := ha k (by omega)
  have ha1 := ha (k + 1) (by omega)
  have ha2 := ha (k + 2) (by omega)
  have ha3 := ha (k + 3) (by omega)
  have ha4 := ha (k + 4) (by omega)
  have ha5 := ha (k + 5) (by omega)
  have hc1 := choose_step k (by omega)
  have hc2 := choose_step (k + 1) (by omega)
  have hc3 := choose_step (k + 2) (by omega)
  have hc4 := choose_step (k + 3) (by omega)
  have hc5 := choose_step (k + 4) (by omega)
  have hu := u_kk_recurrence k hk
  have hu_eq : ∀ j : ℕ, u ((k : ℤ) - 1 + j) 1 = b (k + j - 1) (k + j + 1) := fun j => by
    unfold u bZ
    rw [if_pos ⟨by omega, by omega⟩]
    congr 1 <;> omega
  have hu0 := hu_eq 0
  have hu1 := hu_eq 1
  have hu2 := hu_eq 2
  have hu3 := hu_eq 3
  have hu4 := hu_eq 4
  have hu5 := hu_eq 5
  simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat] at hu0 hu1 hu2 hu3 hu4 hu5
  dsimp only at hu
  rw [hu0, hu1, hu2, hu3, hu4, hu5] at hu
  rw [ha0, ha1, ha2, ha3, ha4, ha5]
  simp only [show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega,
    show k + 3 - 1 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega,
    show k + 5 - 1 = k + 4 by omega,
    show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
    show k + 3 + 1 = k + 4 by omega, show k + 4 + 1 = k + 5 by omega,
    show k + 5 + 1 = k + 6 by omega] at hc2 hc3 hc4 hc5 ⊢
  have hne0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hne2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have hne3 : ((k : ℚ) + 3) ≠ 0 := by positivity
  have hne4 : ((k : ℚ) + 4) ≠ 0 := by positivity
  have hne5 : ((k : ℚ) + 5) ≠ 0 := by positivity
  have hne6 : ((k : ℚ) + 6) ≠ 0 := by positivity
  have hr2 : (Nat.choose (2 * (k + 2)) (k + 1) : ℚ) =
      4 * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) / ((k : ℚ) * ((k : ℚ) + 3)) *
        (Nat.choose (2 * k) (k - 1) : ℚ) := by
    rw [hc2, hc1]; push_cast; field_simp; ring
  have hr3 : (Nat.choose (2 * (k + 3)) (k + 2) : ℚ) =
      8 * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 5) /
        ((k : ℚ) * ((k : ℚ) + 2) * ((k : ℚ) + 4)) *
        (Nat.choose (2 * k) (k - 1) : ℚ) := by
    rw [hc3, hr2]; push_cast; field_simp; ring
  have hr4 : (Nat.choose (2 * (k + 4)) (k + 3) : ℚ) =
      16 * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 5) * (2 * (k : ℚ) + 7) /
        ((k : ℚ) * ((k : ℚ) + 2) * ((k : ℚ) + 3) * ((k : ℚ) + 5)) *
        (Nat.choose (2 * k) (k - 1) : ℚ) := by
    rw [hc4, hr3]; push_cast; field_simp; ring
  have hr5 : (Nat.choose (2 * (k + 5)) (k + 4) : ℚ) =
      32 * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 5) * (2 * (k : ℚ) + 7) *
        (2 * (k : ℚ) + 9) /
        ((k : ℚ) * ((k : ℚ) + 2) * ((k : ℚ) + 3) * ((k : ℚ) + 4) * ((k : ℚ) + 6)) *
        (Nat.choose (2 * k) (k - 1) : ℚ) := by
    rw [hc5, hr4]; push_cast; field_simp; ring
  rw [hr5, hr4, hr3, hr2, hc1]
  have hkk :
      (556272 * (k : ℚ) + 2374752 * (k : ℚ) ^ 2 + 4257596 * (k : ℚ) ^ 3 + 4192956 * (k : ℚ) ^ 4 +
        2487540 * (k : ℚ) ^ 5 + 912852 * (k : ℚ) ^ 6 + 202848 * (k : ℚ) ^ 7 + 25008 * (k : ℚ) ^ 8 +
        1312 * (k : ℚ) ^ 9) * b (k - 1) (k + 1) +
      (-1777428 - 7823982 * (k : ℚ) - 14488718 * (k : ℚ) ^ 2 - 14742426 * (k : ℚ) ^ 3 -
        9024534 * (k : ℚ) ^ 4 - 3408888 * (k : ℚ) ^ 5 - 777432 * (k : ℚ) ^ 6 - 98064 * (k : ℚ) ^ 7 -
        5248 * (k : ℚ) ^ 8) * b k (k + 2) +
      (-16398432 - 64246272 * (k : ℚ) - 106391128 * (k : ℚ) ^ 2 - 97537832 * (k : ℚ) ^ 3 -
        54281896 * (k : ℚ) ^ 4 - 18817592 * (k : ℚ) ^ 5 - 3975136 * (k : ℚ) ^ 6 -
        468512 * (k : ℚ) ^ 7 - 23616 * (k : ℚ) ^ 8) * b (k + 1) (k + 3) +
      (12660480 + 42269736 * (k : ℚ) + 57711056 * (k : ℚ) ^ 2 + 42001176 * (k : ℚ) ^ 3 +
        17686544 * (k : ℚ) ^ 4 + 4327008 * (k : ℚ) ^ 5 + 571328 * (k : ℚ) ^ 6 +
        31488 * (k : ℚ) ^ 7) * b (k + 2) (k + 4) +
      (-2405808 - 6874284 * (k : ℚ) - 7613420 * (k : ℚ) ^ 2 - 4201056 * (k : ℚ) ^ 3 -
        1226000 * (k : ℚ) ^ 4 - 180384 * (k : ℚ) ^ 5 - 10496 * (k : ℚ) ^ 6) * b (k + 3) (k + 5) +
      (44604 + 107340 * (k : ℚ) + 90528 * (k : ℚ) ^ 2 + 31728 * (k : ℚ) ^ 3 +
        3936 * (k : ℚ) ^ 4) * b (k + 4) (k + 6) = 0 := by
    simpa only [show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega,
      show k + 5 - 1 = k + 4 by omega,
      show k + 1 + 1 = k + 2 by omega, show k + 2 + 1 = k + 3 by omega,
      show k + 3 + 1 = k + 4 by omega, show k + 4 + 1 = k + 5 by omega,
      show k + 5 + 1 = k + 6 by omega] using hu
  calc _ = 8 * (1 + 2 * (k : ℚ)) * (3 + 2 * (k : ℚ)) * (5 + 2 * (k : ℚ)) * (7 + 2 * (k : ℚ)) *
        (9 + 2 * (k : ℚ)) * (Nat.choose (2 * k) (k - 1) : ℚ) /
        ((k : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3)) *
        ((556272 * (k : ℚ) + 2374752 * (k : ℚ) ^ 2 + 4257596 * (k : ℚ) ^ 3 + 4192956 * (k : ℚ) ^ 4 +
          2487540 * (k : ℚ) ^ 5 + 912852 * (k : ℚ) ^ 6 + 202848 * (k : ℚ) ^ 7 + 25008 * (k : ℚ) ^ 8 +
          1312 * (k : ℚ) ^ 9) * b (k - 1) (k + 1) +
        (-1777428 - 7823982 * (k : ℚ) - 14488718 * (k : ℚ) ^ 2 - 14742426 * (k : ℚ) ^ 3 -
          9024534 * (k : ℚ) ^ 4 - 3408888 * (k : ℚ) ^ 5 - 777432 * (k : ℚ) ^ 6 - 98064 * (k : ℚ) ^ 7 -
          5248 * (k : ℚ) ^ 8) * b k (k + 2) +
        (-16398432 - 64246272 * (k : ℚ) - 106391128 * (k : ℚ) ^ 2 - 97537832 * (k : ℚ) ^ 3 -
          54281896 * (k : ℚ) ^ 4 - 18817592 * (k : ℚ) ^ 5 - 3975136 * (k : ℚ) ^ 6 -
          468512 * (k : ℚ) ^ 7 - 23616 * (k : ℚ) ^ 8) * b (k + 1) (k + 3) +
        (12660480 + 42269736 * (k : ℚ) + 57711056 * (k : ℚ) ^ 2 + 42001176 * (k : ℚ) ^ 3 +
          17686544 * (k : ℚ) ^ 4 + 4327008 * (k : ℚ) ^ 5 + 571328 * (k : ℚ) ^ 6 +
          31488 * (k : ℚ) ^ 7) * b (k + 2) (k + 4) +
        (-2405808 - 6874284 * (k : ℚ) - 7613420 * (k : ℚ) ^ 2 - 4201056 * (k : ℚ) ^ 3 -
          1226000 * (k : ℚ) ^ 4 - 180384 * (k : ℚ) ^ 5 - 10496 * (k : ℚ) ^ 6) * b (k + 3) (k + 5) +
        (44604 + 107340 * (k : ℚ) + 90528 * (k : ℚ) ^ 2 + 31728 * (k : ℚ) ^ 3 +
          3936 * (k : ℚ) ^ 4) * b (k + 4) (k + 6)) := by field_simp; ring
    _ = 8 * (1 + 2 * (k : ℚ)) * (3 + 2 * (k : ℚ)) * (5 + 2 * (k : ℚ)) * (7 + 2 * (k : ℚ)) *
        (9 + 2 * (k : ℚ)) * (Nat.choose (2 * k) (k - 1) : ℚ) /
        ((k : ℚ) * ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3)) * 0 := by rw [hkk]
    _ = 0 := mul_zero _

/-! ### Part 3: Kotesovec asymptotic via dominated convergence and Stirling -/

lemma w3_even (t : ℕ) : w3 (2 * t) = 1 / ((t.factorial : ℚ) * 6 ^ t) := by
  induction t with
  | zero => unfold w3 P3; norm_num
  | succ t ih =>
    have h := w3_mul_succ_succ (2 * t)
    rw [show 2 * (t + 1) = 2 * t + 2 by omega]
    have hne : ((2 * t + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hw : w3 (2 * t + 2) = (1 / 3) * w3 (2 * t) / ((2 * t + 2 : ℕ) : ℚ) := by
      rw [← h]; field_simp
    rw [hw, ih, Nat.factorial_succ, pow_succ]
    push_cast
    have h1 : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have h2 : (6 : ℚ) ^ t ≠ 0 := by positivity
    have h3 : ((t : ℚ) + 1) ≠ 0 := by positivity
    field_simp; ring

lemma w3_odd (t : ℕ) : w3 (2 * t + 1) = 0 := by
  induction t with
  | zero => unfold w3 P3; norm_num
  | succ t ih =>
    have h := w3_mul_succ_succ (2 * t + 1)
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega]
    rw [ih, mul_zero] at h
    have hne : (((2 * t + 1) + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hne

def w2Sum (u : ℕ) : ℚ :=
  ∑ d ∈ Finset.range (u / 2 + 1),
    ((-1 / 4 : ℚ) ^ d / (d.factorial : ℚ)) *
    ((-1 / 2 : ℚ) ^ (u - 2 * d) / ((u - 2 * d).factorial : ℚ))

lemma w2Sum_recurrence (u : ℕ) :
    ((u + 2 : ℕ) : ℚ) * w2Sum (u + 2) = (-1 / 2) * w2Sum (u + 1) - (1 / 2) * w2Sum u := by
  have hsplit : ((u + 2 : ℕ) : ℚ) * w2Sum (u + 2) =
      (∑ d ∈ Finset.range ((u + 2) / 2 + 1),
        (2 * (d : ℚ)) * (((-1 / 4 : ℚ) ^ d / (d.factorial : ℚ)) *
          ((-1 / 2 : ℚ) ^ (u + 2 - 2 * d) / ((u + 2 - 2 * d).factorial : ℚ)))) +
      (∑ d ∈ Finset.range ((u + 2) / 2 + 1),
        ((u + 2 - 2 * d : ℕ) : ℚ) * (((-1 / 4 : ℚ) ^ d / (d.factorial : ℚ)) *
          ((-1 / 2 : ℚ) ^ (u + 2 - 2 * d) / ((u + 2 - 2 * d).factorial : ℚ)))) := by
    unfold w2Sum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_le : 2 * d ≤ u + 2 := by have := Finset.mem_range.mp hd; omega
    have hnat : 2 * d + (u + 2 - 2 * d) = u + 2 := by omega
    have hcast : 2 * (d : ℚ) + ((u + 2 - 2 * d : ℕ) : ℚ) = ((u + 2 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [← add_mul, hcast]
  rw [hsplit]
  have hpart1 :
      (∑ d ∈ Finset.range ((u + 2) / 2 + 1),
        (2 * (d : ℚ)) * (((-1 / 4 : ℚ) ^ d / (d.factorial : ℚ)) *
          ((-1 / 2 : ℚ) ^ (u + 2 - 2 * d) / ((u + 2 - 2 * d).factorial : ℚ)))) =
      (-1 / 2) * w2Sum u := by
    have hlen : (u + 2) / 2 + 1 = (u / 2 + 1) + 1 := by omega
    rw [hlen, Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    unfold w2Sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsub : u + 2 - 2 * (d + 1) = u - 2 * d := by omega
    rw [hsub, pow_succ, Nat.factorial_succ]
    push_cast
    have h1 : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have h2 : ((d : ℚ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have hpart2 :
      (∑ d ∈ Finset.range ((u + 2) / 2 + 1),
        ((u + 2 - 2 * d : ℕ) : ℚ) * (((-1 / 4 : ℚ) ^ d / (d.factorial : ℚ)) *
          ((-1 / 2 : ℚ) ^ (u + 2 - 2 * d) / ((u + 2 - 2 * d).factorial : ℚ)))) =
      (-1 / 2) * w2Sum (u + 1) := by
    by_cases hpar : Even u
    · obtain ⟨q, rfl⟩ := hpar
      have hlen1 : (q + q + 2) / 2 + 1 = (q + 1) + 1 := by omega
      have hlen2 : (q + q + 1) / 2 + 1 = q + 1 := by omega
      unfold w2Sum
      rw [hlen1, hlen2, Finset.sum_range_succ]
      have hlast : q + q + 2 - 2 * (q + 1) = 0 := by omega
      rw [hlast]; simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_lt : d < q + 1 := Finset.mem_range.mp hd
      have hsub : q + q + 2 - 2 * d = (q + q + 1 - 2 * d) + 1 := by omega
      rw [hsub, pow_succ, Nat.factorial_succ]
      push_cast
      have h1 : ((q + q + 1 - 2 * d).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((q + q + 1 - 2 * d : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    · rw [Nat.not_even_iff_odd] at hpar
      obtain ⟨q, rfl⟩ := hpar
      have hlen1 : (2 * q + 1 + 2) / 2 + 1 = q + 2 := by omega
      have hlen2 : (2 * q + 1 + 1) / 2 + 1 = q + 2 := by omega
      unfold w2Sum
      rw [hlen1, hlen2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_lt : d < q + 2 := Finset.mem_range.mp hd
      have hsub : 2 * q + 1 + 2 - 2 * d = (2 * q + 1 + 1 - 2 * d) + 1 := by omega
      rw [hsub, pow_succ, Nat.factorial_succ]
      push_cast
      have h1 : ((2 * q + 1 + 1 - 2 * d).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((2 * q + 1 + 1 - 2 * d : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      field_simp
  rw [hpart1, hpart2]; ring

lemma w2_eq_w2Sum (u : ℕ) : w2 u = w2Sum u := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    match u with
    | 0 => unfold w2 P2 w2Sum; norm_num
    | 1 => unfold w2 P2 w2Sum; norm_num
    | u + 2 =>
      have h1 := w2_mul_succ_succ u
      have h2 := w2Sum_recurrence u
      rw [ih (u + 1) (by omega), ih u (by omega)] at h1
      have hne : ((u + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma dfact_even_eq (N : ℕ) :
    dfact (2 * N) = ((2 * N).factorial : ℚ) / (2 ^ N * (N.factorial : ℚ)) := by
  induction N with
  | zero => simp [dfact]
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, dfact, ih,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have h1 : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have h2 : (2 : ℚ) ^ N ≠ 0 := by positivity
    have h3 : ((N : ℚ) + 1) ≠ 0 := by positivity
    field_simp; ring

lemma dfact_even_pos (N : ℕ) : (0 : ℝ) < (dfact (2 * N) : ℝ) := by
  rw [dfact_even_eq]
  push_cast
  positivity

lemma dfact_ratio_eq_inv_prod (N j : ℕ) (hj : j ≤ N) :
    (dfact (2 * (N - j)) : ℝ) / (dfact (2 * N) : ℝ) =
      (∏ i ∈ Finset.range j, (2 * (N : ℝ) - 1 - 2 * (i : ℝ)))⁻¹ := by
  induction j with
  | zero =>
    simp only [Nat.sub_zero, Finset.range_zero, Finset.prod_empty, inv_one]
    exact div_self (ne_of_gt (dfact_even_pos N))
  | succ j ih =>
    have hj' : j ≤ N := by omega
    have hstep : (dfact (2 * (N - j)) : ℝ) =
        (2 * (N : ℝ) - 1 - 2 * (j : ℝ)) * (dfact (2 * (N - (j + 1))) : ℝ) := by
      have harg : 2 * (N - j) = 2 * (N - (j + 1)) + 2 := by omega
      rw [harg, dfact]
      push_cast
      have hsub : ((N - (j + 1) : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]; ring
    have hfac_ne : (2 * (N : ℝ) - 1 - 2 * (j : ℝ)) ≠ 0 := by
      have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
      linarith
    have hprev := ih hj'
    rw [Finset.prod_range_succ, mul_inv, ← hprev, hstep]
    field_simp

noncomputable def T0 (n : ℕ) : ℝ :=
  (dfact (4 * n - 2) : ℝ) / (6 : ℝ) ^ (n - 1)

lemma T0_pos (n : ℕ) (hn : 1 ≤ n) : 0 < T0 n := by
  unfold T0
  have harg : 4 * n - 2 = 2 * (2 * n - 1) := by omega
  rw [harg]
  exact div_pos (dfact_even_pos (2 * n - 1)) (by positivity)

noncomputable def asympTerm (n : ℕ) (p : ℕ × ℕ × ℕ) : ℝ :=
  let t := p.1
  let d := p.2.1
  let l := p.2.2
  if 1 ≤ n ∧ 2 * t + 2 * d + l ≤ n - 1 then
    (((n - 1).descFactorial (2 * t + 2 * d + l) : ℕ) : ℝ) /
      ((t.factorial : ℝ) * (d.factorial : ℝ) * (l.factorial : ℝ)) *
      (1 / 6 : ℝ) ^ t * (-1 / 4 : ℝ) ^ d * (-1 / 2 : ℝ) ^ l *
      (6 : ℝ) ^ (2 * t + 2 * d + l) *
      ((dfact (4 * n - 2 - 2 * (3 * t + 2 * d + l)) : ℝ) / (dfact (4 * n - 2) : ℝ))
  else 0

noncomputable def asympLimit (p : ℕ × ℕ × ℕ) : ℝ :=
  if p.1 = 0 then
    ((-9 / 16 : ℝ) ^ p.2.1 / (p.2.1.factorial : ℝ)) *
    ((-3 / 4 : ℝ) ^ p.2.2 / (p.2.2.factorial : ℝ))
  else 0

noncomputable def asympBound (p : ℕ × ℕ × ℕ) : ℝ :=
  ((6 : ℝ) ^ p.1 / (p.1.factorial : ℝ)) *
  (((9 : ℝ) ^ p.2.1 / (p.2.1.factorial : ℝ)) *
   ((3 : ℝ) ^ p.2.2 / (p.2.2.factorial : ℝ)))

lemma descFactorial_mul_factorial (n k : ℕ) (h : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    have hfac : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ]
      rw [← hsub]
    calc (n - k) * n.descFactorial k * (n - (k + 1)).factorial
        = n.descFactorial k * ((n - k) * (n - (k + 1)).factorial) := by ring
      _ = n.descFactorial k * (n - k).factorial := by rw [← hfac]
      _ = n.factorial := ih (by omega)

lemma b_div_T0_eq_tsum (n : ℕ) (hn : 1 ≤ n) :
    (b (n - 1) (n + 1) : ℝ) / T0 n = ∑' p : ℕ × ℕ × ℕ, asympTerm n p := by
  let S : Finset (ℕ × ℕ × ℕ) :=
    Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)
  have hsupp : ∀ p : ℕ × ℕ × ℕ, p ∉ S → asympTerm n p = 0 := by
    intro ⟨t, d, l⟩ hp
    unfold asympTerm
    dsimp only
    rw [if_neg]
    intro ⟨_, hle⟩
    apply hp
    simp only [S, Finset.mem_product, Finset.mem_range]
    omega
  rw [tsum_eq_sum hsupp]
  -- Expand b (n - 1) (n + 1) using w3_even, w3_odd, w2_eq_w2Sum
  have hb_expand : (b (n - 1) (n + 1) : ℝ) / T0 n =
      ∑ t ∈ Finset.range n, ∑ d ∈ Finset.range n, ∑ l ∈ Finset.range n,
        asympTerm n (t, d, l) := by
    have hdf_ne : (dfact (4 * n - 2) : ℝ) ≠ 0 := by
      have harg : 4 * n - 2 = 2 * (2 * n - 1) := by omega
      rw [harg]; exact ne_of_gt (dfact_even_pos (2 * n - 1))
    -- First rewrite b (n - 1) (n + 1) in ℚ
    have hbQ : b (n - 1) (n + 1) =
        ∑ u3 ∈ Finset.range n, ∑ u2 ∈ Finset.range (n - u3),
          ((n - 1).factorial : ℚ) * w3 u3 * w2 u2 * wr (n - 1 - u3 - u2) *
            dfact (3 * (n - 1 - u3 - u2) + u2 + (n + 1)) := by
      unfold b bHat
      rw [show n - 1 + 1 = n by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u3 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u2 _ => by ring
    have hbQ2 : b (n - 1) (n + 1) =
        ∑ t ∈ Finset.range n,
          if 2 * t ≤ n - 1 then
            ∑ u2 ∈ Finset.range (n - 2 * t),
              ((n - 1).factorial : ℚ) * w3 (2 * t) * w2 u2 * wr (n - 1 - 2 * t - u2) *
                dfact (3 * (n - 1 - 2 * t - u2) + u2 + (n + 1))
          else 0 := by
      rw [hbQ]
      have hzero : ∀ u3 ∈ Finset.range n, Odd u3 →
          (∑ u2 ∈ Finset.range (n - u3),
            ((n - 1).factorial : ℚ) * w3 u3 * w2 u2 * wr (n - 1 - u3 - u2) *
              dfact (3 * (n - 1 - u3 - u2) + u2 + (n + 1))) = 0 := by
        intro u3 _ ⟨k, hk⟩
        rw [hk]
        simp [w3_odd]
      rw [← Finset.sum_filter_of_ne (p := Even)]
      · rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun u3 _ => u3 / 2) ?_ ?_ ?_ ?_
        · intro u3 hu3
          simp only [Finset.mem_filter, Finset.mem_range] at hu3 ⊢
          rcases hu3.2 with ⟨k, hk⟩
          omega
        · intro u1 hu1 u2 hu2 hdiv
          simp only [Finset.mem_filter, Finset.mem_range] at hu1 hu2
          rcases hu1.2 with ⟨k1, hk1⟩
          rcases hu2.2 with ⟨k2, hk2⟩
          omega
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          refine ⟨2 * t, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ⟨t, by omega⟩⟩
        · intro u3 hu3
          simp only [Finset.mem_filter, Finset.mem_range] at hu3
          rcases hu3.2 with ⟨k, hk⟩
          have heq : 2 * (u3 / 2) = u3 := by omega
          rw [heq]
      · intro u3 hu3 hne
        by_contra hnot
        rw [Nat.not_even_iff_odd] at hnot
        exact hne (hzero u3 hu3 hnot)
    -- Now expand w2 u2 = w2Sum u2 and reindex (u2, d) ↦ (d, l = u2 - 2*d)
    have hinner : ∀ t : ℕ, 2 * t ≤ n - 1 →
        (∑ u2 ∈ Finset.range (n - 2 * t),
          ((n - 1).factorial : ℚ) * w3 (2 * t) * w2 u2 * wr (n - 1 - 2 * t - u2) *
            dfact (3 * (n - 1 - 2 * t - u2) + u2 + (n + 1))) =
        ∑ d ∈ Finset.range n, ∑ l ∈ Finset.range n,
          if 2 * t + 2 * d + l ≤ n - 1 then
            ((n - 1).factorial : ℚ) * w3 (2 * t) *
              (((-1 / 4 : ℚ) ^ d / (d.factorial : ℚ)) * ((-1 / 2 : ℚ) ^ l / (l.factorial : ℚ))) *
              wr (n - 1 - 2 * t - 2 * d - l) *
              dfact (4 * n - 2 - 2 * (3 * t + 2 * d + l))
          else 0 := by
      intro t ht
      simp_rw [w2_eq_w2Sum, w2Sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_sigma']
      rw [← Finset.sum_product']
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - 2 * p.2)) ?_ ?_ ?_ ?_
      · intro ⟨u2, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ⟨u1, d1⟩ hp1 ⟨u2, d2⟩ hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
        rcases hp1 with ⟨hu1, hd1⟩
        rcases hp2 with ⟨hu2, hd2⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hd, hl⟩
        have h2d1 : 2 * d1 ≤ u1 := by omega
        have h2d2 : 2 * d2 ≤ u2 := by omega
        have hu : u1 = u2 := by omega
        subst hu; subst hd; rfl
      · intro ⟨d, l⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨2 * d + l, d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · ext <;> dsimp <;> omega
      · intro ⟨u2, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        dsimp only
        have hsub1 : n - 1 - 2 * t - u2 = n - 1 - 2 * t - 2 * d - (u2 - 2 * d) := by omega
        have hsub2 : 3 * (n - 1 - 2 * t - u2) + u2 + (n + 1) =
            4 * n - 2 - 2 * (3 * t + 2 * d + (u2 - 2 * d)) := by omega
        rw [hsub2, hsub1]
    rw [hbQ2]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : 2 * t ≤ n - 1
    · rw [if_pos ht, hinner t ht]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold asympTerm
      dsimp only
      by_cases htdl : 2 * t + 2 * d + l ≤ n - 1
      · rw [if_pos htdl, if_pos ⟨hn, htdl⟩]
        rw [w3_even t]
        unfold wr T0
        push_cast
        have hdesc : (((n - 1).descFactorial (2 * t + 2 * d + l) : ℕ) : ℝ) *
            ((n - 1 - 2 * t - 2 * d - l).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
          have := descFactorial_mul_factorial (n - 1) (2 * t + 2 * d + l) (by omega)
          rw [show n - 1 - (2 * t + 2 * d + l) = n - 1 - 2 * t - 2 * d - l by omega] at this
          exact_mod_cast this
        have hpow6 : (6 : ℝ) ^ (n - 1) =
            (6 : ℝ) ^ (n - 1 - 2 * t - 2 * d - l) * (6 : ℝ) ^ (2 * t + 2 * d + l) := by
          rw [← pow_add]
          congr 1; omega
        have h16 : (1 / 6 : ℝ) ^ t * (6 : ℝ) ^ t = 1 := by
          rw [← mul_pow]; norm_num
        have h1 : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
        have h2 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have h3 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        have h4 : ((n - 1 - 2 * t - 2 * d - l).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h5 : (6 : ℝ) ^ (n - 1 - 2 * t - 2 * d - l) ≠ 0 := by positivity
        have h6 : (6 : ℝ) ^ t ≠ 0 := by positivity
        rw [← hdesc, hpow6]
        field_simp
        linear_combination
          -(((n - 1).descFactorial (2 * t + 2 * d + l) : ℕ) : ℝ) *
            (dfact (4 * n - 2 - 2 * (3 * t + 2 * d + l)) : ℝ) * h16
      · rw [if_neg htdl, if_neg (by tauto)]
        simp
    · rw [if_neg ht]
      simp only [Rat.cast_zero, zero_div]
      symm
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun l _ => ?_
      unfold asympTerm
      dsimp only
      rw [if_neg (by omega)]
  rw [hb_expand]
  simp only [S, Finset.sum_product]

lemma norm_asympTerm_le (n : ℕ) (p : ℕ × ℕ × ℕ) :
    ‖asympTerm n p‖ ≤ asympBound p := by
  rcases p with ⟨t, d, l⟩
  unfold asympTerm asympBound
  dsimp only
  split_ifs with h
  · rcases h with ⟨hn, hle⟩
    set m := 2 * t + 2 * d + l
    set j := 3 * t + 2 * d + l
    have hj_le : j ≤ 2 * n - 1 := by omega
    have hdf_ratio : (dfact (4 * n - 2 - 2 * j) : ℝ) / (dfact (4 * n - 2) : ℝ) =
        (∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)))⁻¹ := by
      have h1 : 4 * n - 2 = 2 * (2 * n - 1) := by omega
      have h2 : 4 * n - 2 - 2 * j = 2 * ((2 * n - 1) - j) := by omega
      rw [h2, h1]
      exact dfact_ratio_eq_inv_prod (2 * n - 1) j hj_le
    rw [hdf_ratio]
    have hprod_ge : (n : ℝ) ^ j ≤
        ∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)) := by
      have hcard : (n : ℝ) ^ j = ∏ _i ∈ Finset.range j, (n : ℝ) := by
        simp
      rw [hcard]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
      have hi_lt : i < j := Finset.mem_range.mp hi
      have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]
      have hnat : n + 2 * i + 3 ≤ 4 * n := by omega
      have hreal : (n : ℝ) + 2 * (i : ℝ) + 3 ≤ 4 * (n : ℝ) := by exact_mod_cast hnat
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hprod_pos : 0 < ∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)) :=
      lt_of_lt_of_le (by positivity) hprod_ge
    have hinv_le : (∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)))⁻¹ ≤
        ((n : ℝ) ^ j)⁻¹ := inv_anti₀ (by positivity) hprod_ge
    have hdesc_le : (((n - 1).descFactorial m : ℕ) : ℝ) ≤ (n : ℝ) ^ m := by
      exact_mod_cast le_trans (Nat.descFactorial_le_pow (n - 1) m) (Nat.pow_le_pow_left (by omega) m)
    rw [Real.norm_eq_abs]
    simp only [abs_mul, abs_div, abs_pow, abs_inv, abs_of_pos hprod_pos]
    have habs_nat : ∀ k : ℕ, |(k : ℝ)| = (k : ℝ) := fun k => abs_of_nonneg (Nat.cast_nonneg k)
    simp only [habs_nat]
    have h1 : |(1 : ℝ) / 6| = 1 / 6 := by norm_num
    have h2 : |(-1 : ℝ) / 4| = 1 / 4 := by norm_num
    have h3 : |(-1 : ℝ) / 2| = 1 / 2 := by norm_num
    have h4 : |(6 : ℝ)| = 6 := by norm_num
    have h1' : |(1 : ℝ)| = 1 := by norm_num
    have h2' : |(-1 : ℝ)| = 1 := by norm_num
    have h3' : |(4 : ℝ)| = 4 := by norm_num
    have h4' : |(2 : ℝ)| = 2 := by norm_num
    rw [h1', h2', h3', h4', h4]
    have hconst : (1 / 6 : ℝ) ^ t * (1 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ l * (6 : ℝ) ^ m =
        (6 : ℝ) ^ t * (9 : ℝ) ^ d * (3 : ℝ) ^ l := by
      have hm : m = 2 * t + 2 * d + l := rfl
      rw [hm, pow_add, pow_add, pow_mul, pow_mul]
      have ht : (1 / 6 : ℝ) ^ t * ((6 : ℝ) ^ 2) ^ t = (6 : ℝ) ^ t := by rw [← mul_pow]; norm_num
      have hd : (1 / 4 : ℝ) ^ d * ((6 : ℝ) ^ 2) ^ d = (9 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      have hl : (1 / 2 : ℝ) ^ l * (6 : ℝ) ^ l = (3 : ℝ) ^ l := by rw [← mul_pow]; norm_num
      linear_combination (9 : ℝ) ^ d * (3 : ℝ) ^ l * ht + (1 / 6 : ℝ) ^ t * ((6 : ℝ) ^ 2) ^ t * (3 : ℝ) ^ l * hd +
        (1 / 6 : ℝ) ^ t * ((6 : ℝ) ^ 2) ^ t * (1 / 4 : ℝ) ^ d * ((6 : ℝ) ^ 2) ^ d * hl
    have hmain : (((n - 1).descFactorial m : ℕ) : ℝ) *
        (∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)))⁻¹ ≤ 1 := by
      calc (((n - 1).descFactorial m : ℕ) : ℝ) *
            (∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)))⁻¹
          ≤ (n : ℝ) ^ m * ((n : ℝ) ^ j)⁻¹ := by
            gcongr
        _ ≤ (n : ℝ) ^ j * ((n : ℝ) ^ j)⁻¹ := by
            have hmj : m ≤ j := by omega
            have hpow_le : (n : ℝ) ^ m ≤ (n : ℝ) ^ j :=
              pow_le_pow_right₀ (by exact_mod_cast hn) hmj
            gcongr
        _ = 1 := mul_inv_cancel₀ (by positivity)
    calc (((n - 1).descFactorial m : ℕ) : ℝ) /
          ((t.factorial : ℝ) * (d.factorial : ℝ) * (l.factorial : ℝ)) *
          (1 / 6 : ℝ) ^ t * (1 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ l * (6 : ℝ) ^ m *
          (∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)))⁻¹
        = ((((n - 1).descFactorial m : ℕ) : ℝ) *
            (∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)))⁻¹) *
          (((6 : ℝ) ^ t / (t.factorial : ℝ)) *
           (((9 : ℝ) ^ d / (d.factorial : ℝ)) * ((3 : ℝ) ^ l / (l.factorial : ℝ)))) := by
          linear_combination
            (((n - 1).descFactorial m : ℕ) : ℝ) /
              ((t.factorial : ℝ) * (d.factorial : ℝ) * (l.factorial : ℝ)) *
              (∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)))⁻¹ * hconst
      _ ≤ 1 * (((6 : ℝ) ^ t / (t.factorial : ℝ)) *
           (((9 : ℝ) ^ d / (d.factorial : ℝ)) * ((3 : ℝ) ^ l / (l.factorial : ℝ)))) := by
          gcongr
      _ = ((6 : ℝ) ^ t / (t.factorial : ℝ)) *
           (((9 : ℝ) ^ d / (d.factorial : ℝ)) * ((3 : ℝ) ^ l / (l.factorial : ℝ))) := one_mul _
  · rw [norm_zero]
    positivity

lemma summable_asympBound : Summable asympBound := by
  have h1 : Summable (fun t : ℕ => (6 : ℝ) ^ t / (t.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 6
  have h2 : Summable (fun d : ℕ => (9 : ℝ) ^ d / (d.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 9
  have h3 : Summable (fun l : ℕ => (3 : ℝ) ^ l / (l.factorial : ℝ)) :=
    Real.summable_pow_div_factorial 3
  have h23 : Summable (fun q : ℕ × ℕ =>
      ((9 : ℝ) ^ q.1 / (q.1.factorial : ℝ)) * ((3 : ℝ) ^ q.2 / (q.2.factorial : ℝ))) :=
    h2.mul_of_nonneg h3 (fun _ => by positivity) (fun _ => by positivity)
  exact h1.mul_of_nonneg h23 (fun _ => by positivity) (fun _ => by positivity)

lemma tendsto_descFactorial_div_pow (m : ℕ) :
    Tendsto (fun n : ℕ => (((n - 1).descFactorial m : ℕ) : ℝ) / (n : ℝ) ^ m) atTop (𝓝 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hev : ∀ᶠ n : ℕ in atTop,
        (((n - 1).descFactorial (m + 1) : ℕ) : ℝ) / (n : ℝ) ^ (m + 1) =
        ((((n - 1).descFactorial m : ℕ) : ℝ) / (n : ℝ) ^ m) *
          (1 - ((m + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (m + 2)] with n hn
      rw [Nat.descFactorial_succ, pow_succ]
      push_cast
      have hsub : ((n - 1 - m : ℕ) : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
    have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using ih.mul h2

lemma tendsto_dfact_ratio_mul_pow (j : ℕ) :
    Tendsto (fun n : ℕ =>
      ((dfact (4 * n - 2 - 2 * j) : ℝ) / (dfact (4 * n - 2) : ℝ)) * (4 * (n : ℝ)) ^ j)
      atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      ((dfact (4 * n - 2 - 2 * j) : ℝ) / (dfact (4 * n - 2) : ℝ)) * (4 * (n : ℝ)) ^ j =
      (∏ i ∈ Finset.range j, (1 - (3 + 2 * (i : ℝ)) / (4 * (n : ℝ))))⁻¹ := by
    filter_upwards [eventually_ge_atTop (j + 1)] with n hn
    have h1 : 4 * n - 2 = 2 * (2 * n - 1) := by omega
    have h2 : 4 * n - 2 - 2 * j = 2 * ((2 * n - 1) - j) := by omega
    rw [h2, h1, dfact_ratio_eq_inv_prod (2 * n - 1) j (by omega)]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn0 : (4 * (n : ℝ)) ≠ 0 := by positivity
    have hprod : ∏ i ∈ Finset.range j, (2 * ((2 * n - 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)) =
        (4 * (n : ℝ)) ^ j * ∏ i ∈ Finset.range j, (1 - (3 + 2 * (i : ℝ)) / (4 * (n : ℝ))) := by
      have hcard : (4 * (n : ℝ)) ^ j = ∏ _i ∈ Finset.range j, (4 * (n : ℝ)) := by simp
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]
      field_simp; ring
    rw [hprod, mul_inv]
    have hpow_ne : (4 * (n : ℝ)) ^ j ≠ 0 := by positivity
    field_simp
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have hprod_lim : Tendsto
      (fun n : ℕ => ∏ i ∈ Finset.range j, (1 - (3 + 2 * (i : ℝ)) / (4 * (n : ℝ))))
      atTop (𝓝 (∏ _i ∈ Finset.range j, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have hdiv : Tendsto (fun n : ℕ => (3 + 2 * (i : ℝ)) / (4 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub hdiv
  simp only [Finset.prod_const_one] at hprod_lim
  simpa using hprod_lim.inv₀ one_ne_zero

lemma tendsto_asympTerm (p : ℕ × ℕ × ℕ) :
    Tendsto (fun n : ℕ => asympTerm n p) atTop (𝓝 (asympLimit p)) := by
  rcases p with ⟨t, d, l⟩
  set m := 2 * t + 2 * d + l
  set j := 3 * t + 2 * d + l
  have hev : ∀ᶠ n : ℕ in atTop,
      asympTerm n (t, d, l) =
        (((n - 1).descFactorial m : ℕ) : ℝ) / (n : ℝ) ^ m *
        (((dfact (4 * n - 2 - 2 * j) : ℝ) / (dfact (4 * n - 2) : ℝ)) * (4 * (n : ℝ)) ^ j) *
        ((1 / (n : ℝ)) ^ t) *
        ((1 / 6 : ℝ) ^ t * (6 : ℝ) ^ (2 * t) / ((4 : ℝ) ^ (3 * t) * (t.factorial : ℝ))) *
        (((-9 / 16 : ℝ) ^ d / (d.factorial : ℝ)) * ((-3 / 4 : ℝ) ^ l / (l.factorial : ℝ))) := by
    filter_upwards [eventually_ge_atTop (m + 1)] with n hn
    unfold asympTerm
    dsimp only
    rw [if_pos ⟨by omega, by omega⟩]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_n : (n : ℝ) ^ j = (n : ℝ) ^ m * (n : ℝ) ^ t := by
      rw [← pow_add]; congr 1; omega
    have hpow_4 : (4 : ℝ) ^ j = (4 : ℝ) ^ (3 * t) * (4 : ℝ) ^ (2 * d) * (4 : ℝ) ^ l := by
      rw [← pow_add, ← pow_add]
    have hpow_6 : (6 : ℝ) ^ m = (6 : ℝ) ^ (2 * t) * (6 : ℝ) ^ (2 * d) * (6 : ℝ) ^ l := by
      rw [← pow_add, ← pow_add]
    have h4n : (4 * (n : ℝ)) ^ j = (4 : ℝ) ^ j * (n : ℝ) ^ j := mul_pow _ _ _
    have hconst_d : (-1 / 4 : ℝ) ^ d * (6 : ℝ) ^ (2 * d) / (4 : ℝ) ^ (2 * d) =
        (-9 / 16 : ℝ) ^ d := by
      rw [pow_mul (6 : ℝ), pow_mul (4 : ℝ), ← mul_pow, ← div_pow]
      congr 1; norm_num
    have hconst_l : (-1 / 2 : ℝ) ^ l * (6 : ℝ) ^ l / (4 : ℝ) ^ l = (-3 / 4 : ℝ) ^ l := by
      rw [← mul_pow, ← div_pow]
      congr 1; norm_num
    have hnt_cancel : (n : ℝ) ^ t * (1 / (n : ℝ)) ^ t = 1 := by
      rw [← mul_pow, mul_one_div_cancel hn0, one_pow]
    rw [h4n, hpow_n, hpow_4, hpow_6, ← hconst_d, ← hconst_l]
    have h1 : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have h2 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have h3 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have h4 : (4 : ℝ) ^ (3 * t) ≠ 0 := by positivity
    have h5 : (4 : ℝ) ^ (2 * d) ≠ 0 := by positivity
    have h6 : (4 : ℝ) ^ l ≠ 0 := by positivity
    have h7 : (n : ℝ) ^ t ≠ 0 := pow_ne_zero t hn0
    field_simp
    linear_combination
      -(((n - 1).descFactorial m : ℕ) : ℝ) * (dfact (4 * n - 2 - 2 * j) : ℝ) *
        (dfact (4 * n - 2) : ℝ)⁻¹ * hnt_cancel
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h1 := tendsto_descFactorial_div_pow m
  have h2 := tendsto_dfact_ratio_mul_pow j
  cases t with
  | zero =>
    unfold asympLimit
    simp only [↓reduceIte, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    simpa using (h1.mul h2).mul tendsto_const_nhds
  | succ t =>
    unfold asympLimit
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have h3 : Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ (t + 1)) atTop (𝓝 ((0 : ℝ) ^ (t + 1))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).pow (t + 1)
    rw [zero_pow (Nat.succ_ne_zero t)] at h3
    simpa using (((h1.mul h2).mul h3).mul tendsto_const_nhds).mul tendsto_const_nhds

lemma tsum_asympLimit : ∑' p : ℕ × ℕ × ℕ, asympLimit p = Real.exp (-21 / 16) := by
  have hd : ∑' d : ℕ, (-9 / 16 : ℝ) ^ d / (d.factorial : ℝ) = Real.exp (-9 / 16) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-9 / 16 : ℝ)).tsum_eq
  have hl : ∑' l : ℕ, (-3 / 4 : ℝ) ^ l / (l.factorial : ℝ) = Real.exp (-3 / 4) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-3 / 4 : ℝ)).tsum_eq
  have hsum_d : Summable (fun d : ℕ => ‖(-9 / 16 : ℝ) ^ d / (d.factorial : ℝ)‖) := by
    have heq : (fun d : ℕ => ‖(-9 / 16 : ℝ) ^ d / (d.factorial : ℝ)‖) =
        (fun d : ℕ => (9 / 16 : ℝ) ^ d / (d.factorial : ℝ)) := by
      ext d
      rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-9 / 16 : ℝ)| = 9 / 16 by norm_num,
        abs_of_nonneg (Nat.cast_nonneg d.factorial)]
    rw [heq]; exact Real.summable_pow_div_factorial (9 / 16)
  have hsum_l : Summable (fun l : ℕ => ‖(-3 / 4 : ℝ) ^ l / (l.factorial : ℝ)‖) := by
    have heq : (fun l : ℕ => ‖(-3 / 4 : ℝ) ^ l / (l.factorial : ℝ)‖) =
        (fun l : ℕ => (3 / 4 : ℝ) ^ l / (l.factorial : ℝ)) := by
      ext l
      rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-3 / 4 : ℝ)| = 3 / 4 by norm_num,
        abs_of_nonneg (Nat.cast_nonneg l.factorial)]
    rw [heq]; exact Real.summable_pow_div_factorial (3 / 4)
  have htsum_q : (∑' q : ℕ × ℕ,
      ((-9 / 16 : ℝ) ^ q.1 / (q.1.factorial : ℝ)) * ((-3 / 4 : ℝ) ^ q.2 / (q.2.factorial : ℝ))) =
      Real.exp (-9 / 16) * Real.exp (-3 / 4) := by
    rw [← hd, ← hl]
    exact (tsum_mul_tsum_of_summable_norm hsum_d hsum_l).symm
  have hexp : Real.exp (-9 / 16) * Real.exp (-3 / 4) = Real.exp (-21 / 16) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [← hexp, ← htsum_q]
  have heq : (∑' p : ℕ × ℕ × ℕ, asympLimit p) = ∑' q : ℕ × ℕ, asympLimit (0, q) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun q => (0, q.1)) ?_ ?_ ?_
    · intro q1 q2 h; simp only [Prod.mk.injEq, true_and] at h; exact Subtype.ext h
    · intro p hp
      rcases p with ⟨t, d, l⟩
      have ht : t = 0 := by
        by_contra hne
        exact hp (by simp [asympLimit, hne])
      subst ht
      exact ⟨⟨(d, l), hp⟩, rfl⟩
    · intro _; rfl
  rw [heq]
  rfl

lemma tendsto_b_div_T0 :
    Tendsto (fun n : ℕ => (b (n - 1) (n + 1) : ℝ) / T0 n) atTop (𝓝 (Real.exp (-21 / 16))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (b (n - 1) (n + 1) : ℝ) / T0 n = ∑' p : ℕ × ℕ × ℕ, asympTerm n p := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact b_div_T0_eq_tsum n hn
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  rw [← tsum_asympLimit]
  exact tendsto_tsum_of_dominated_convergence summable_asympBound tendsto_asympTerm
    (Eventually.of_forall norm_asympTerm_le)

lemma choose_T0_div_estimate_eq (n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (2 * n) (n - 1) : ℝ) * T0 n / estimate n =
      (4 * (n : ℝ) / (4 * (n : ℝ) - 1)) * ((n : ℝ) / ((n : ℝ) + 1)) *
      (Stirling.stirlingSeq (4 * n) * Real.sqrt Real.pi / (Stirling.stirlingSeq n) ^ 2) *
      Real.exp (21 / 16) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  -- 1. Express choose (2n) (n-1) in terms of factorials
  have hchoose : (Nat.choose (2 * n) (n - 1) : ℝ) =
      ((n : ℝ) / ((n : ℝ) + 1)) * (((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2)) := by
    have h1 : (Nat.choose (2 * n) (n - 1) : ℝ) * ((n - 1).factorial : ℝ) *
        ((n + 1).factorial : ℝ) = ((2 * n).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n by omega)
      rw [show 2 * n - (n - 1) = n + 1 by omega] at this
      exact_mod_cast this
    have hnf : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      cases n with | zero => omega | succ m => simp [Nat.factorial_succ]
    have hn1f : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne1 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [hn1f] at h1
    field_simp
    linear_combination
      (n : ℝ) * h1 + ((Nat.choose (2 * n) (n - 1) : ℝ) * ((n : ℝ) + 1) * (n.factorial : ℝ)) * hnf
  -- 2. Express dfact (4n - 2) in terms of (4n)! / (2n)!
  have hdf : (dfact (4 * n - 2) : ℝ) =
      ((4 * n).factorial : ℝ) / ((4 * (n : ℝ) - 1) * (2 : ℝ) ^ (2 * n) * ((2 * n).factorial : ℝ)) := by
    have harg : 4 * n - 2 = 2 * (2 * n - 1) := by omega
    rw [harg, dfact_even_eq]
    push_cast
    have h4f : ((4 * n).factorial : ℝ) =
        (4 * (n : ℝ)) * (4 * (n : ℝ) - 1) * ((4 * n - 2).factorial : ℝ) := by
      have hnat : 4 * n = (4 * n - 2) + 1 + 1 := by omega
      conv_lhs => rw [hnat, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have hsub : ((4 * n - 2 : ℕ) : ℝ) = 4 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]; ring
    have h2f : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
      have hnat : 2 * n = (2 * n - 1) + 1 := by omega
      conv_lhs => rw [hnat, Nat.factorial_succ]
      push_cast
      have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]; ring
    have hpow2 : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [← harg, h4f, h2f, hpow2]
    have hne1 : ((2 * n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
    have hne3 : (4 * (n : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp; ring
  -- 3. Substitute Stirling's sequence for (4n)! and n!
  have hst_n : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    unfold Stirling.stirlingSeq
    have hne : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp
  have hst_4n : ((4 * n).factorial : ℝ) =
      Stirling.stirlingSeq (4 * n) * Real.sqrt (2 * (4 * (n : ℝ))) *
        ((4 * (n : ℝ)) / Real.exp 1) ^ (4 * n) := by
    unfold Stirling.stirlingSeq
    push_cast
    have hne : Real.sqrt (2 * (4 * (n : ℝ))) * ((4 * (n : ℝ)) / Real.exp 1) ^ (4 * n) ≠ 0 := by
      positivity
    field_simp
  -- 4. Simplify rpow terms in estimate n
  have hrpow2 : (2 : ℝ) ^ (5 * (n : ℝ) - 1 / 2) = (2 : ℝ) ^ (5 * n) / Real.sqrt 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
    congr 1
    rw [show (5 * (n : ℝ)) = ((5 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hrpow_n : (n : ℝ) ^ (2 * (n : ℝ) - 3 / 2) = (n : ℝ) ^ (2 * n) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [Real.rpow_sub hn_pos]
    have h1 : (n : ℝ) ^ (2 * (n : ℝ)) = (n : ℝ) ^ (2 * n) := by
      rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have h2 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [h1, h2]
  have hexp_split : Real.exp (2 * (n : ℝ) + 21 / 16) = Real.exp (2 * (n : ℝ)) * Real.exp (21 / 16) :=
    Real.exp_add _ _
  have hexp_pow : (Real.exp 1) ^ (2 * n) = Real.exp (2 * (n : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp_pow4 : (Real.exp 1) ^ (4 * n) = Real.exp (2 * (n : ℝ)) * Real.exp (2 * (n : ℝ)) := by
    rw [← hexp_pow, ← pow_add]; congr 1; omega
  have hsqrt8 : Real.sqrt (2 * (4 * (n : ℝ))) = 2 * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
    rw [show 2 * (4 * (n : ℝ)) = 4 * 2 * (n : ℝ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 * 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]]
  have hsqrt2n : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hpow6 : (6 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ (n - 1) := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
  have hpow2_sub : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
    rw [← pow_succ]; congr 1; omega
  have h4pow : (4 : ℝ) ^ (4 * n) = (2 : ℝ) ^ (8 * n) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have h2pow_split : (2 : ℝ) ^ (8 * n) = (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ n := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hnpow_split : (n : ℝ) ^ (4 * n) = (n : ℝ) ^ (2 * n) * (n : ℝ) ^ (2 * n) := by
    rw [← pow_add]; congr 1; omega
  have hnpow_sq : ((n : ℝ) ^ n) ^ 2 = (n : ℝ) ^ (2 * n) := by
    rw [← pow_mul]; congr 1; ring
  have hexp_sq : ((Real.exp 1) ^ n) ^ 2 = Real.exp (2 * (n : ℝ)) := by
    rw [← pow_mul, ← hexp_pow]; congr 1; ring
  unfold T0 estimate
  rw [hchoose, hdf, hrpow2, hrpow_n, hexp_split, hpow6]
  rw [hst_4n, hst_n]
  simp only [div_pow, mul_pow]
  rw [hsqrt8, hsqrt2n, h4pow, h2pow_split, hnpow_split, hnpow_sq, hexp_pow4, hexp_sq]
  have hst_ne : Stirling.stirlingSeq n ≠ 0 := by
    have hpos : 0 < Stirling.stirlingSeq n := by unfold Stirling.stirlingSeq; positivity
    exact ne_of_gt hpos
  have hne_4n1 : (4 * (n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hne_2f : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne_s2 : Real.sqrt 2 ≠ 0 := by positivity
  have hne_sn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  have hne_spi : Real.sqrt Real.pi ≠ 0 := by positivity
  have hne_exp : Real.exp (2 * (n : ℝ)) ≠ 0 := Real.exp_ne_zero _
  have hne_exp21 : Real.exp (21 / 16) ≠ 0 := Real.exp_ne_zero _
  have hne_3 : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hne_2n : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hne_22n : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hne_25n : (2 : ℝ) ^ (5 * n) ≠ 0 := by positivity
  have hne_n2n : (n : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hne_n1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
  rw [← hpow2_sub]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]
  ring

lemma tendsto_choose_T0_div_estimate :
    Tendsto (fun n : ℕ => (Nat.choose (2 * n) (n - 1) : ℝ) * T0 n / estimate n)
      atTop (𝓝 (Real.exp (21 / 16))) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (Nat.choose (2 * n) (n - 1) : ℝ) * T0 n / estimate n =
        (4 * (n : ℝ) / (4 * (n : ℝ) - 1)) * ((n : ℝ) / ((n : ℝ) + 1)) *
        (Stirling.stirlingSeq (4 * n) * Real.sqrt Real.pi / (Stirling.stirlingSeq n) ^ 2) *
        Real.exp (21 / 16) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact choose_T0_div_estimate_eq n hn
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h1 : Tendsto (fun n : ℕ => 4 * (n : ℝ) / (4 * (n : ℝ) - 1)) atTop (𝓝 1) := by
    have hev1 : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) / (4 * (n : ℝ) - 1) = (1 - 1 / (4 * (n : ℝ)))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne : 4 * (n : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp
    refine Tendsto.congr' (hev1.mono fun _ h => h.symm) ?_
    have hd : Tendsto (fun n : ℕ => (1 : ℝ) / (4 * (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.sub hd).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hev2 : ∀ᶠ n : ℕ in atTop, (n : ℝ) / ((n : ℝ) + 1) = (1 + 1 / (n : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    refine Tendsto.congr' (hev2.mono fun _ h => h.symm) ?_
    have hd : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds.add hd).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst4 : Tendsto (fun n : ℕ => Stirling.stirlingSeq (4 * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have h3 : Tendsto
      (fun n : ℕ => Stirling.stirlingSeq (4 * n) * Real.sqrt Real.pi / (Stirling.stirlingSeq n) ^ 2)
      atTop (𝓝 1) := by
    have hnum : Tendsto (fun n : ℕ => Stirling.stirlingSeq (4 * n) * Real.sqrt Real.pi)
        atTop (𝓝 (Real.sqrt Real.pi * Real.sqrt Real.pi)) :=
      hst4.mul tendsto_const_nhds
    have hden : Tendsto (fun n : ℕ => (Stirling.stirlingSeq n) ^ 2)
        atTop (𝓝 ((Real.sqrt Real.pi) ^ 2)) := hst.pow 2
    have hne : (Real.sqrt Real.pi) ^ 2 ≠ 0 := by positivity
    have hdiv := hnum.div hden hne
    have hval : Real.sqrt Real.pi * Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 := by
      rw [← sq]; exact div_self hne
    rwa [hval] at hdiv
  have h123 : Tendsto
      (fun n : ℕ =>
        (4 * (n : ℝ) / (4 * (n : ℝ) - 1)) * ((n : ℝ) / ((n : ℝ) + 1)) *
        (Stirling.stirlingSeq (4 * n) * Real.sqrt Real.pi / (Stirling.stirlingSeq n) ^ 2) *
        Real.exp (21 / 16))
      atTop (𝓝 (1 * 1 * 1 * Real.exp (21 / 16))) :=
    ((h1.mul h2).mul h3).mul tendsto_const_nhds
  simpa only [one_mul] using h123

lemma asymptotic_of_formula
    (ha : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (Nat.choose (2 * n) (n - 1) : ℚ) * b (n - 1) (n + 1)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / estimate n) atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop,
      (a n : ℝ) / estimate n =
        ((Nat.choose (2 * n) (n - 1) : ℝ) * T0 n / estimate n) *
          ((b (n - 1) (n + 1) : ℝ) / T0 n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have haR : (a n : ℝ) = (Nat.choose (2 * n) (n - 1) : ℝ) * (b (n - 1) (n + 1) : ℝ) := by
      exact_mod_cast ha n hn
    have hT0_ne : T0 n ≠ 0 := ne_of_gt (T0_pos n hn)
    rw [haR]
    field_simp
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have hmul := tendsto_choose_T0_div_estimate.mul tendsto_b_div_T0
  have hexp : Real.exp (21 / 16) * Real.exp (-21 / 16) = 1 := by
    rw [← Real.exp_add]; norm_num
  rwa [hexp] at hmul

/-! ### Part 2: Combinatorial bijection and algebraic inclusion-exclusion -/

section Combinatorics

noncomputable def bGraph (m k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : SimpleGraph (Fin m ⊕ Fin k) =>
    (∀ i : Fin m, (Finset.univ.filter (G.Adj (Sum.inl i))).card = 3) ∧
    (∀ j : Fin k, (Finset.univ.filter (G.Adj (Sum.inr j))).card = 1)).card

lemma a_eq_choose_mul_bGraph (n : ℕ) (hn : 1 ≤ n) :
    a n = Nat.choose (2 * n) (n - 1) * bGraph (n - 1) (n + 1) := by
  classical
  unfold a
  rw [Set.ncard_eq_toFinset_card']
  let P : SimpleGraph (Fin (2 * n)) → Prop := fun G =>
    (Finset.univ.filter (fun v => deg G v = 3)).card = n - 1 ∧
    (Finset.univ.filter (fun v => deg G v = 1)).card = n + 1
  have htoFinset : ({G : SimpleGraph (Fin (2 * n)) | P G}).toFinset =
      Finset.univ.filter P := by
    ext G; simp [P]
  rw [htoFinset]
  let S3 (G : SimpleGraph (Fin (2 * n))) : Finset (Fin (2 * n)) :=
    Finset.univ.filter (fun v => deg G v = 3)
  have hmaps : ∀ G ∈ Finset.univ.filter P,
      S3 G ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (n - 1) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hG
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, S3]
    exact hG.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard (n - 1),
      ((Finset.univ.filter P).filter (fun G => S3 G = S)).card = bGraph (n - 1) (n + 1) := by
    intro S hS
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    have hSc_card : Sᶜ.card = n + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hS]; omega
    -- Construct equivalence Fin (n - 1) ⊕ Fin (n + 1) ≃ Fin (2 * n)
    let e1 : {x : Fin (2 * n) // x ∈ S} ≃ Fin (n - 1) := S.equivFinOfCardEq hS
    let e2 : {x : Fin (2 * n) // x ∉ S} ≃ Fin (n + 1) :=
      (Equiv.subtypeEquivRight (fun x => (Finset.mem_compl).symm)).trans
        (Sᶜ.equivFinOfCardEq hSc_card)
    let e : Fin (n - 1) ⊕ Fin (n + 1) ≃ Fin (2 * n) :=
      (Equiv.sumCongr e1.symm e2.symm).trans (Equiv.sumCompl (· ∈ S))
    have he_inl : ∀ i : Fin (n - 1), e (Sum.inl i) ∈ S := fun i => (e1.symm i).2
    have he_inr : ∀ j : Fin (n + 1), e (Sum.inr j) ∉ S := fun j => (e2.symm j).2
    unfold bGraph
    refine Finset.card_bij (fun G _ => SimpleGraph.comap e G) ?_ ?_ ?_
    · intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, S3] at hG
      rcases hG with ⟨⟨h3, h1⟩, hS3⟩
      -- Every vertex in S has deg 3, every vertex outside S has deg 1
      have hdeg_in : ∀ v ∈ S, deg G v = 3 := by
        intro v hv; rw [← hS3] at hv
        exact (Finset.mem_filter.mp hv).2
      have hdeg_out : ∀ v ∉ S, deg G v = 1 := by
        intro v hv
        have hdisj : Disjoint (Finset.univ.filter (fun w => deg G w = 3))
            (Finset.univ.filter (fun w => deg G w = 1)) := by
          rw [Finset.disjoint_left]
          intro w hw3 hw1
          have a3 := (Finset.mem_filter.mp hw3).2
          have a1 := (Finset.mem_filter.mp hw1).2
          omega
        have hunion : (Finset.univ.filter (fun w => deg G w = 3)) ∪
            (Finset.univ.filter (fun w => deg G w = 1)) = Finset.univ := by
          refine Finset.eq_univ_of_card _ ?_
          rw [Finset.card_union_of_disjoint hdisj, h3, h1, Fintype.card_fin]
          omega
        have hmem : v ∈ Finset.univ.filter (fun w => deg G w = 3) ∪
            Finset.univ.filter (fun w => deg G w = 1) := by
          rw [hunion]; exact Finset.mem_univ v
        rcases Finset.mem_union.mp hmem with hmem3 | hmem1
        · rw [hS3] at hmem3; exact absurd hmem3 hv
        · exact (Finset.mem_filter.mp hmem1).2
      have hdeg_comap : ∀ u : Fin (n - 1) ⊕ Fin (n + 1),
          (Finset.univ.filter ((SimpleGraph.comap e G).Adj u)).card = deg G (e u) := by
        intro u
        unfold deg
        refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj] at hw ⊢
          exact hw
        · intro w1 _ w2 _ h; exact e.injective h
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj,
            e.apply_symm_apply]
          exact hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun i => by convert (hdeg_comap (Sum.inl i)).trans (hdeg_in _ (he_inl i)),
             fun j => by convert (hdeg_comap (Sum.inr j)).trans (hdeg_out _ (he_inr j))⟩
    · intro G1 _ G2 _ hEq
      ext u v
      have := congr_arg (fun H : SimpleGraph _ => H.Adj (e.symm u) (e.symm v)) hEq
      exact iff_of_eq (by simpa only [SimpleGraph.comap_adj, e.apply_symm_apply] using this)
    · intro H hH
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH
      refine ⟨SimpleGraph.comap e.symm H, ?_, ?_⟩
      · have hdeg_inv : ∀ v : Fin (2 * n),
            deg (SimpleGraph.comap e.symm H) v =
              (Finset.univ.filter (H.Adj (e.symm v))).card := by
          intro v
          unfold deg
          refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj] at hw ⊢
            exact hw
          · intro w1 _ w2 _ h; exact e.symm.injective h
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨e y, ?_, e.symm_apply_apply y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj,
              e.symm_apply_apply]
            exact hy
        have hdeg_val : ∀ v : Fin (2 * n),
            deg (SimpleGraph.comap e.symm H) v = if v ∈ S then 3 else 1 := by
          intro v
          rw [hdeg_inv]
          cases hv : e.symm v with
          | inl i =>
            have hvS : v ∈ S := by
              have := he_inl i; rw [← hv, e.apply_symm_apply] at this; exact this
            rw [if_pos hvS]; exact hH.1 i
          | inr j =>
            have hvS : v ∉ S := by
              have := he_inr j; rw [← hv, e.apply_symm_apply] at this; exact this
            rw [if_neg hvS]; exact hH.2 j
        have hS3_eq : S3 (SimpleGraph.comap e.symm H) = S := by
          ext v
          simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, hdeg_val]
          split_ifs <;> simp_all
        have hS1_eq : Finset.univ.filter (fun v => deg (SimpleGraph.comap e.symm H) v = 1) = Sᶜ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, hdeg_val]
          split_ifs <;> simp_all
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        exact ⟨⟨by rw [show Finset.univ.filter (fun v => deg (SimpleGraph.comap e.symm H) v = 3) = S from hS3_eq, hS],
                by rw [hS1_eq, hSc_card]⟩, hS3_eq⟩
      · ext u v
        simp only [SimpleGraph.comap_adj, e.symm_apply_apply]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The target degree vector μ: 3 on Fin m, 1 on Fin k. -/
noncomputable def targetDeg (m k : ℕ) : (Fin m ⊕ Fin k) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun v => match v with | Sum.inl _ => 3 | Sum.inr _ => 1)

lemma targetDeg_inl (m k : ℕ) (i : Fin m) : targetDeg m k (Sum.inl i) = 3 := rfl
lemma targetDeg_inr (m k : ℕ) (j : Fin k) : targetDeg m k (Sum.inr j) = 1 := rfl

/-- Non-diagonal pairs of vertices. -/
noncomputable def edgePairs (m k : ℕ) : Finset (Sym2 (Fin m ⊕ Fin k)) := by
  classical
  exact Finset.univ.filter (fun e => ¬ e.IsDiag)

noncomputable def edgeMono {V : Type*} (e : Sym2 V) : MvPolynomial V ℚ :=
  Sym2.lift ⟨fun u v => MvPolynomial.X u * MvPolynomial.X v, fun _ _ => mul_comm _ _⟩ e

lemma edgeMono_mk {V : Type*} (u v : V) :
    edgeMono (s(u, v)) = MvPolynomial.X u * MvPolynomial.X v := rfl

noncomputable def GPoly (m k : ℕ) : MvPolynomial (Fin m ⊕ Fin k) ℚ :=
  ∏ e ∈ edgePairs m k, (1 + edgeMono e)

lemma prod_edgeMono_eq_monomial {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ∏ e ∈ F, edgeMono e =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun v => (F.filter (fun e => v ∈ e)).card)) 1 := by
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
    have h0 : Finsupp.equivFunOnFinite.symm (fun _ : V => (0 : ℕ)) = 0 := by
      ext v; rfl
    rw [h0, MvPolynomial.monomial_zero', map_one]
  | insert e F he ih =>
    have hF' : ∀ e' ∈ F, ¬ e'.IsDiag := fun e' he' => hF e' (Finset.mem_insert_of_mem he')
    have he_nd : ¬ e.IsDiag := hF e (Finset.mem_insert_self e F)
    rw [Finset.prod_insert he, ih hF']
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        intro h; subst h; exact he_nd (Sym2.mk_isDiag_iff.mpr rfl)
      rw [edgeMono_mk]
      have hX : (MvPolynomial.X u : MvPolynomial V ℚ) * MvPolynomial.X v =
          MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      rw [hX, MvPolynomial.monomial_mul, one_mul]
      refine congr_arg (fun f => MvPolynomial.monomial f (1 : ℚ)) ?_
      ext w
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      change (if u = w then 1 else 0) + (if v = w then 1 else 0) +
          (F.filter (fun e => w ∈ e)).card =
        ((insert s(u, v) F).filter (fun e => w ∈ e)).card
      rw [Finset.filter_insert]
      by_cases hwu : w = u
      · subst hwu
        have hmem : w ∈ s(w, v) := Sym2.mem_mk_left w v
        rw [if_pos hmem, Finset.card_insert_of_notMem (by simp [he]), if_pos rfl,
          if_neg (Ne.symm huv)]; omega
      · by_cases hwv : w = v
        · subst hwv
          have hmem : w ∈ s(u, w) := Sym2.mem_mk_right u w
          rw [if_pos hmem, Finset.card_insert_of_notMem (by simp [he]), if_neg (Ne.symm hwu),
            if_pos rfl]; omega
        · have hnot : w ∉ s(u, v) := by
            simp only [Sym2.mem_iff, not_or]; exact ⟨hwu, hwv⟩
          rw [if_neg hnot, if_neg (Ne.symm hwu), if_neg (Ne.symm hwv)]; omega

lemma card_edgeFinset_filter_mem_eq_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.edgeFinset.filter (fun e => v ∈ e)).card = (Finset.univ.filter (G.Adj v)).card := by
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨hw, Sym2.mem_mk_left v w⟩
  · intro w1 _ w2 _ hEq
    exact (Sym2.eq_iff.mp hEq).elim (fun h => h.2) (fun h => h.2.trans h.1)
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := he.1
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · refine ⟨b, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hadj
      · refine ⟨a, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hadj.symm

lemma coeff_GPoly_eq_bGraph (m k : ℕ) :
    MvPolynomial.coeff (targetDeg m k) (GPoly m k) = (bGraph m k : ℚ) := by
  classical
  unfold GPoly
  rw [Finset.prod_one_add, MvPolynomial.coeff_sum]
  have hterm : ∀ F ∈ (edgePairs m k).powerset,
      MvPolynomial.coeff (targetDeg m k) (∏ e ∈ F, edgeMono e) =
        if (∀ i : Fin m, (F.filter (fun e => Sum.inl i ∈ e)).card = 3) ∧
           (∀ j : Fin k, (F.filter (fun e => Sum.inr j ∈ e)).card = 1) then 1 else 0 := by
    intro F hF
    have hnd : ∀ e ∈ F, ¬ e.IsDiag := fun e he => by
      have := Finset.mem_powerset.mp hF he
      exact (Finset.mem_filter.mp this).2
    rw [prod_edgeMono_eq_monomial F hnd, MvPolynomial.coeff_monomial]
    have hiff : (Finsupp.equivFunOnFinite.symm
        (fun v => (F.filter (fun e => v ∈ e)).card) = targetDeg m k) ↔
        ((∀ i : Fin m, (F.filter (fun e => Sum.inl i ∈ e)).card = 3) ∧
         (∀ j : Fin k, (F.filter (fun e => Sum.inr j ∈ e)).card = 1)) := by
      constructor
      · intro h
        exact ⟨fun i => by simpa [targetDeg_inl] using congr_arg (fun f => f (Sum.inl i)) h,
               fun j => by simpa [targetDeg_inr] using congr_arg (fun f => f (Sum.inr j)) h⟩
      · intro ⟨h1, h2⟩
        ext v
        cases v with
        | inl i => simpa [targetDeg_inl] using h1 i
        | inr j => simpa [targetDeg_inr] using h2 j
    simp only [hiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  congr 1
  unfold bGraph
  symm
  refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun e he => ?_, fun i => ?_, fun j => ?_⟩
    · simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
    · convert (card_edgeFinset_filter_mem_eq_deg G (Sum.inl i)).trans (hG.1 i)
    · convert (card_edgeFinset_filter_mem_eq_deg G (Sum.inr j)).trans (hG.2 j)
  · intro G1 _ G2 _ hEq
    exact SimpleGraph.edgeFinset_inj.mp hEq
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset] at hF
    let G := SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin k)))
    have hGF : @SimpleGraph.edgeFinset _ G
        (@SimpleGraph.fintypeEdgeSet _ G Sym2.instFintype (fun a b => Classical.propDecidable (G.Adj a b))) = F := by
      ext e
      simp only [G, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h => h.1, fun he => ⟨he, (Finset.mem_filter.mp (hF.1 he)).2⟩⟩
    refine ⟨G, ?_, hGF⟩
    have hdeg_eq : ∀ v : Fin m ⊕ Fin k,
        (@Finset.filter _ (G.Adj v) (fun a => Classical.propDecidable (G.Adj v a)) Finset.univ).card =
          (F.filter (fun e => v ∈ e)).card := by
      intro v
      rw [← @card_edgeFinset_filter_mem_eq_deg _ _ _ G (fun a b => Classical.propDecidable (G.Adj a b)) v,
        hGF]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun i => (hdeg_eq (Sum.inl i)).trans (hF.2.1 i),
           fun j => (hdeg_eq (Sum.inr j)).trans (hF.2.2 j)⟩

/-- Truncation ideal killing X (inl i)^4 and X (inr j)^2. -/
noncomputable def truncIdeal (m k : ℕ) : Ideal (MvPolynomial (Fin m ⊕ Fin k) ℚ) :=
  Ideal.span {p | (∃ i : Fin m, p = MvPolynomial.X (Sum.inl i) ^ 4) ∨
                  (∃ j : Fin k, p = MvPolynomial.X (Sum.inr j) ^ 2)}

abbrev TruncRing (m k : ℕ) := MvPolynomial (Fin m ⊕ Fin k) ℚ ⧸ truncIdeal m k

noncomputable def toTrunc (m k : ℕ) : MvPolynomial (Fin m ⊕ Fin k) ℚ →ₐ[ℚ] TruncRing m k :=
  Ideal.Quotient.mkₐ ℚ (truncIdeal m k)

lemma X_inl_pow_four_mem (m k : ℕ) (i : Fin m) :
    (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 4 ∈ truncIdeal m k :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)

lemma X_inr_pow_two_mem (m k : ℕ) (j : Fin k) :
    (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 2 ∈ truncIdeal m k :=
  Ideal.subset_span (Or.inr ⟨j, rfl⟩)

lemma coeff_targetDeg_mul_of_gt (m k : ℕ) (q : MvPolynomial (Fin m ⊕ Fin k) ℚ)
    (v : Fin m ⊕ Fin k) (d : ℕ) (hd : targetDeg m k v < d) :
    MvPolynomial.coeff (targetDeg m k) (q * MvPolynomial.X v ^ d) = 0 := by
  have hXd : (MvPolynomial.X v : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ d =
      MvPolynomial.monomial (Finsupp.single v d) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hXd, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hadd : x.1 + x.2 = targetDeg m k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hne : Finsupp.single v d ≠ x.2 := by
    intro heq
    have hv := congr_arg (fun f : (Fin m ⊕ Fin k) →₀ ℕ => f v) hadd
    simp only [Finsupp.add_apply, ← heq, Finsupp.single_eq_same] at hv
    omega
  rw [MvPolynomial.coeff_monomial, if_neg hne, mul_zero]

lemma coeff_targetDeg_of_mem_truncIdeal (m k : ℕ) {p : MvPolynomial (Fin m ⊕ Fin k) ℚ}
    (hp : p ∈ truncIdeal m k) : MvPolynomial.coeff (targetDeg m k) p = 0 := by
  have hgen : ∀ x ∈ truncIdeal m k, ∀ q : MvPolynomial (Fin m ⊕ Fin k) ℚ,
      MvPolynomial.coeff (targetDeg m k) (q * x) = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y (⟨i, rfl⟩ | ⟨j, rfl⟩) q
      · exact coeff_targetDeg_mul_of_gt m k q (Sum.inl i) 4 (by simp [targetDeg_inl])
      · exact coeff_targetDeg_mul_of_gt m k q (Sum.inr j) 2 (by simp [targetDeg_inr])
    · intro q; simp
    · intro y z _ _ hy hz q; rw [mul_add, MvPolynomial.coeff_add, hy q, hz q, add_zero]
    · intro a y _ hy q; rw [smul_eq_mul, ← mul_assoc]; exact hy (q * a)
  simpa using hgen p hp 1

lemma coeff_targetDeg_eq_of_toTrunc_eq (m k : ℕ) {p q : MvPolynomial (Fin m ⊕ Fin k) ℚ}
    (h : toTrunc m k p = toTrunc m k q) :
    MvPolynomial.coeff (targetDeg m k) p = MvPolynomial.coeff (targetDeg m k) q := by
  have hsub : p - q ∈ truncIdeal m k := Ideal.Quotient.eq.mp h
  have h0 := coeff_targetDeg_of_mem_truncIdeal m k hsub
  rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0
  exact h0

lemma monomial_mem_truncIdeal_of_deg_gt (m k : ℕ) (f : (Fin m ⊕ Fin k) →₀ ℕ)
    (hf : 3 * m + k < ∑ v : Fin m ⊕ Fin k, f v) :
    MvPolynomial.monomial f (1 : ℚ) ∈ truncIdeal m k := by
  have hsum_target : ∑ v : Fin m ⊕ Fin k, targetDeg m k v = 3 * m + k := by
    rw [Fintype.sum_sum_type]
    simp [targetDeg_inl, targetDeg_inr]
    ring
  have hex : ∃ v ∈ (Finset.univ : Finset (Fin m ⊕ Fin k)), targetDeg m k v < f v :=
    Finset.exists_lt_of_sum_lt (by omega)
  rcases hex with ⟨v, _, hv⟩
  cases v with
  | inl i =>
    have h4 : 4 ≤ f (Sum.inl i) := by rw [targetDeg_inl] at hv; omega
    have hdecomp : f = (f - Finsupp.single (Sum.inl i) 4) + Finsupp.single (Sum.inl i) 4 := by
      ext w
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hw
      · subst hw; omega
      · omega
    rw [hdecomp, ← one_mul (1 : ℚ), ← MvPolynomial.monomial_mul, ← MvPolynomial.X_pow_eq_monomial]
    exact Ideal.mul_mem_left _ _ (X_inl_pow_four_mem m k i)
  | inr j =>
    have h2 : 2 ≤ f (Sum.inr j) := by rw [targetDeg_inr] at hv; omega
    have hdecomp : f = (f - Finsupp.single (Sum.inr j) 2) + Finsupp.single (Sum.inr j) 2 := by
      ext w
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hw
      · subst hw; omega
      · omega
    rw [hdecomp, ← one_mul (1 : ℚ), ← MvPolynomial.monomial_mul, ← MvPolynomial.X_pow_eq_monomial]
    exact Ideal.mul_mem_left _ _ (X_inr_pow_two_mem m k j)

/-- Ideal of elements in TruncRing of total degree >= d. -/
noncomputable def homogGe (m k d : ℕ) : Ideal (TruncRing m k) :=
  Ideal.span {z | ∃ f : (Fin m ⊕ Fin k) →₀ ℕ, d ≤ ∑ v, f v ∧ z = toTrunc m k (MvPolynomial.monomial f 1)}

lemma homogGe_mul_le (m k d1 d2 : ℕ) :
    homogGe m k d1 * homogGe m k d2 ≤ homogGe m k (d1 + d2) := by
  rw [homogGe, homogGe, Ideal.span_mul_span']
  refine Ideal.span_le.mpr ?_
  rintro z ⟨a, ⟨f1, hf1, rfl⟩, b, ⟨f2, hf2, rfl⟩, rfl⟩
  dsimp only
  rw [← map_mul, MvPolynomial.monomial_mul, one_mul]
  refine Ideal.subset_span ⟨f1 + f2, ?_, rfl⟩
  have hsum : ∑ v : Fin m ⊕ Fin k, (f1 + f2) v = ∑ v, f1 v + ∑ v, f2 v := by
    simp [Finset.sum_add_distrib]
  omega

lemma homogGe_pow_le (m k d p : ℕ) : homogGe m k d ^ p ≤ homogGe m k (d * p) := by
  induction p with
  | zero =>
    change 1 ≤ homogGe m k (d * 0)
    rw [mul_zero]
    have h1 : (1 : TruncRing m k) ∈ homogGe m k 0 := by
      refine Ideal.subset_span ⟨0, Nat.zero_le _, ?_⟩
      simp [MvPolynomial.monomial_zero']
    rw [Ideal.one_eq_top, top_le_iff]
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  | succ p ih =>
    rw [pow_succ (homogGe m k d) p, Nat.mul_succ]
    calc homogGe m k d ^ p * homogGe m k d
        ≤ homogGe m k (d * p) * homogGe m k d := Ideal.mul_mono_left ih
      _ ≤ homogGe m k (d * p + d) := homogGe_mul_le m k (d * p) d

lemma homogGe_eq_bot (m k d : ℕ) (hd : 3 * m + k < d) : homogGe m k d = ⊥ := by
  rw [eq_bot_iff, homogGe, Ideal.span_le]
  rintro z ⟨f, hf, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_bot]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (monomial_mem_truncIdeal_of_deg_gt m k f (by omega))

lemma toTrunc_X_mul_X_mem_homogGe (m k : ℕ) (u v : Fin m ⊕ Fin k) :
    toTrunc m k (MvPolynomial.X u * MvPolynomial.X v) ∈ homogGe m k 1 := by
  have hX : (MvPolynomial.X u : MvPolynomial (Fin m ⊕ Fin k) ℚ) * MvPolynomial.X v =
      MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  rw [hX]
  refine Ideal.subset_span ⟨Finsupp.single u 1 + Finsupp.single v 1, ?_, rfl⟩
  simp [Finset.sum_add_distrib]

/-- Finite truncated exponential in a Q-algebra. -/
noncomputable def Texp {A : Type*} [CommRing A] [Algebra ℚ A] (M : ℕ) (x : A) : A :=
  ∑ p ∈ Finset.range (M + 1), ((p.factorial : ℚ)⁻¹) • x ^ p

lemma Texp_zero {A : Type*} [CommRing A] [Algebra ℚ A] (M : ℕ) :
    Texp M (0 : A) = 1 := by
  unfold Texp
  rw [Finset.sum_range_succ']
  simp

lemma Texp_eq_of_pow_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A]
    (M K : ℕ) (hKM : K ≤ M) (x : A) (hx : x ^ (K + 1) = 0) :
    Texp M x = Texp K x := by
  unfold Texp
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun p hp hpK => ?_
  simp only [Finset.mem_range] at hp hpK
  have hpow : x ^ p = 0 := by
    rw [show p = (K + 1) + (p - (K + 1)) by omega, pow_add, hx, zero_mul]
  rw [hpow, smul_zero]

lemma Texp_add_of_mem_homogGe (m k : ℕ) {a b : TruncRing m k}
    (ha : a ∈ homogGe m k 1) (hb : b ∈ homogGe m k 1) :
    Texp (3 * m + k) (a + b) = Texp (3 * m + k) a * Texp (3 * m + k) b := by
  set M := 3 * m + k
  have hkill : ∀ i j : ℕ, M < i + j → a ^ i * b ^ j = 0 := by
    intro i j hij
    have hai : a ^ i ∈ homogGe m k (1 * i) := homogGe_pow_le m k 1 i (Ideal.pow_mem_pow ha i)
    have hbj : b ^ j ∈ homogGe m k (1 * j) := homogGe_pow_le m k 1 j (Ideal.pow_mem_pow hb j)
    have hab : a ^ i * b ^ j ∈ homogGe m k (i + j) := by
      have := homogGe_mul_le m k i j (Ideal.mul_mem_mul (by simpa using hai) (by simpa using hbj))
      exact this
    rw [homogGe_eq_bot m k (i + j) hij] at hab
    exact Ideal.mem_bot.mp hab
  -- Expand LHS using add_pow
  have hlhs : Texp M (a + b) =
      ∑ p ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (p + 1),
        (((i.factorial : ℚ)⁻¹ * ((p - i).factorial : ℚ)⁻¹) • (a ^ i * b ^ (p - i))) := by
    unfold Texp
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ p := by have := Finset.mem_range.mp hi; omega
    rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    have hch : (p.choose i : ℚ) * (i.factorial : ℚ) * ((p - i).factorial : ℚ) = (p.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi_le
    have h1 : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have h2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have h3 : ((p - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4 : (p.choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
    rw [← hch]; field_simp
  -- Expand RHS
  have hrhs : Texp M a * Texp M b =
      ∑ q ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (((q.1.factorial : ℚ)⁻¹ * (q.2.factorial : ℚ)⁻¹) • (a ^ q.1 * b ^ q.2)) := by
    unfold Texp
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul_smul_comm]
  rw [hlhs, hrhs]
  -- Filter RHS to q.1 + q.2 ≤ M (others vanish by hkill)
  have hfilt : (∑ q ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      (((q.1.factorial : ℚ)⁻¹ * (q.2.factorial : ℚ)⁻¹) • (a ^ q.1 * b ^ q.2))) =
      ∑ q ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun q => q.1 + q.2 ≤ M),
        (((q.1.factorial : ℚ)⁻¹ * (q.2.factorial : ℚ)⁻¹) • (a ^ q.1 * b ^ q.2)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq_in hq => ?_
    have hgt : M < q.1 + q.2 := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and, not_le] at hq hq_in
      exact hq hq_in
    rw [hkill q.1 q.2 hgt, smul_zero]
  rw [hfilt, Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · intro ⟨p, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro ⟨p1, i1⟩ hx1 ⟨p2, i2⟩ hx2 hEq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx1 hx2
    simp only [Prod.mk.injEq] at hEq
    have hi : i1 = i2 := hEq.1
    have hp : p1 = p2 := by omega
    subst hp; subst hi; rfl
  · intro ⟨i, j⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    refine ⟨⟨i + j, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Prod.mk.injEq, true_and]; omega
  · intro ⟨p, i⟩ _; rfl

lemma Texp_sum_of_mem_homogGe {α : Type*} (m k : ℕ) (s : Finset α) (f : α → TruncRing m k)
    (hf : ∀ x ∈ s, f x ∈ homogGe m k 1) :
    Texp (3 * m + k) (∑ x ∈ s, f x) = ∏ x ∈ s, Texp (3 * m + k) (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Texp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_mem : f a ∈ homogGe m k 1 := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∑ x ∈ s, f x ∈ homogGe m k 1 :=
      Ideal.sum_mem _ fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [Texp_add_of_mem_homogGe m k ha_mem hs_mem, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

noncomputable def xVar (m k : ℕ) (i : Fin m) : TruncRing m k :=
  toTrunc m k (MvPolynomial.X (Sum.inl i))

noncomputable def yVar (m k : ℕ) (j : Fin k) : TruncRing m k :=
  toTrunc m k (MvPolynomial.X (Sum.inr j))

lemma xVar_pow_four (m k : ℕ) (i : Fin m) : xVar m k i ^ 4 = 0 := by
  unfold xVar
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (X_inl_pow_four_mem m k i)

lemma yVar_pow_two (m k : ℕ) (j : Fin k) : yVar m k j ^ 2 = 0 := by
  unfold yVar
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (X_inr_pow_two_mem m k j)

noncomputable def BPoly (m k : ℕ) (S : Finset (Fin m)) : TruncRing m k :=
  (∏ i ∈ S, (1 - (1 / 2 : ℚ) • xVar m k i ^ 2)) *
  (∏ e ∈ S.powersetCard 2,
    (1 - (1 / 2 : ℚ) • (∏ i ∈ e, xVar m k i ^ 2) + (1 / 3 : ℚ) • (∏ i ∈ e, xVar m k i ^ 3)))

lemma Texp_half_S_sq_mul_BPoly (m k : ℕ) :
    let S_tot : TruncRing m k := ∑ v : Fin m ⊕ Fin k, toTrunc m k (MvPolynomial.X v)
    Texp (3 * m + k) ((1 / 2 : ℚ) • S_tot ^ 2) * BPoly m k Finset.univ =
      toTrunc m k (GPoly m k) := by
  classical
  intro S_tot
  -- Split (1/2) • S_tot^2 into diagonal + non-diagonal pairs
  have hS_sq : (1 / 2 : ℚ) • S_tot ^ 2 =
      (∑ i : Fin m, (1 / 2 : ℚ) • xVar m k i ^ 2) +
      (∑ j : Fin k, (1 / 2 : ℚ) • yVar m k j ^ 2) +
      (∑ e ∈ edgePairs m k, toTrunc m k (edgeMono e)) := by
    have h1 : S_tot ^ 2 = ∑ u : Fin m ⊕ Fin k, ∑ v : Fin m ⊕ Fin k,
        toTrunc m k (MvPolynomial.X u * MvPolynomial.X v) := by
      simp only [S_tot, sq, Finset.sum_mul_sum, map_mul]
    have hdiag : (∑ u : Fin m ⊕ Fin k, toTrunc m k (MvPolynomial.X u * MvPolynomial.X u)) =
        (∑ i : Fin m, xVar m k i ^ 2) + (∑ j : Fin k, yVar m k j ^ 2) := by
      rw [Fintype.sum_sum_type]
      simp [xVar, yVar, sq, map_mul]
    have hoff : (∑ u : Fin m ⊕ Fin k, ∑ v ∈ Finset.univ.filter (· ≠ u),
        toTrunc m k (MvPolynomial.X u * MvPolynomial.X v)) =
        (2 : ℚ) • (∑ e ∈ edgePairs m k, toTrunc m k (edgeMono e)) := by
      have hcard2 : ∀ e ∈ edgePairs m k,
          (∑ p ∈ ((Finset.univ : Finset ((Fin m ⊕ Fin k) × (Fin m ⊕ Fin k))).filter
            (fun p => p.2 ≠ p.1 ∧ s(p.1, p.2) = e)),
            toTrunc m k (MvPolynomial.X p.1 * MvPolynomial.X p.2)) =
          (2 : ℚ) • toTrunc m k (edgeMono e) := by
        intro e he
        simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := fun h => he (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
          have hset : (Finset.univ.filter (fun p : (Fin m ⊕ Fin k) × (Fin m ⊕ Fin k) =>
              p.2 ≠ p.1 ∧ s(p.1, p.2) = s(u, v))) = {(u, v), (v, u)} := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
            constructor
            · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨Ne.symm huv, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨huv, Or.inr ⟨rfl, rfl⟩⟩
          rw [hset, Finset.sum_pair (by intro h; exact huv (Prod.mk.inj h).1)]
          rw [edgeMono_mk, map_mul, map_mul, mul_comm (toTrunc m k (MvPolynomial.X v))]
          rw [two_smul]
      have hsum_eq : (∑ u : Fin m ⊕ Fin k, ∑ v ∈ Finset.univ.filter (· ≠ u),
          toTrunc m k (MvPolynomial.X u * MvPolynomial.X v)) =
          ∑ p ∈ (Finset.univ : Finset ((Fin m ⊕ Fin k) × (Fin m ⊕ Fin k))).filter (fun p => p.2 ≠ p.1),
            toTrunc m k (MvPolynomial.X p.1 * MvPolynomial.X p.2) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
        · intro ⟨u, v⟩ hx; simp_all
        · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; simp_all
        · intro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨u, v⟩, by simp [hp], rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      have hmaps : ∀ p ∈ (Finset.univ : Finset ((Fin m ⊕ Fin k) × (Fin m ⊕ Fin k))).filter (fun p => p.2 ≠ p.1),
          s(p.1, p.2) ∈ edgePairs m k := by
        intro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [edgePairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.isDiag_iff_proj_eq]
        exact Ne.symm hp
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [← hcard2 e he]
      congr 1; ext p; simp [and_comm]
    have hsplit : S_tot ^ 2 =
        (∑ u : Fin m ⊕ Fin k, toTrunc m k (MvPolynomial.X u * MvPolynomial.X u)) +
        (∑ u : Fin m ⊕ Fin k, ∑ v ∈ Finset.univ.filter (· ≠ u),
          toTrunc m k (MvPolynomial.X u * MvPolynomial.X v)) := by
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hu : (Finset.univ : Finset (Fin m ⊕ Fin k)) =
          insert u (Finset.univ.filter (· ≠ u)) := by
        ext v; simp [eq_comm, em]
      conv_lhs => rw [hu, Finset.sum_insert (by simp)]
    rw [hsplit, hdiag, hoff, smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, smul_smul]
    norm_num
  rw [hS_sq]
  -- Apply Texp_add and Texp_sum
  have hx_mem : ∀ i : Fin m, (1 / 2 : ℚ) • xVar m k i ^ 2 ∈ homogGe m k 1 := fun i => by
    have h := toTrunc_X_mul_X_mem_homogGe m k (Sum.inl i) (Sum.inl i)
    rw [map_mul] at h
    have hsq : xVar m k i ^ 2 =
        toTrunc m k (MvPolynomial.X (Sum.inl i)) * toTrunc m k (MvPolynomial.X (Sum.inl i)) := sq _
    rw [hsq, ← one_mul (toTrunc m k (MvPolynomial.X (Sum.inl i)) * toTrunc m k (MvPolynomial.X (Sum.inl i))),
      ← smul_mul_assoc]
    exact Ideal.mul_mem_left _ _ h
  have hy_mem : ∀ j : Fin k, (1 / 2 : ℚ) • yVar m k j ^ 2 ∈ homogGe m k 1 := fun j => by
    rw [yVar_pow_two, smul_zero]; exact Ideal.zero_mem _
  have he_mem : ∀ e ∈ edgePairs m k, toTrunc m k (edgeMono e) ∈ homogGe m k 1 := fun e _ => by
    induction e using Sym2.ind with
    | _ u v => exact toTrunc_X_mul_X_mem_homogGe m k u v
  rw [Texp_add_of_mem_homogGe m k
        (Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => hx_mem i) (Ideal.sum_mem _ fun j _ => hy_mem j))
        (Ideal.sum_mem _ he_mem),
      Texp_add_of_mem_homogGe m k
        (Ideal.sum_mem _ fun i _ => hx_mem i)
        (Ideal.sum_mem _ fun j _ => hy_mem j),
      Texp_sum_of_mem_homogGe m k _ _ (fun i _ => hx_mem i),
      Texp_sum_of_mem_homogGe m k _ _ (fun j _ => hy_mem j),
      Texp_sum_of_mem_homogGe m k _ _ he_mem]
  -- Simplify y factors to 1
  have hy_prod : (∏ j : Fin k, Texp (3 * m + k) ((1 / 2 : ℚ) • yVar m k j ^ 2)) = 1 :=
    Finset.prod_eq_one fun j _ => by rw [yVar_pow_two, smul_zero, Texp_zero]
  rw [hy_prod, mul_one]
  -- Simplify x factors: Texp ((1/2) x_i^2) * (1 - (1/2) x_i^2) = 1
  have hx_cancel : (∏ i : Fin m, Texp (3 * m + k) ((1 / 2 : ℚ) • xVar m k i ^ 2)) *
      (∏ i : Fin m, (1 - (1 / 2 : ℚ) • xVar m k i ^ 2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    have hM1 : 1 ≤ 3 * m + k := by
      have hm : 0 < m := Fin.pos i; omega
    have hpow2 : ((1 / 2 : ℚ) • xVar m k i ^ 2) ^ 2 = 0 := by
      rw [smul_pow, ← pow_mul, xVar_pow_four, smul_zero]
    rw [Texp_eq_of_pow_eq_zero (3 * m + k) 1 hM1 _ hpow2]
    unfold Texp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one]
    have hmul : (1 + (1 / 2 : ℚ) • xVar m k i ^ 2) * (1 - (1 / 2 : ℚ) • xVar m k i ^ 2) =
        1 - ((1 / 2 : ℚ) * (1 / 2 : ℚ)) • xVar m k i ^ 4 := by
      have h4 : xVar m k i ^ 2 * xVar m k i ^ 2 = xVar m k i ^ 4 := by ring
      rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, mul_smul_comm, one_mul, smul_mul_assoc,
        mul_smul_comm, smul_smul, h4]
      abel
    rw [hmul, xVar_pow_four, smul_zero, sub_zero]
  -- Split edgePairs into Fin m-Fin m edges and edges touching Fin k
  let p_mm : Sym2 (Fin m ⊕ Fin k) → Prop := fun e => ∃ i1 i2 : Fin m, e = s(Sum.inl i1, Sum.inl i2)
  let E_mm := (edgePairs m k).filter p_mm
  let E_rest := (edgePairs m k).filter (fun e => ¬ p_mm e)
  have hE_split : (∏ e ∈ edgePairs m k, Texp (3 * m + k) (toTrunc m k (edgeMono e))) =
      (∏ e ∈ E_mm, Texp (3 * m + k) (toTrunc m k (edgeMono e))) *
      (∏ e ∈ E_rest, Texp (3 * m + k) (toTrunc m k (edgeMono e))) :=
    (Finset.prod_filter_mul_prod_filter_not (edgePairs m k) p_mm _).symm
  have hG_split : toTrunc m k (GPoly m k) =
      (∏ e ∈ E_mm, (1 + toTrunc m k (edgeMono e))) *
      (∏ e ∈ E_rest, (1 + toTrunc m k (edgeMono e))) := by
    unfold GPoly
    rw [map_prod, ← Finset.prod_filter_mul_prod_filter_not (edgePairs m k) p_mm]
    simp only [map_add, map_one]; rfl
  -- On E_rest, (edgeMono e)^2 = 0 so Texp = 1 + edgeMono e
  have hrest_eq : (∏ e ∈ E_rest, Texp (3 * m + k) (toTrunc m k (edgeMono e))) =
      ∏ e ∈ E_rest, (1 + toTrunc m k (edgeMono e)) := by
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [E_rest, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hsq : toTrunc m k (edgeMono s(u, v)) ^ 2 = 0 := by
        rw [edgeMono_mk, map_mul, mul_pow]
        cases u with
        | inr j =>
          have : toTrunc m k (MvPolynomial.X (Sum.inr j)) ^ 2 = 0 := yVar_pow_two m k j
          rw [this, zero_mul]
        | inl i =>
          cases v with
          | inl i2 => exfalso; exact he.2 ⟨i, i2, rfl⟩
          | inr j =>
            have : toTrunc m k (MvPolynomial.X (Sum.inr j)) ^ 2 = 0 := yVar_pow_two m k j
            rw [this, mul_zero]
      have hM1 : 1 ≤ 3 * m + k := by
        cases u with
        | inr j => have := Fin.pos j; omega
        | inl i => have := Fin.pos i; omega
      rw [Texp_eq_of_pow_eq_zero (3 * m + k) 1 hM1 _ hsq]
      unfold Texp
      simp [Finset.sum_range_succ]
  -- On E_mm, pair with powersetCard 2 of Fin m!
  have hmm_eq : (∏ e ∈ E_mm, Texp (3 * m + k) (toTrunc m k (edgeMono e))) *
      (∏ e ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
        (1 - (1 / 2 : ℚ) • (∏ i ∈ e, xVar m k i ^ 2) + (1 / 3 : ℚ) • (∏ i ∈ e, xVar m k i ^ 3))) =
      ∏ e ∈ E_mm, (1 + toTrunc m k (edgeMono e)) := by
    -- Reindex powersetCard 2 of Fin m onto E_mm
    have hreindex : (∏ e ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
        (1 - (1 / 2 : ℚ) • (∏ i ∈ e, xVar m k i ^ 2) + (1 / 3 : ℚ) • (∏ i ∈ e, xVar m k i ^ 3))) =
        ∏ e ∈ E_mm,
          (1 - (1 / 2 : ℚ) • toTrunc m k (edgeMono e) ^ 2 +
            (1 / 3 : ℚ) • toTrunc m k (edgeMono e) ^ 3) := by
      symm
      refine Finset.prod_bij (fun e he =>
        (Finset.univ : Finset (Fin m)).filter (fun i => Sum.inl i ∈ e)) ?_ ?_ ?_ ?_
      · intro e he
        simp only [E_mm, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he.2 with ⟨i1, i2, rfl⟩
        have hne : i1 ≠ i2 := fun h => he.1 (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
        have hset : (Finset.univ : Finset (Fin m)).filter
            (fun i => (Sum.inl i : Fin m ⊕ Fin k) ∈ s(Sum.inl i1, Sum.inl i2)) = {i1, i2} := by
          ext i; simp [Sym2.mem_iff]
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, hset,
          Finset.card_pair hne]
      · intro e1 he1 e2 he2 hEq
        simp only [E_mm, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
        rcases he1.2 with ⟨i1, j1, rfl⟩
        rcases he2.2 with ⟨i2, j2, rfl⟩
        have h1 : (Finset.univ : Finset (Fin m)).filter
            (fun i => (Sum.inl i : Fin m ⊕ Fin k) ∈ s(Sum.inl i1, Sum.inl j1)) = {i1, j1} := by
          ext i; simp [Sym2.mem_iff]
        have h2 : (Finset.univ : Finset (Fin m)).filter
            (fun i => (Sum.inl i : Fin m ⊕ Fin k) ∈ s(Sum.inl i2, Sum.inl j2)) = {i2, j2} := by
          ext i; simp [Sym2.mem_iff]
        rw [h1, h2] at hEq
        have hi1 : i1 ∈ ({i2, j2} : Finset (Fin m)) := by rw [← hEq]; simp
        have hj1 : j1 ∈ ({i2, j2} : Finset (Fin m)) := by rw [← hEq]; simp
        have hi2 : i2 ∈ ({i1, j1} : Finset (Fin m)) := by rw [hEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1 hi2
        rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
        · exact False.elim (he1.1 (Sym2.mk_isDiag_iff.mpr rfl))
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (he1.1 (Sym2.mk_isDiag_iff.mpr rfl))
      · intro s hs
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
        rcases Finset.card_eq_two.mp hs with ⟨i1, i2, hne, rfl⟩
        refine ⟨s(Sum.inl i1, Sum.inl i2), ?_, ?_⟩
        · simp only [E_mm, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            Sym2.isDiag_iff_proj_eq]
          exact ⟨by intro h; exact hne (Sum.inl.inj h), ⟨i1, i2, rfl⟩⟩
        · ext i; simp [Sym2.mem_iff]
      · intro e he
        simp only [E_mm, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rcases he.2 with ⟨i1, i2, rfl⟩
        have hne : i1 ≠ i2 := fun h => he.1 (by subst h; exact Sym2.isDiag_iff_proj_eq.mpr rfl)
        have hset : (Finset.univ : Finset (Fin m)).filter
            (fun i => (Sum.inl i : Fin m ⊕ Fin k) ∈ s(Sum.inl i1, Sum.inl i2)) = {i1, i2} := by
          ext i; simp [Sym2.mem_iff]
        rw [hset, Finset.prod_pair hne, Finset.prod_pair hne, edgeMono_mk, map_mul, mul_pow, mul_pow]
        rfl
    rw [hreindex, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e he => ?_
    simp only [E_mm, edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he.2 with ⟨i1, i2, rfl⟩
    have hM3 : 3 ≤ 3 * m + k := by have := Fin.pos i1; omega
    set z := toTrunc m k (edgeMono s(Sum.inl i1, Sum.inl i2))
    have hz4 : z ^ 4 = 0 := by
      change (xVar m k i1 * xVar m k i2) ^ 4 = 0
      rw [mul_pow, xVar_pow_four, zero_mul]
    rw [Texp_eq_of_pow_eq_zero (3 * m + k) 3 hM3 z hz4]
    unfold Texp
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show (3 : ℕ).factorial = 6 by decide, Nat.cast_one, Nat.cast_ofNat,
      inv_one, one_smul, pow_zero, pow_one]
    have hz5 : z ^ 5 = 0 := by rw [pow_succ, hz4, zero_mul]
    have hz6 : z ^ 6 = 0 := by rw [pow_succ, hz5, zero_mul]
    have hmul : (1 + z + (2 : ℚ)⁻¹ • z ^ 2 + (6 : ℚ)⁻¹ • z ^ 3) *
        (1 - (1 / 2 : ℚ) • z ^ 2 + (1 / 3 : ℚ) • z ^ 3) =
        1 + z + (1 / 12 : ℚ) • z ^ 4 + (1 / 12 : ℚ) • z ^ 5 + (1 / 18 : ℚ) • z ^ 6 := by
      have hz23 : z ^ 2 * z ^ 3 = z ^ 5 := by ring
      have hz32 : z ^ 3 * z ^ 2 = z ^ 5 := by ring
      have hz22 : z ^ 2 * z ^ 2 = z ^ 4 := by ring
      have hz33 : z ^ 3 * z ^ 3 = z ^ 6 := by ring
      have hz12 : z * z ^ 2 = z ^ 3 := by ring
      have hz13 : z * z ^ 3 = z ^ 4 := by ring
      simp only [add_mul, mul_add, mul_sub, one_mul, mul_one,
        mul_smul_comm, smul_mul_assoc,
        hz23, hz32, hz22, hz33, hz12, hz13]
      module
    rw [hmul]
    simp only [hz4, hz5, hz6, smul_zero, add_zero]
  unfold BPoly
  rw [hE_split, hG_split, hrest_eq]
  calc (∏ i : Fin m, Texp (3 * m + k) ((1 / 2 : ℚ) • xVar m k i ^ 2)) *
        ((∏ e ∈ E_mm, Texp (3 * m + k) (toTrunc m k (edgeMono e))) *
          ∏ e ∈ E_rest, (1 + toTrunc m k (edgeMono e))) *
        ((∏ i : Fin m, (1 - (1 / 2 : ℚ) • xVar m k i ^ 2)) *
          ∏ e ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            (1 - (1 / 2 : ℚ) • (∏ i ∈ e, xVar m k i ^ 2) +
              (1 / 3 : ℚ) • (∏ i ∈ e, xVar m k i ^ 3)))
      = ((∏ i : Fin m, Texp (3 * m + k) ((1 / 2 : ℚ) • xVar m k i ^ 2)) *
          (∏ i : Fin m, (1 - (1 / 2 : ℚ) • xVar m k i ^ 2))) *
        ((∏ e ∈ E_mm, Texp (3 * m + k) (toTrunc m k (edgeMono e))) *
          ∏ e ∈ (Finset.univ : Finset (Fin m)).powersetCard 2,
            (1 - (1 / 2 : ℚ) • (∏ i ∈ e, xVar m k i ^ 2) +
              (1 / 3 : ℚ) • (∏ i ∈ e, xVar m k i ^ 3))) *
        ∏ e ∈ E_rest, (1 + toTrunc m k (edgeMono e)) := by ring
    _ = 1 * (∏ e ∈ E_mm, (1 + toTrunc m k (edgeMono e))) *
        ∏ e ∈ E_rest, (1 + toTrunc m k (edgeMono e)) := by rw [hx_cancel, hmm_eq]
    _ = (∏ e ∈ E_mm, (1 + toTrunc m k (edgeMono e))) *
        ∏ e ∈ E_rest, (1 + toTrunc m k (edgeMono e)) := by rw [one_mul]

lemma BPoly_insert_factor (m k : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∉ S) :
    BPoly m k (insert a S) =
      BPoly m k S *
        (1 - (1 / 2 : ℚ) • xVar m k a ^ 2 +
          ∑ b ∈ S, (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2) +
            (1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) := by
  classical
  have hpc : (insert a S).powersetCard 2 =
      S.powersetCard 2 ∪ S.image (fun b => {a, b}) := by
    ext e
    simp only [Finset.mem_powersetCard, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hsub, hcard⟩
      by_cases hae : a ∈ e
      · right
        rcases Finset.card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hae
        rcases hae with rfl | rfl
        · refine ⟨v, ?_, rfl⟩
          have hv : v ∈ insert a S := hsub (by simp)
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · exact absurd rfl huv
          · exact hvS
        · refine ⟨u, ?_, Finset.pair_comm a u⟩
          have hu : u ∈ insert a S := hsub (by simp)
          rcases Finset.mem_insert.mp hu with rfl | huS
          · exact absurd rfl huv
          · exact huS
      · left
        refine ⟨fun x hx => ?_, hcard⟩
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hxS
        · exact absurd hx hae
        · exact hxS
    · rintro (⟨hsub, hcard⟩ | ⟨b, hb, rfl⟩)
      · exact ⟨hsub.trans (Finset.subset_insert a S), hcard⟩
      · have hab : a ≠ b := fun h => ha (h ▸ hb)
        refine ⟨?_, Finset.card_pair hab⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hb
  have hdisj : Disjoint (S.powersetCard 2) (S.image (fun b => {a, b})) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_powersetCard] at he1
    simp only [Finset.mem_image] at he2
    rcases he2 with ⟨b, _, rfl⟩
    exact ha (he1.1 (by simp))
  have hinj : Set.InjOn (fun b : Fin m => ({a, b} : Finset (Fin m))) (S : Set (Fin m)) := by
    intro b1 hb1 b2 hb2 hEq
    dsimp only at hEq
    have hab1 : a ≠ b1 := fun h => ha (h ▸ hb1)
    have hmem : b1 ∈ ({a, b2} : Finset (Fin m)) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left (Ne.symm hab1)
  have hprod_S : ∀ T : Finset (Fin m), a ∉ T →
      (1 - (1 / 2 : ℚ) • xVar m k a ^ 2) *
      (∏ b ∈ T, (1 - (1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2) +
        (1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) =
      1 - (1 / 2 : ℚ) • xVar m k a ^ 2 +
        ∑ b ∈ T, (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2) +
          (1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hb ihT =>
      have hT' : a ∉ T := fun h => hT (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hb, Finset.sum_insert hb, ← mul_assoc, mul_comm _ (1 - _ + _),
        mul_assoc, ihT hT']
      set xa := xVar m k a
      set xb := xVar m k b
      set db := -(1 / 2 : ℚ) • (xa ^ 2 * xb ^ 2) + (1 / 3 : ℚ) • (xa ^ 3 * xb ^ 3)
      have hxa4 : xa ^ 4 = 0 := xVar_pow_four m k a
      have hxa5 : xa ^ 5 = 0 := by rw [pow_succ, hxa4, zero_mul]
      have hxa6 : xa ^ 6 = 0 := by rw [pow_succ, hxa5, zero_mul]
      have hkill_sum : ∀ c ∈ T,
          db * (-(1 / 2 : ℚ) • (xa ^ 2 * xVar m k c ^ 2) +
            (1 / 3 : ℚ) • (xa ^ 3 * xVar m k c ^ 3)) = 0 := by
        intro c _
        dsimp only [db]
        simp only [add_mul, mul_add, smul_mul_smul_comm]
        have t1 : (xa ^ 2 * xb ^ 2) * (xa ^ 2 * xVar m k c ^ 2) = 0 := by
          calc _ = xa ^ 4 * (xb ^ 2 * xVar m k c ^ 2) := by ring
            _ = 0 := by rw [hxa4, zero_mul]
        have t2 : (xa ^ 2 * xb ^ 2) * (xa ^ 3 * xVar m k c ^ 3) = 0 := by
          calc _ = xa ^ 5 * (xb ^ 2 * xVar m k c ^ 3) := by ring
            _ = 0 := by rw [hxa5, zero_mul]
        have t3 : (xa ^ 3 * xb ^ 3) * (xa ^ 2 * xVar m k c ^ 2) = 0 := by
          calc _ = xa ^ 5 * (xb ^ 3 * xVar m k c ^ 2) := by ring
            _ = 0 := by rw [hxa5, zero_mul]
        have t4 : (xa ^ 3 * xb ^ 3) * (xa ^ 3 * xVar m k c ^ 3) = 0 := by
          calc _ = xa ^ 6 * (xb ^ 3 * xVar m k c ^ 3) := by ring
            _ = 0 := by rw [hxa6, zero_mul]
        rw [t1, t2, t3, t4]; simp
      have hkill_xa : db * ((1 / 2 : ℚ) • xa ^ 2) = 0 := by
        dsimp only [db]
        simp only [add_mul, smul_mul_smul_comm]
        have t1 : (xa ^ 2 * xb ^ 2) * xa ^ 2 = 0 := by
          calc _ = xa ^ 4 * xb ^ 2 := by ring
            _ = 0 := by rw [hxa4, zero_mul]
        have t2 : (xa ^ 3 * xb ^ 3) * xa ^ 2 = 0 := by
          calc _ = xa ^ 5 * xb ^ 3 := by ring
            _ = 0 := by rw [hxa5, zero_mul]
        rw [t1, t2]; simp
      have hbig : (1 - (1 / 2 : ℚ) • (xa ^ 2 * xb ^ 2) + (1 / 3 : ℚ) • (xa ^ 3 * xb ^ 3)) =
          1 + db := by
        dsimp only [db]; rw [sub_eq_add_neg, neg_smul]; abel
      rw [hbig, add_mul, one_mul, mul_add, mul_sub, mul_one, hkill_xa, sub_zero,
        Finset.mul_sum, Finset.sum_eq_zero hkill_sum, add_zero]
      abel
  unfold BPoly
  rw [Finset.prod_insert ha, hpc, Finset.prod_union hdisj, Finset.prod_image hinj]
  have hpair_prod : (∏ b ∈ S, (1 - (1 / 2 : ℚ) • (∏ i ∈ ({a, b} : Finset (Fin m)), xVar m k i ^ 2) +
      (1 / 3 : ℚ) • (∏ i ∈ ({a, b} : Finset (Fin m)), xVar m k i ^ 3))) =
      ∏ b ∈ S, (1 - (1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2) +
        (1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3)) := by
    refine Finset.prod_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    rw [Finset.prod_pair hab, Finset.prod_pair hab]
  rw [hpair_prod]
  have hcomm : ∀ (x1 x2 x3 x4 : TruncRing m k), x3 * x1 * (x2 * x4) = x1 * x2 * (x3 * x4) :=
    fun _ _ _ _ => by ring
  rw [hcomm, hprod_S S ha]

/-- Inductive expansion of BPoly S. -/
lemma BPoly_eq_sum (m k : ℕ) (S : Finset (Fin m)) :
    BPoly m k S =
      ∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset,
        (P3 U3.card * P2 U2.card) •
          ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hpc0 : (∅ : Finset (Fin m)).powersetCard 2 = ∅ := by
      ext e; simp; intro he; rw [he]; simp
    simp [BPoly, P3, P2, hpc0]
  | insert a S ha ih =>
    rw [BPoly_insert_factor m k S a ha, ih]
    -- Helper: multiplying monomial (U3, U2) by x_b^2 or x_b^3 vanishes if b ∈ U3 ∪ U2
    have hkill_b2 : ∀ (U3 U2 : Finset (Fin m)) (b : Fin m), b ∈ U3 ∪ U2 →
        ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) * xVar m k b ^ 2 = 0 := by
      intro U3 U2 b hb
      rcases Finset.mem_union.mp hb with hb3 | hb2
      · rw [← Finset.mul_prod_erase U3 _ hb3]
        have h5 : xVar m k b ^ 3 * xVar m k b ^ 2 = 0 := by
          rw [← pow_add, show 3 + 2 = 4 + 1 by rfl, pow_add, xVar_pow_four, zero_mul]
        calc _ = (xVar m k b ^ 3 * xVar m k b ^ 2) *
              ((∏ i ∈ U3.erase b, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) := by ring
          _ = 0 := by rw [h5, zero_mul]
      · rw [← Finset.mul_prod_erase U2 _ hb2]
        have h4 : xVar m k b ^ 2 * xVar m k b ^ 2 = 0 := by
          rw [← pow_add, xVar_pow_four]
        calc _ = (xVar m k b ^ 2 * xVar m k b ^ 2) *
              ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2.erase b, xVar m k i ^ 2)) := by ring
          _ = 0 := by rw [h4, zero_mul]
    have hkill_b3 : ∀ (U3 U2 : Finset (Fin m)) (b : Fin m), b ∈ U3 ∪ U2 →
        ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) * xVar m k b ^ 3 = 0 := by
      intro U3 U2 b hb
      have : xVar m k b ^ 3 = xVar m k b ^ 2 * xVar m k b := by ring
      rw [this, ← mul_assoc, hkill_b2 U3 U2 b hb, zero_mul]
    -- Split RHS sum over (insert a S) into 3 disjoint cases:
    -- (1) a ∉ U3' ∪ U2', (2) a ∈ U2', (3) a ∈ U3'
    let term : Finset (Fin m) → Finset (Fin m) → TruncRing m k := fun U3 U2 =>
      (P3 U3.card * P2 U2.card) • ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2))
    have hRHS_split :
        (∑ U3 ∈ (insert a S).powerset, ∑ U2 ∈ ((insert a S) \ U3).powerset, term U3 U2) =
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 U2) +
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 (insert a U2)) +
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term (insert a U3) U2) := by
      rw [Finset.powerset_insert, Finset.sum_union]
      · have hpart1 : (∑ U3 ∈ S.powerset, ∑ U2 ∈ ((insert a S) \ U3).powerset, term U3 U2) =
            (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 U2) +
            (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 (insert a U2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun U3 hU3 => ?_
          have haU3 : a ∉ U3 := fun h => ha (Finset.mem_powerset.mp hU3 h)
          have hsdiff : (insert a S) \ U3 = insert a (S \ U3) := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hxS, hxU3⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxS, hxU3⟩
            · rintro (rfl | ⟨hxS, hxU3⟩)
              · exact ⟨Or.inl rfl, haU3⟩
              · exact ⟨Or.inr hxS, hxU3⟩
          rw [hsdiff, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
          · intro V1 hV1 V2 hV2 hEq
            have ha1 : a ∉ V1 := fun h => ha (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hV1 h)).1
            have ha2 : a ∉ V2 := fun h => ha (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hV2 h)).1
            ext x
            have := Finset.ext_iff.mp hEq x
            simp only [Finset.mem_insert] at this
            constructor
            · intro hx; exact (this.mp (Or.inr hx)).resolve_left (fun h => ha1 (h ▸ hx))
            · intro hx; exact (this.mpr (Or.inr hx)).resolve_left (fun h => ha2 (h ▸ hx))
          · rw [Finset.disjoint_left]
            intro V hV1 hV2
            simp only [Finset.mem_image] at hV2
            rcases hV2 with ⟨W, _, rfl⟩
            exact ha (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hV1 (Finset.mem_insert_self a W))).1
        have hpart2 : (∑ U3 ∈ S.powerset.image (insert a),
            ∑ U2 ∈ ((insert a S) \ U3).powerset, term U3 U2) =
            ∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term (insert a U3) U2 := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun U3 hU3 => ?_
            have hsdiff : (insert a S) \ (insert a U3) = S \ U3 := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxS, hnot⟩
                · exact absurd (Or.inl rfl) hnot
                · exact ⟨hxS, fun h => hnot (Or.inr h)⟩
              · rintro ⟨hxS, hxU3⟩
                exact ⟨Or.inr hxS, by rintro (rfl | h); exact ha hxS; exact hxU3 h⟩
            rw [hsdiff]
          · intro V1 hV1 V2 hV2 hEq
            have ha1 : a ∉ V1 := fun h => ha (Finset.mem_powerset.mp hV1 h)
            have ha2 : a ∉ V2 := fun h => ha (Finset.mem_powerset.mp hV2 h)
            ext x
            have := Finset.ext_iff.mp hEq x
            simp only [Finset.mem_insert] at this
            constructor
            · intro hx; exact (this.mp (Or.inr hx)).resolve_left (fun h => ha1 (h ▸ hx))
            · intro hx; exact (this.mpr (Or.inr hx)).resolve_left (fun h => ha2 (h ▸ hx))
        rw [hpart1, hpart2]
      · rw [Finset.disjoint_left]
        intro V hV1 hV2
        simp only [Finset.mem_image] at hV2
        rcases hV2 with ⟨W, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hV1 (Finset.mem_insert_self a W))
    change _ = ∑ U3 ∈ (insert a S).powerset, ∑ U2 ∈ ((insert a S) \ U3).powerset, term U3 U2
    rw [hRHS_split]
    -- Expand LHS product into 4 parts matching the 3 parts on RHS
    have hLHS_split :
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 U2) *
          (1 - (1 / 2 : ℚ) • xVar m k a ^ 2 +
            ∑ b ∈ S, (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2) +
              (1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) =
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 U2) +
        ((∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset,
            term U3 U2 * (-(1 / 2 : ℚ) • xVar m k a ^ 2)) +
          (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ S,
            term U3 U2 * (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2)))) +
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ S,
          term U3 U2 * ((1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) := by
      have h1 : (1 - (1 / 2 : ℚ) • xVar m k a ^ 2 +
            ∑ b ∈ S, (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2) +
              (1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) =
          1 + (-(1 / 2 : ℚ) • xVar m k a ^ 2) +
            (∑ b ∈ S, (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2))) +
            (∑ b ∈ S, ((1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) := by
        rw [Finset.sum_add_distrib, sub_eq_add_neg, neg_smul]; abel
      rw [h1, mul_add, mul_add, mul_add, mul_one]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      abel
    change (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 U2) * _ = _
    rw [hLHS_split]
    -- Match part 2 (a ∈ U2') and part 3 (a ∈ U3')
    have hmatch2 :
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset,
          term U3 U2 * (-(1 / 2 : ℚ) • xVar m k a ^ 2)) +
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ S,
          term U3 U2 * (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2))) =
        ∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term U3 (insert a U2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U3 hU3 => ?_
      -- Rewrite the double sum over (U2, b) by reindexing to (U2' = insert b U2, b ∈ U2')
      have hreidx2 :
          (∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ S,
            term U3 U2 * (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2))) =
          ∑ U2' ∈ (S \ U3).powerset,
            ∑ b ∈ U2',
              (P3 U3.card * (-(1 / 2 : ℚ) * P2 (U2'.card - 1))) •
                ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ insert a U2', xVar m k i ^ 2)) := by
        -- Drop b ∈ U3 ∪ U2 (they vanish by hkill_b2)
        have hdrop : ∀ U2 ∈ (S \ U3).powerset,
            (∑ b ∈ S, term U3 U2 * (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2))) =
            ∑ b ∈ (S \ U3) \ U2,
              term U3 U2 * (-(1 / 2 : ℚ) • (xVar m k a ^ 2 * xVar m k b ^ 2)) := by
          intro U2 hU2
          symm
          refine Finset.sum_subset (by intro b hb; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1) ?_
          intro b hbS hnot
          have hmem : b ∈ U3 ∪ U2 := by
            simp only [Finset.mem_sdiff, Finset.mem_union] at hnot ⊢
            tauto
          dsimp only [term]
          rw [mul_smul_comm, smul_mul_assoc]
          have h0 : ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) *
              (xVar m k a ^ 2 * xVar m k b ^ 2) = 0 := by
            calc _ = (((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) *
                  xVar m k b ^ 2) * xVar m k a ^ 2 := by ring
              _ = 0 := by rw [hkill_b2 U3 U2 b hmem, zero_mul]
          rw [h0, smul_zero, smul_zero]
        rw [Finset.sum_congr rfl hdrop, Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨U2, b⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hp ⊢
          refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr hp.2.1, hp.1⟩, Finset.mem_insert_self b U2⟩
        · intro ⟨U2a, ba⟩ hpa ⟨U2b, bb⟩ hpb hEq
          simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hpa hpb
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
          rcases hEq with ⟨hU, hb⟩
          subst hb
          have hU' : U2a = U2b := by
            ext x
            have := Finset.ext_iff.mp hU x
            simp only [Finset.mem_insert] at this
            constructor
            · intro hx; exact (this.mp (Or.inr hx)).resolve_left (fun h => hpa.2.2 (h ▸ hx))
            · intro hx; exact (this.mpr (Or.inr hx)).resolve_left (fun h => hpb.2.2 (h ▸ hx))
          subst hU'; rfl
        · intro ⟨U2', b⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
          refine ⟨⟨U2'.erase b, b⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff]
            exact ⟨(Finset.erase_subset b U2').trans hp.1, ⟨Finset.mem_sdiff.mp (hp.1 hp.2), Finset.notMem_erase b U2'⟩⟩
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, Finset.insert_erase hp.2, and_self]
        · intro ⟨U2, b⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hp
          have hb_not : b ∉ U2 := hp.2.2
          have ha_not : a ∉ insert b U2 := by
            intro h
            rcases Finset.mem_insert.mp h with rfl | hU2
            · exact ha hp.2.1.1
            · exact ha (Finset.mem_sdiff.mp (hp.1 hU2)).1
          dsimp only [term]
          rw [Finset.card_insert_of_notMem hb_not, Nat.add_sub_cancel,
            Finset.prod_insert ha_not, Finset.prod_insert hb_not,
            smul_mul_smul_comm]
          have hcoef : (P3 U3.card * P2 U2.card) * (-1 / 2 : ℚ) =
              P3 U3.card * (-1 / 2 * P2 U2.card) := by ring
          have hneg : -(1 / 2 : ℚ) = (-1 / 2 : ℚ) := by ring
          rw [hneg, hcoef]
          congr 1; ring
      rw [hreidx2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U2 hU2 => ?_
      have haU2 : a ∉ U2 := fun h => ha (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU2 h)).1
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      dsimp only [term]
      rw [Finset.card_insert_of_notMem haU2, Finset.prod_insert haU2, smul_mul_smul_comm]
      have hmono : ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) * xVar m k a ^ 2 =
          (∏ i ∈ U3, xVar m k i ^ 3) * (xVar m k a ^ 2 * ∏ i ∈ U2, xVar m k i ^ 2) := by ring
      rw [hmono, ← add_smul]
      congr 1
      cases hcard : U2.card with
      | zero => simp [P2]; ring
      | succ c =>
        rw [Nat.add_sub_cancel]
        rw [P2]
        push_cast; ring
    have hmatch3 :
        (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ S,
          term U3 U2 * ((1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) =
        ∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term (insert a U3) U2 := by
      -- Drop b ∈ U3 ∪ U2 (they vanish by hkill_b3)
      have hdrop : ∀ U3 ∈ S.powerset, ∀ U2 ∈ (S \ U3).powerset,
          (∑ b ∈ S, term U3 U2 * ((1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) =
          ∑ b ∈ (S \ U3) \ U2,
            term U3 U2 * ((1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3)) := by
        intro U3 _ U2 _
        symm
        refine Finset.sum_subset (by intro b hb; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).1) ?_
        intro b hbS hnot
        have hmem : b ∈ U3 ∪ U2 := by
          simp only [Finset.mem_sdiff, Finset.mem_union] at hnot ⊢
          tauto
        dsimp only [term]
        rw [mul_smul_comm, smul_mul_assoc]
        have h0 : ((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) *
            (xVar m k a ^ 3 * xVar m k b ^ 3) = 0 := by
          calc _ = (((∏ i ∈ U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) *
                xVar m k b ^ 3) * xVar m k a ^ 3 := by ring
            _ = 0 := by rw [hkill_b3 U3 U2 b hmem, zero_mul]
        rw [h0, smul_zero, smul_zero]
      have h1 : (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ S,
            term U3 U2 * ((1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3))) =
          ∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ (S \ U3) \ U2,
            term U3 U2 * ((1 / 3 : ℚ) • (xVar m k a ^ 3 * xVar m k b ^ 3)) :=
        Finset.sum_congr rfl fun U3 hU3 => Finset.sum_congr rfl fun U2 hU2 => hdrop U3 hU3 U2 hU2
      rw [h1]
      -- Rewrite RHS: term (insert a U3) U2 = ∑ b ∈ U3, ...
      have hRHS3 : (∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, term (insert a U3) U2) =
          ∑ U3 ∈ S.powerset, ∑ U2 ∈ (S \ U3).powerset, ∑ b ∈ U3,
            ((1 / 3 : ℚ) * P3 (U3.card - 1) * P2 U2.card) •
              ((∏ i ∈ insert a U3, xVar m k i ^ 3) * (∏ i ∈ U2, xVar m k i ^ 2)) := by
        refine Finset.sum_congr rfl fun U3 hU3 => Finset.sum_congr rfl fun U2 _ => ?_
        have haU3 : a ∉ U3 := fun h => ha (Finset.mem_powerset.mp hU3 h)
        rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        dsimp only [term]
        rw [Finset.card_insert_of_notMem haU3]
        congr 1
        cases hcard : U3.card with
        | zero => simp [P3]
        | succ c =>
          rw [Nat.add_sub_cancel, P3]
          push_cast; ring
      rw [hRHS3]
      -- Now match the two triple sums by bijection (U3, U2, b) ↦ (insert b U3, U2, b)
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨⟨insert p.2 p.1.1, p.1.2⟩, p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨⟨U3, U2⟩, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hp ⊢
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨hp.2.1.1, hp.1.1⟩, fun x hx => ?_⟩,
          Finset.mem_insert_self b U3⟩
        have hxS := Finset.mem_sdiff.mp (hp.1.2 hx)
        exact Finset.mem_sdiff.mpr ⟨hxS.1, fun h => by
          rcases Finset.mem_insert.mp h with rfl | hxU3
          · exact hp.2.2 hx
          · exact hxS.2 hxU3⟩
      · intro ⟨⟨U3a, U2a⟩, ba⟩ hpa ⟨⟨U3b, U2b⟩, bb⟩ hpb hEq
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hpa hpb
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
        rcases hEq with ⟨h1, hb⟩
        subst hb
        rcases h1 with ⟨hU3, hU2⟩
        subst hU2
        have hU3' : U3a = U3b := by
          ext x
          have := Finset.ext_iff.mp hU3 x
          simp only [Finset.mem_insert] at this
          constructor
          · intro hx; exact (this.mp (Or.inr hx)).resolve_left (fun h => hpa.2.1.2 (h ▸ hx))
          · intro hx; exact (this.mpr (Or.inr hx)).resolve_left (fun h => hpb.2.1.2 (h ▸ hx))
        subst hU3'; rfl
      · intro ⟨⟨U3', U2⟩, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powerset] at hp
        refine ⟨⟨⟨U3'.erase b, U2⟩, b⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff]
          refine ⟨⟨(Finset.erase_subset b U3').trans hp.1.1, fun x hx => ?_⟩,
            ⟨⟨hp.1.1 hp.2, Finset.notMem_erase b U3'⟩, fun hbU2 =>
              (Finset.mem_sdiff.mp (hp.1.2 hbU2)).2 hp.2⟩⟩
          have hxS := Finset.mem_sdiff.mp (hp.1.2 hx)
          exact Finset.mem_sdiff.mpr ⟨hxS.1, fun h => hxS.2 (Finset.erase_subset b U3' h)⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, Finset.insert_erase hp.2, and_self]
      · intro ⟨⟨U3, U2⟩, b⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_sdiff] at hp
        have hb_not : b ∉ U3 := hp.2.1.2
        have ha_not : a ∉ insert b U3 := by
          intro h
          rcases Finset.mem_insert.mp h with rfl | hU3
          · exact ha hp.2.1.1
          · exact ha (hp.1.1 hU3)
        dsimp only [term]
        rw [Finset.card_insert_of_notMem hb_not, Nat.add_sub_cancel,
          Finset.prod_insert ha_not, Finset.prod_insert hb_not, smul_mul_smul_comm]
        have hcoef : (P3 U3.card * P2 U2.card) * (1 / 3 : ℚ) =
            (1 / 3 : ℚ) * P3 U3.card * P2 U2.card := by ring
        rw [hcoef]
        congr 1; ring
    rw [hmatch2, hmatch3]

/-- Multinomial coefficient of (∑ v, X v)^d. -/
lemma coeff_sum_X_pow {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) (ν : V →₀ ℕ) :
    MvPolynomial.coeff ν ((∑ v : V, (MvPolynomial.X v : MvPolynomial V ℚ)) ^ d) =
      if ∑ v : V, ν v = d then (d.factorial : ℚ) / ∏ v : V, ((ν v).factorial : ℚ) else 0 := by
  induction d generalizing ν with
  | zero =>
    rw [pow_zero, MvPolynomial.coeff_one]
    have hiff : (0 = ν) ↔ (∑ v : V, ν v = 0) := by
      constructor
      · rintro rfl; simp
      · intro h
        ext v
        exact (Finset.sum_eq_zero_iff.mp h v (Finset.mem_univ v)).symm
    by_cases h0 : 0 = ν
    · rw [if_pos h0, if_pos (hiff.mp h0), ← h0]; simp
    · rw [if_neg h0, if_neg (mt hiff.mpr h0)]
  | succ d ih =>
    rw [pow_succ', Finset.sum_mul, MvPolynomial.coeff_sum]
    have hstep : ∀ v : V,
        MvPolynomial.coeff ν (MvPolynomial.X v * (∑ u : V, (MvPolynomial.X u : MvPolynomial V ℚ)) ^ d) =
        if 1 ≤ ν v then
          MvPolynomial.coeff (ν - Finsupp.single v 1) ((∑ u : V, (MvPolynomial.X u : MvPolynomial V ℚ)) ^ d)
        else 0 := by
      intro v
      rw [mul_comm, MvPolynomial.coeff_mul_X']
      by_cases hv : 1 ≤ ν v
      · have hmem : v ∈ ν.support := Finsupp.mem_support_iff.mpr (by omega)
        rw [if_pos hv, if_pos hmem]
      · have hnot : v ∉ ν.support := by rw [Finsupp.mem_support_iff]; omega
        rw [if_neg hv, if_neg hnot]
    simp_rw [hstep, ih]
    by_cases hsum : ∑ v : V, ν v = d + 1
    · rw [if_pos hsum]
      have hterm : ∀ v : V,
          (if 1 ≤ ν v then
            if ∑ u : V, (ν - Finsupp.single v 1 : V →₀ ℕ) u = d then
              (d.factorial : ℚ) / ∏ u : V, (((ν - Finsupp.single v 1 : V →₀ ℕ) u).factorial : ℚ)
            else 0
          else 0) =
          (ν v : ℚ) * ((d.factorial : ℚ) / ∏ u : V, ((ν u).factorial : ℚ)) := by
        intro v
        by_cases hv : 1 ≤ ν v
        · let ν' : V →₀ ℕ := ν - Finsupp.single v 1
          have hν'_ne : ∀ u ∈ Finset.univ.erase v, ν' u = ν u := fun u hu => by
            dsimp only [ν']
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hu),
              Nat.sub_zero]
          have hν'_eq : ν' v = ν v - 1 := by
            dsimp only [ν']
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          have hsub_sum : ∑ u : V, ν' u = d := by
            have hadd : ∑ u : V, ν' u + 1 = ∑ u : V, ν u := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
                  ← Finset.sum_erase_add _ _ (Finset.mem_univ v),
                  Finset.sum_congr rfl hν'_ne, hν'_eq]
              change ∑ u ∈ Finset.univ.erase v, ν u + (ν v - 1) + 1 =
                ∑ u ∈ Finset.univ.erase v, ν u + ν v
              omega
            omega
          change (if 1 ≤ ν v then
            if ∑ u : V, ν' u = d then (d.factorial : ℚ) / ∏ u : V, ((ν' u).factorial : ℚ) else 0
          else 0) = _
          rw [if_pos hv, if_pos hsub_sum]
          have hprod : (∏ u : V, ((ν u).factorial : ℚ)) =
              (ν v : ℚ) * (∏ u : V, ((ν' u).factorial : ℚ)) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
            have hrest : ∏ u ∈ Finset.univ.erase v, ((ν u).factorial : ℚ) =
                ∏ u ∈ Finset.univ.erase v, ((ν' u).factorial : ℚ) :=
              Finset.prod_congr rfl fun u hu => by rw [hν'_ne u hu]
            rw [hrest, hν'_eq]
            have hfac : ((ν v).factorial : ℚ) = (ν v : ℚ) * (((ν v - 1).factorial : ℚ)) := by
              cases hnv : ν v with
              | zero => omega
              | succ c => rw [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
            rw [hfac]; ring
          rw [hprod]
          have hne1 : (ν v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hne2 : (∏ u : V, ((ν' u).factorial : ℚ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun u _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp
        · have hv0 : ν v = 0 := by omega
          rw [if_neg hv, hv0, Nat.cast_zero, zero_mul]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, Nat.factorial_succ]
      push_cast; ring
    · rw [if_neg hsum]
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hv hsub
      · exfalso
        let ν' : V →₀ ℕ := ν - Finsupp.single v 1
        have hν'_ne : ∀ u ∈ Finset.univ.erase v, ν' u = ν u := fun u hu => by
          dsimp only [ν']
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hu),
            Nat.sub_zero]
        have hν'_eq : ν' v = ν v - 1 := by
          dsimp only [ν']
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        have hadd : ∑ u : V, ν' u + 1 = ∑ u : V, ν u := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
              ← Finset.sum_erase_add _ _ (Finset.mem_univ v),
              Finset.sum_congr rfl hν'_ne, hν'_eq]
          change ∑ u ∈ Finset.univ.erase v, ν u + (ν v - 1) + 1 =
            ∑ u ∈ Finset.univ.erase v, ν u + ν v
          omega
        change ∑ u : V, ν' u = d at hsub
        omega
      · rfl
      · rfl

lemma bGraph_eq_b (m k : ℕ) : (bGraph m k : ℚ) = b m k := by
  classical
  rw [← coeff_GPoly_eq_bGraph]
  -- Lift Texp((1/2) S_tot^2) * BPoly_expanded to MvPolynomial
  let S_poly : MvPolynomial (Fin m ⊕ Fin k) ℚ := ∑ v : Fin m ⊕ Fin k, MvPolynomial.X v
  let E_poly : MvPolynomial (Fin m ⊕ Fin k) ℚ :=
    ∑ p ∈ Finset.range (3 * m + k + 1),
      ((p.factorial : ℚ)⁻¹ * (1 / 2 : ℚ) ^ p) • S_poly ^ (2 * p)
  let B_poly : MvPolynomial (Fin m ⊕ Fin k) ℚ :=
    ∑ U3 ∈ (Finset.univ : Finset (Fin m)).powerset,
      ∑ U2 ∈ ((Finset.univ : Finset (Fin m)) \ U3).powerset,
        (P3 U3.card * P2 U2.card) •
          ((∏ i ∈ U3, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 3) *
           (∏ i ∈ U2, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 2))
  have htrunc : toTrunc m k (E_poly * B_poly) = toTrunc m k (GPoly m k) := by
    rw [map_mul]
    have hE : toTrunc m k E_poly =
        Texp (3 * m + k) ((1 / 2 : ℚ) • (∑ v : Fin m ⊕ Fin k, toTrunc m k (MvPolynomial.X v)) ^ 2) := by
      unfold E_poly Texp
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, map_pow, smul_pow, smul_smul, ← pow_mul]
      simp only [S_poly, map_sum]
    have hB : toTrunc m k B_poly = BPoly m k Finset.univ := by
      rw [BPoly_eq_sum]
      unfold B_poly
      simp only [map_sum, map_smul, map_mul, map_prod, map_pow]
      rfl
    rw [hE, hB]
    exact Texp_half_S_sq_mul_BPoly m k
  rw [← coeff_targetDeg_eq_of_toTrunc_eq m k htrunc]
  -- Compute coeff (targetDeg m k) (E_poly * B_poly)
  unfold B_poly
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ U3 ∈ (Finset.univ : Finset (Fin m)).powerset,
      MvPolynomial.coeff (targetDeg m k)
        (E_poly * ∑ U2 ∈ ((Finset.univ : Finset (Fin m)) \ U3).powerset,
          (P3 U3.card * P2 U2.card) •
            ((∏ i ∈ U3, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 3) *
             (∏ i ∈ U2, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 2))) =
      ∑ U2 ∈ ((Finset.univ : Finset (Fin m)) \ U3).powerset,
        P3 U3.card * P2 U2.card *
          (dfact (3 * (m - U3.card - U2.card) + U2.card + k) / 6 ^ (m - U3.card - U2.card)) := by
    intro U3 _
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun U2 hU2 => ?_
    have hdisj : Disjoint U3 U2 := by
      rw [Finset.disjoint_right]
      intro i hi2 hi3
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU2 hi2)).2 hi3
    rw [mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul]
    congr 1
    -- Express ∏_{U3} X^3 * ∏_{U2} X^2 as a single monomial μ_B
    let μB : (Fin m ⊕ Fin k) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun v => match v with
        | Sum.inl i => if i ∈ U3 then 3 else if i ∈ U2 then 2 else 0
        | Sum.inr _ => 0
    let ν : (Fin m ⊕ Fin k) →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun v => match v with
        | Sum.inl i => if i ∈ U3 then 0 else if i ∈ U2 then 1 else 3
        | Sum.inr _ => 1
    have hprod_mono :
        (∏ i ∈ U3, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 3) *
        (∏ i ∈ U2, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ 2) =
        MvPolynomial.monomial μB 1 := by
      have hprod_pow : ∀ (T : Finset (Fin m)) (c : ℕ),
          (∏ i ∈ T, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin k) ℚ) ^ c) =
          MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun v => match v with
              | Sum.inl i => if i ∈ T then c else 0
              | Sum.inr _ => 0) 1 := by
        intro T c
        induction T using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty]
          have h0 : Finsupp.equivFunOnFinite.symm
              (fun v : Fin m ⊕ Fin k => match v with
                | Sum.inl i => if i ∈ (∅ : Finset (Fin m)) then c else 0
                | Sum.inr _ => 0) = 0 := by
            ext v; cases v <;> simp [Finsupp.equivFunOnFinite]
          rw [h0, MvPolynomial.monomial_zero', map_one]
        | insert a T ha ihT =>
          rw [Finset.prod_insert ha, ihT, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul]
          refine congr_arg (fun f => MvPolynomial.monomial f (1 : ℚ)) ?_
          ext v
          cases v with
          | inl i =>
            simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
            change (if Sum.inl a = (Sum.inl i : Fin m ⊕ Fin k) then c else 0) +
                (if i ∈ T then c else 0) =
              if i = a ∨ i ∈ T then c else 0
            by_cases hia : i = a
            · subst hia; simp [ha]
            · simp [hia, Ne.symm hia]
          | inr j =>
            simp only [Finsupp.add_apply, Finsupp.single_apply]
            change (if Sum.inl a = (Sum.inr j : Fin m ⊕ Fin k) then c else 0) + 0 = 0
            simp
      rw [hprod_pow U3 3, hprod_pow U2 2, MvPolynomial.monomial_mul, one_mul]
      refine congr_arg (fun f => MvPolynomial.monomial f (1 : ℚ)) ?_
      ext v
      cases v with
      | inl i =>
        simp only [Finsupp.add_apply]
        change (if i ∈ U3 then 3 else 0) + (if i ∈ U2 then 2 else 0) =
          if i ∈ U3 then 3 else if i ∈ U2 then 2 else 0
        by_cases h3 : i ∈ U3
        · have h2 : i ∉ U2 := Finset.disjoint_left.mp hdisj h3
          simp [h3, h2]
        · simp [h3]
      | inr j =>
        simp only [Finsupp.add_apply]
        change 0 + 0 = 0
        rfl
    have hadd_ν : ν + μB = targetDeg m k := by
      ext v
      cases v with
      | inl i =>
        simp only [Finsupp.add_apply]
        change (if i ∈ U3 then 0 else if i ∈ U2 then 1 else 3) +
            (if i ∈ U3 then 3 else if i ∈ U2 then 2 else 0) = 3
        split_ifs <;> omega
      | inr j =>
        simp only [Finsupp.add_apply]
        change 1 + 0 = 1
        rfl
    rw [hprod_mono, ← hadd_ν, MvPolynomial.coeff_mul_monomial, mul_one]
    -- Now compute coeff ν E_poly
    unfold E_poly
    dsimp only [S_poly]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_sum_X_pow]
    -- Compute ∑ v, ν v and ∏ v, (ν v)!
    set r := m - U3.card - U2.card
    have hcard_le : U3.card + U2.card ≤ m := by
      have := Finset.card_union_of_disjoint hdisj
      have hsub : (U3 ∪ U2).card ≤ m := by
        simpa using Finset.card_le_univ (U3 ∪ U2)
      omega
    have hcard3 : ((Finset.univ \ U3) \ U2).card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU2),
          Finset.card_sdiff_of_subset (Finset.subset_univ U3), Finset.card_univ, Fintype.card_fin]
    have hsum_ν : ∑ v : Fin m ⊕ Fin k, ν v = 3 * r + U2.card + k := by
      rw [Fintype.sum_sum_type]
      have hR : ∑ j : Fin k, ν (Sum.inr j) = k := by
        have : ∀ j : Fin k, ν (Sum.inr j) = 1 := fun _ => rfl
        simp [this]
      have hL : ∑ i : Fin m, ν (Sum.inl i) = 3 * r + U2.card := by
        have hpart : (Finset.univ : Finset (Fin m)) =
            U3 ∪ U2 ∪ ((Finset.univ \ U3) \ U2) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_iff]
          tauto
        have hd1 : Disjoint (U3 ∪ U2) ((Finset.univ \ U3) \ U2) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2; tauto
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hd1, Finset.sum_union hdisj]
        have s1 : ∑ i ∈ U3, ν (Sum.inl i) = 0 :=
          Finset.sum_eq_zero fun i hi => by change (if i ∈ U3 then 0 else _) = 0; simp [hi]
        have s2 : ∑ i ∈ U2, ν (Sum.inl i) = U2.card := by
          have : ∀ i ∈ U2, ν (Sum.inl i) = 1 := fun i hi => by
            have h3 : i ∉ U3 := Finset.disjoint_right.mp hdisj hi
            change (if i ∈ U3 then 0 else if i ∈ U2 then 1 else 3) = 1
            simp [h3, hi]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        have s3 : ∑ i ∈ (Finset.univ \ U3) \ U2, ν (Sum.inl i) = 3 * r := by
          have : ∀ i ∈ (Finset.univ \ U3) \ U2, ν (Sum.inl i) = 3 := fun i hi => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
            change (if i ∈ U3 then 0 else if i ∈ U2 then 1 else 3) = 3
            simp [hi.1, hi.2]
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hcard3]; ring
        rw [s1, s2, s3]; omega
      rw [hL, hR]
    have hprod_ν : (∏ v : Fin m ⊕ Fin k, ((ν v).factorial : ℚ)) = (6 : ℚ) ^ r := by
      rw [Fintype.prod_sum_type]
      have hR : (∏ j : Fin k, ((ν (Sum.inr j)).factorial : ℚ)) = 1 := by
        have : ∀ j : Fin k, ((ν (Sum.inr j)).factorial : ℚ) = 1 := fun _ => by
          change ((1 : ℕ).factorial : ℚ) = 1; norm_num
        simp [this]
      have hL : (∏ i : Fin m, ((ν (Sum.inl i)).factorial : ℚ)) = (6 : ℚ) ^ r := by
        have hpart : (Finset.univ : Finset (Fin m)) =
            U3 ∪ U2 ∪ ((Finset.univ \ U3) \ U2) := by
          ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_iff]
          tauto
        have hd1 : Disjoint (U3 ∪ U2) ((Finset.univ \ U3) \ U2) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_union, Finset.mem_sdiff] at h1 h2; tauto
        conv_lhs => rw [hpart]
        rw [Finset.prod_union hd1, Finset.prod_union hdisj]
        have p1 : (∏ i ∈ U3, ((ν (Sum.inl i)).factorial : ℚ)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have : ν (Sum.inl i) = 0 := by change (if i ∈ U3 then 0 else _) = 0; simp [hi]
            rw [this]; norm_num
        have p2 : (∏ i ∈ U2, ((ν (Sum.inl i)).factorial : ℚ)) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have h3 : i ∉ U3 := Finset.disjoint_right.mp hdisj hi
            have : ν (Sum.inl i) = 1 := by
              change (if i ∈ U3 then 0 else if i ∈ U2 then 1 else 3) = 1; simp [h3, hi]
            rw [this]; norm_num
        have p3 : (∏ i ∈ (Finset.univ \ U3) \ U2, ((ν (Sum.inl i)).factorial : ℚ)) = (6 : ℚ) ^ r := by
          have : ∀ i ∈ (Finset.univ \ U3) \ U2, ((ν (Sum.inl i)).factorial : ℚ) = 6 := fun i hi => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
            have : ν (Sum.inl i) = 3 := by
              change (if i ∈ U3 then 0 else if i ∈ U2 then 1 else 3) = 3; simp [hi.1, hi.2]
            rw [this, show (3 : ℕ).factorial = 6 by decide]; norm_num
          rw [Finset.prod_congr rfl this, Finset.prod_const, hcard3]
        rw [p1, p2, p3, one_mul, one_mul]
      rw [hL, hR, mul_one]
    rw [hsum_ν, hprod_ν]
    set N := 3 * r + U2.card + k
    by_cases hpar : Even N
    · rcases hpar with ⟨q, hq⟩
      have hN2 : N = 2 * q := by omega
      have hq_mem : q ∈ Finset.range (3 * m + k + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single q]
      · rw [if_pos hN2, hN2, dfact_even_eq]
        have h1 : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        have h2 : (2 : ℚ) ^ q ≠ 0 := by positivity
        have h3 : (6 : ℚ) ^ r ≠ 0 := by positivity
        rw [one_div, inv_pow]
        field_simp
      · intro p _ hpq
        rw [if_neg (by omega), mul_zero]
      · intro hnot; exact absurd hq_mem hnot
    · rw [Nat.not_even_iff_odd] at hpar
      rcases hpar with ⟨q, hq⟩
      have hdf_odd : ∀ t : ℕ, dfact (2 * t + 1) = 0 := fun t => by
        induction t with
        | zero => simp [dfact]
        | succ t ih => rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, dfact, ih, mul_zero]
      rw [hq, hdf_odd q, zero_div]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [if_neg (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  -- Group by (U3.card, U2.card) to match b m k!
  have hmaps3 : ∀ U3 ∈ (Finset.univ : Finset (Fin m)).powerset, U3.card ∈ Finset.range (m + 1) := by
    intro U3 _
    rw [Finset.mem_range]
    have := Finset.card_le_univ U3
    rw [Fintype.card_fin] at this; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps3]
  unfold b bHat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u3 hu3 => ?_
  have hu3_le : u3 ≤ m := by have := Finset.mem_range.mp hu3; omega
  have hfib3 : ((Finset.univ : Finset (Fin m)).powerset.filter (fun U3 => U3.card = u3)) =
      (Finset.univ : Finset (Fin m)).powersetCard u3 := by
    ext U3; simp [Finset.mem_powersetCard]
  rw [hfib3, Finset.mul_sum]
  have hinner_eq : ∀ U3 ∈ (Finset.univ : Finset (Fin m)).powersetCard u3,
      (∑ U2 ∈ ((Finset.univ : Finset (Fin m)) \ U3).powerset,
        P3 U3.card * P2 U2.card *
          (dfact (3 * (m - U3.card - U2.card) + U2.card + k) / 6 ^ (m - U3.card - U2.card))) =
      ∑ u2 ∈ Finset.range (m + 1 - u3),
        ((m - u3).choose u2 : ℚ) * (P3 u3 * P2 u2 *
          (dfact (3 * (m - u3 - u2) + u2 + k) / 6 ^ (m - u3 - u2))) := by
    intro U3 hU3
    have hU3_card : U3.card = u3 := (Finset.mem_powersetCard.mp hU3).2
    have hsdiff_card : ((Finset.univ : Finset (Fin m)) \ U3).card = m - u3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U3), Finset.card_univ, Fintype.card_fin, hU3_card]
    have hmaps2 : ∀ U2 ∈ ((Finset.univ : Finset (Fin m)) \ U3).powerset,
        U2.card ∈ Finset.range (m + 1 - u3) := by
      intro U2 hU2
      rw [Finset.mem_range]
      have := Finset.card_le_card (Finset.mem_powerset.mp hU2)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
    refine Finset.sum_congr rfl fun u2 _ => ?_
    have hfib2 : (((Finset.univ : Finset (Fin m)) \ U3).powerset.filter (fun U2 => U2.card = u2)) =
        ((Finset.univ : Finset (Fin m)) \ U3).powersetCard u2 := by
      ext U2; simp [Finset.mem_powersetCard]
    rw [hfib2]
    have hconst : ∀ U2 ∈ ((Finset.univ : Finset (Fin m)) \ U3).powersetCard u2,
        P3 U3.card * P2 U2.card *
          (dfact (3 * (m - U3.card - U2.card) + U2.card + k) / 6 ^ (m - U3.card - U2.card)) =
        P3 u3 * P2 u2 * (dfact (3 * (m - u3 - u2) + u2 + k) / 6 ^ (m - u3 - u2)) := by
      intro U2 hU2
      rw [hU3_card, (Finset.mem_powersetCard.mp hU2).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hsdiff_card,
      nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner_eq, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u2 hu2 => ?_
  have hu2_le : u2 ≤ m - u3 := by have := Finset.mem_range.mp hu2; omega
  unfold w3 w2 wr
  have hc1 : (m.choose u3 : ℚ) * (u3.factorial : ℚ) * ((m - u3).factorial : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu3_le
  have hc2 : ((m - u3).choose u2 : ℚ) * (u2.factorial : ℚ) * ((m - u3 - u2).factorial : ℚ) =
      ((m - u3).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu2_le
  have h1 : (u3.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (u2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((m - u3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : ((m - u3 - u2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h5 : (6 : ℚ) ^ (m - u3 - u2) ≠ 0 := by positivity
  rw [← hc1, ← hc2]
  field_simp

theorem a_eq_choose_mul_b (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (Nat.choose (2 * n) (n - 1) : ℚ) * b (n - 1) (n + 1) := by
  rw [a_eq_choose_mul_bGraph n hn, Nat.cast_mul, bGraph_eq_b]

end Combinatorics

section H2Bridge

private lemma choose_mul_T0_eq_W (n : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (2 * n) (n - 1) : ℝ) * T0 n =
      ((4 * n).factorial : ℝ) * (n : ℝ) /
        ((n.factorial : ℝ) ^ 2 * (2 : ℝ) ^ (2 * n) * (6 : ℝ) ^ (n - 1) *
          (4 * (n : ℝ) - 1) * ((n : ℝ) + 1)) := by
  unfold T0
  have h4n2 : 4 * n - 2 = 2 * (2 * n - 1) := by omega
  rw [h4n2, dfact_even_eq]
  push_cast
  have hc : (Nat.choose (2 * n) (n - 1) : ℝ) * ((n - 1).factorial : ℝ) * ((n + 1).factorial : ℝ) =
      ((2 * n).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - 1 ≤ 2 * n by omega)
    rw [show 2 * n - (n - 1) = n + 1 by omega] at h
    exact_mod_cast h
  have hnf : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    cases n with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hn1f : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2nf : ((2 * n).factorial : ℝ) = (2 * (n : ℝ)) * ((2 * n - 1).factorial : ℝ) := by
    have h : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    exact_mod_cast h
  have h4nf : ((4 * n).factorial : ℝ) =
      (4 * (n : ℝ)) * (4 * (n : ℝ) - 1) * ((2 * (2 * n - 1)).factorial : ℝ) := by
    have h1 : (4 * n).factorial = (4 * n) * (4 * n - 1).factorial := by
      conv_lhs => rw [show 4 * n = (4 * n - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    have h2 : (4 * n - 1).factorial = (4 * n - 1) * (2 * (2 * n - 1)).factorial := by
      conv_lhs => rw [show 4 * n - 1 = 2 * (2 * n - 1) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    have h3 : ((4 * n - 1 : ℕ) : ℝ) = 4 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h12 : ((4 * n).factorial : ℝ) =
        ((4 * n : ℕ) : ℝ) * ((4 * n - 1 : ℕ) : ℝ) * ((2 * (2 * n - 1)).factorial : ℝ) := by
      exact_mod_cast (by rw [h1, h2]; ring)
    rw [h12, h3]; push_cast; ring
  have hpow2 : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hne1 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : ((2 * n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne4 : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
  have hne5 : (6 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hne6 : 4 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hne7 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hch : (Nat.choose (2 * n) (n - 1) : ℝ) =
      ((2 * n).factorial : ℝ) / (((n - 1).factorial : ℝ) * ((n + 1).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hne1 (by rw [hn1f]; exact mul_ne_zero hne7 hne2))]
    linarith [hc]
  rw [hch, h2nf, h4nf, hpow2, hn1f, hnf]
  have h4n1_ne : (-1 : ℝ) + (n : ℝ) * 4 ≠ 0 := by linarith
  field_simp [hn_pos.ne', hne1, hne2, hne3, hne4, hne5, hne6, hne7]
  ring_nf
  apply mul_right_cancel₀ h4n1_ne
  calc (4 : ℝ) * (-1 + (n : ℝ) * 4)
      = (16 * (n : ℝ) - 4) * 1 := by ring
    _ = (16 * (n : ℝ) - 4) * ((-1 + (n : ℝ) * 4)⁻¹ * (-1 + (n : ℝ) * 4)) := by
        rw [inv_mul_cancel₀ h4n1_ne]
    _ = ((n : ℝ) * (-1 + (n : ℝ) * 4)⁻¹ * 16 - (-1 + (n : ℝ) * 4)⁻¹ * 4) * (-1 + (n : ℝ) * 4) := by ring

private lemma coeff_powers_eq (r s t : ℕ) :
    (1 / 6 : ℝ) ^ t * (-1 / 4 : ℝ) ^ s * (-1 / 2 : ℝ) ^ r * (6 : ℝ) ^ (2 * t + 2 * s + r) =
      (-3 : ℝ) ^ r * ((-9 : ℝ) ^ s * (6 : ℝ) ^ t) := by
  have h6 : (6 : ℝ) ^ (2 * t + 2 * s + r) = ((6 : ℝ) ^ 2) ^ t * ((6 : ℝ) ^ 2) ^ s * (6 : ℝ) ^ r := by
    rw [pow_add, pow_add, pow_mul, pow_mul]
  rw [h6]
  calc (1 / 6 : ℝ) ^ t * (-1 / 4 : ℝ) ^ s * (-1 / 2 : ℝ) ^ r *
        (((6 : ℝ) ^ 2) ^ t * ((6 : ℝ) ^ 2) ^ s * (6 : ℝ) ^ r)
      = ((-1 / 2 : ℝ) ^ r * (6 : ℝ) ^ r) *
        (((-1 / 4 : ℝ) ^ s * ((6 : ℝ) ^ 2) ^ s) * ((1 / 6 : ℝ) ^ t * ((6 : ℝ) ^ 2) ^ t)) := by ring
    _ = ((-1 / 2 : ℝ) * 6) ^ r * (((-1 / 4 : ℝ) * 6 ^ 2) ^ s * ((1 / 6 : ℝ) * 6 ^ 2) ^ t) := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
    _ = (-3 : ℝ) ^ r * ((-9 : ℝ) ^ s * (6 : ℝ) ^ t) := by norm_num

private lemma term_eq_asympTerm (n : ℕ) (hn : 1 ≤ n) (p : ℕ × ℕ × ℕ) :
    let E (x : ℝ) (k : ℕ) : ℝ := x ^ k / (k.factorial : ℝ)
    let A (n i : ℕ) : ℝ := ((n - (i + 1) : ℕ) : ℝ) / ((4 * n - (3 + 2 * i) : ℕ) : ℝ)
    let B (n i : ℕ) : ℝ := 1 / ((4 * n - (3 + 2 * i) : ℕ) : ℝ)
    let v := p.1 + 2 * p.2.1 + 2 * p.2.2
    E (-3) p.1 * (E (-9) p.2.1 * E 6 p.2.2) *
      ((∏ i ∈ Finset.range v, A n i) * ∏ i ∈ Finset.range p.2.2, B n (v + i)) =
      asympTerm n (p.2.2, p.2.1, p.1) := by
  rcases p with ⟨r, s, t⟩
  dsimp only
  set v := r + 2 * s + 2 * t
  by_cases hv : v ≤ n - 1
  · unfold asympTerm
    dsimp only
    rw [if_pos ⟨hn, by omega⟩]
    have hv_eq : 2 * t + 2 * s + r = v := by omega
    rw [hv_eq]
    have hdesc : (((n - 1).descFactorial v : ℕ) : ℝ) = ∏ i ∈ Finset.range v, ((n - (i + 1) : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; omega
    have hN : 4 * n - 2 = 2 * (2 * n - 1) := by omega
    have hj_le : v + t ≤ 2 * n - 1 := by omega
    have hsub : 4 * n - 2 - 2 * (3 * t + 2 * s + r) = 2 * (2 * n - 1 - (v + t)) := by omega
    have hdf : (dfact (4 * n - 2 - 2 * (3 * t + 2 * s + r)) : ℝ) / (dfact (4 * n - 2) : ℝ) =
        (∏ i ∈ Finset.range v, (1 : ℝ) / ((4 * n - (3 + 2 * i) : ℕ) : ℝ)) *
        (∏ i ∈ Finset.range t, (1 : ℝ) / ((4 * n - (3 + 2 * (v + i)) : ℕ) : ℝ)) := by
      rw [hsub, hN, dfact_ratio_eq_inv_prod (2 * n - 1) (v + t) hj_le,
          Finset.prod_range_add, mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [one_div]; congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [one_div]; congr 1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
    rw [hdesc, hdf]
    have hprodA : ∏ i ∈ Finset.range v, ((n - (i + 1) : ℕ) : ℝ) / ((4 * n - (3 + 2 * i) : ℕ) : ℝ) =
        (∏ i ∈ Finset.range v, ((n - (i + 1) : ℕ) : ℝ)) *
        (∏ i ∈ Finset.range v, (1 : ℝ) / ((4 * n - (3 + 2 * i) : ℕ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    rw [hprodA]
    have hcp := coeff_powers_eq r s t
    rw [hv_eq] at hcp
    have hfac : ((-3 : ℝ) ^ r / (r.factorial : ℝ)) *
        (((-9 : ℝ) ^ s / (s.factorial : ℝ)) * ((6 : ℝ) ^ t / (t.factorial : ℝ))) =
        ((1 / 6 : ℝ) ^ t * (-1 / 4 : ℝ) ^ s * (-1 / 2 : ℝ) ^ r * (6 : ℝ) ^ v) /
          ((t.factorial : ℝ) * (s.factorial : ℝ) * (r.factorial : ℝ)) := by
      rw [hcp]; ring
    rw [hfac]
    ring
  · unfold asympTerm
    dsimp only
    rw [if_neg (by omega)]
    have hmem : n - 1 ∈ Finset.range v := Finset.mem_range.mpr (by omega)
    have hzero : ∏ i ∈ Finset.range v, ((n - (i + 1) : ℕ) : ℝ) / ((4 * n - (3 + 2 * i) : ℕ) : ℝ) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      have hsub : n - (n - 1 + 1) = 0 := by omega
      simp [hsub]
    rw [hzero, zero_mul, mul_zero]

theorem h2_proved : OMA.R_oeis_a339987_R1.H2 := by
  intro n hn
  have hn1 : 1 ≤ n := by omega
  have ha : (a n : ℝ) = (Nat.choose (2 * n) (n - 1) : ℝ) * (b (n - 1) (n + 1) : ℝ) := by
    exact_mod_cast a_eq_choose_mul_b n hn1
  have hT0pos : (0 : ℝ) < T0 n := T0_pos n hn1
  have hb : (b (n - 1) (n + 1) : ℝ) = T0 n * ∑' p : ℕ × ℕ × ℕ, asympTerm n p := by
    rw [← b_div_T0_eq_tsum n hn1, mul_div_cancel₀ _ hT0pos.ne']
  rw [ha, hb, ← mul_assoc, choose_mul_T0_eq_W n hn1]
  congr 1
  let e : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ :=
    { toFun := fun p => (p.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2, p.2.1, p.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  calc ∑' p : ℕ × ℕ × ℕ, asympTerm n p
      = ∑' p : ℕ × ℕ × ℕ, asympTerm n (e p) := (Equiv.tsum_eq e (asympTerm n)).symm
    _ = _ := by
        refine tsum_congr fun p => (term_eq_asympTerm n hn1 p).symm

end H2Bridge

end OMA.A339987Proof

theorem OMA.solution : OMA.R_oeis_a339987_R1.H2 :=
  OMA.A339987Proof.h2_proved
