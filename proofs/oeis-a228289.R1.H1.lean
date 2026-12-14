import OMAReductions.R_oeis_a228289_R1
import Mathlib

-- Step oeis-a228289.R1.H1: the Domb numbers D(k) = sum_j C(k,j)^2 C(2k-2j,k-j) C(2j,j) equal
-- sum_j 4^(k-2j) C(2j,j)^2 C(3j,j) C(k+j,3j) (Chan-Zudilin; Lemma 3.1 of Z.-H. Sun, arXiv:1302.1715).
-- Proof by creative telescoping. Both sums satisfy
--   (n+2)^3 u(n+2) - 2(2n+3)(5n^2+15n+12) u(n+1) + 64(n+1)^3 u(n) = 0.
-- For the first summand F1 the certificate is
--   G1(n,j) = j^3 (2n-2j+1) x(n,j) F1(n,j) / ((n+1-j)^3 (n+2-j)^3),
--   x(n,j) = 4(n+1)^2 (4j^3-18j^2n-30j^2+26jn^2+89jn+74j-12n^3-62n^2-104n-56),
-- and for the second summand F2 it is G2(n,j) = -192 (3n+4) j^4 F2(n,j) / ((n+1-2j)(n+2-2j)).
-- The telescoping identity is proved on the range where no denominator vanishes (all binomials are
-- reduced to one base term by the ratio lemmas chL1, chL2, cbL), the few top terms of each sum are
-- evaluated by hand, and the two sequences agree at 0 and 1.

namespace OMA.DombAux
open Finset

theorem chL1 (a k : ℕ) :
    (((a + 1 + k).choose k : ℕ) : ℚ) * ((a : ℚ) + 1) = (((a + k).choose k : ℕ) : ℚ) * ((a : ℚ) + k + 1) := by
  have h := Nat.choose_mul_succ_eq (a + k) k
  have e : a + k + 1 - k = a + 1 := by omega
  rw [e] at h
  have e2 : a + 1 + k = a + k + 1 := by omega
  rw [e2]
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h'
  linear_combination -h'

theorem chL2 (m j : ℕ) :
    (((m + (j + 1)).choose (j + 1) : ℕ) : ℚ) * ((j : ℚ) + 1) = (((m + j).choose j : ℕ) : ℚ) * ((m : ℚ) + j + 1) := by
  have h := Nat.add_one_mul_choose_eq (m + j) j
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h'
  have e : m + (j + 1) = m + j + 1 := rfl
  rw [e]
  linear_combination -h'

theorem cbL (m : ℕ) :
    ((Nat.centralBinom (m + 1) : ℕ) : ℚ) * ((m : ℚ) + 1) = ((Nat.centralBinom m : ℕ) : ℚ) * (2 * (2 * (m : ℚ) + 1)) := by
  have h := Nat.succ_mul_centralBinom_succ m
  have h' := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at h'
  linear_combination h'

def a2c (n : ℚ) : ℚ := (n + 2) ^ 3
def a1c (n : ℚ) : ℚ := -2 * (2 * n + 3) * (5 * n ^ 2 + 15 * n + 12)
def a0c (n : ℚ) : ℚ := 64 * (n + 1) ^ 3

def F1 (n j : ℕ) : ℚ :=
  ((n.choose j : ℕ) : ℚ) ^ 2 * (((2 * n - 2 * j).choose (n - j) : ℕ) : ℚ) * (((2 * j).choose j : ℕ) : ℚ)

theorem F1n (m j : ℕ) :
    F1 (m + j) j = (((m + j).choose j : ℕ) : ℚ) ^ 2 * ((Nat.centralBinom m : ℕ) : ℚ) * ((Nat.centralBinom j : ℕ) : ℚ) := by
  unfold F1 Nat.centralBinom
  have e1 : 2 * (m + j) - 2 * j = 2 * m := by omega
  have e2 : m + j - j = m := by omega
  rw [e1, e2]

def xc (n j : ℚ) : ℚ :=
  4 * (n + 1) ^ 2 * (4 * j ^ 3 - 18 * j ^ 2 * n - 30 * j ^ 2 + 26 * j * n ^ 2 + 89 * j * n + 74 * j
    - 12 * n ^ 3 - 62 * n ^ 2 - 104 * n - 56)

def G1 (n j : ℕ) : ℚ :=
  (j : ℚ) ^ 3 * (2 * (n : ℚ) - 2 * j + 1) * xc n j * F1 n j / (((n : ℚ) + 1 - j) ^ 3 * ((n : ℚ) + 2 - j) ^ 3)

theorem alg1 (j m b B1 B2 B3 B4 c0 c1 c2 c3 d0 d1 : ℚ) (hj : 0 ≤ j) (hm : 0 ≤ m)
    (r1 : B1 * (m + 1) = b * (m + j + 1)) (r2 : B2 * (m + 2) = B1 * (m + j + 2))
    (r3 : B3 * (m + 3) = B2 * (m + j + 3)) (r4 : B4 * (j + 1) = b * (m + j + 1))
    (e1 : c1 * (m + 1) = c0 * (2 * (2 * m + 1))) (e2 : c2 * (m + 2) = c1 * (2 * (2 * m + 3)))
    (e3 : c3 * (m + 3) = c2 * (2 * (2 * m + 5))) (f1 : d1 * (j + 1) = d0 * (2 * (2 * j + 1))) :
    a2c (m + 1 + j) * (B3 ^ 2 * c3 * d0) + a1c (m + 1 + j) * (B2 ^ 2 * c2 * d0)
      + a0c (m + 1 + j) * (B1 ^ 2 * c1 * d0)
    = (j + 1) ^ 3 * (2 * (m + 1 + j) - 2 * (j + 1) + 1) * xc (m + 1 + j) (j + 1) * (B4 ^ 2 * c0 * d1)
        / (((m + 1 + j) + 1 - (j + 1)) ^ 3 * ((m + 1 + j) + 2 - (j + 1)) ^ 3)
      - j ^ 3 * (2 * (m + 1 + j) - 2 * j + 1) * xc (m + 1 + j) j * (B1 ^ 2 * c1 * d0)
        / (((m + 1 + j) + 1 - j) ^ 3 * ((m + 1 + j) + 2 - j) ^ 3) := by
  have h1 : m + 1 ≠ 0 := by positivity
  have h2 : m + 2 ≠ 0 := by positivity
  have h3 : m + 3 ≠ 0 := by positivity
  have hj1 : j + 1 ≠ 0 := by positivity
  have B1e : B1 = b * (m + j + 1) / (m + 1) := by field_simp; linear_combination r1
  have B2e : B2 = B1 * (m + j + 2) / (m + 2) := by field_simp; linear_combination r2
  have B3e : B3 = B2 * (m + j + 3) / (m + 3) := by field_simp; linear_combination r3
  have B4e : B4 = b * (m + j + 1) / (j + 1) := by field_simp; linear_combination r4
  have c1e : c1 = c0 * (2 * (2 * m + 1)) / (m + 1) := by field_simp; linear_combination e1
  have c2e : c2 = c1 * (2 * (2 * m + 3)) / (m + 2) := by field_simp; linear_combination e2
  have c3e : c3 = c2 * (2 * (2 * m + 5)) / (m + 3) := by field_simp; linear_combination e3
  have d1e : d1 = d0 * (2 * (2 * j + 1)) / (j + 1) := by field_simp; linear_combination f1
  have k1 : (m + 1 + j) + 1 - (j + 1) = m + 1 := by ring
  have k2 : (m + 1 + j) + 2 - (j + 1) = m + 2 := by ring
  have k3 : (m + 1 + j) + 1 - j = m + 2 := by ring
  have k4 : (m + 1 + j) + 2 - j = m + 3 := by ring
  rw [k1, k2, k3, k4, B3e, B2e, B1e, B4e, c3e, c2e, c1e, d1e]
  unfold a2c a1c a0c xc
  field_simp
  ring


theorem interior1 (m j : ℕ) :
    a2c ((m + 1 + j : ℕ) : ℚ) * F1 (m + 1 + 1 + 1 + j) j + a1c ((m + 1 + j : ℕ) : ℚ) * F1 (m + 1 + 1 + j) j
      + a0c ((m + 1 + j : ℕ) : ℚ) * F1 (m + 1 + j) j = G1 (m + 1 + j) (j + 1) - G1 (m + 1 + j) j := by
  have hF0 := F1n (m + 1) j
  have hF1 := F1n (m + 1 + 1) j
  have hF2 := F1n (m + 1 + 1 + 1) j
  have hF3 : F1 (m + 1 + j) (j + 1) = (((m + (j + 1)).choose (j + 1) : ℕ) : ℚ) ^ 2
      * ((Nat.centralBinom m : ℕ) : ℚ) * ((Nat.centralBinom (j + 1) : ℕ) : ℚ) := by
    rw [show m + 1 + j = m + (j + 1) by omega]
    exact F1n m (j + 1)
  have r1 := chL1 m j
  have r2 := chL1 (m + 1) j
  have r3 := chL1 (m + 1 + 1) j
  have r4 := chL2 m j
  have e1 := cbL m
  have e2 := cbL (m + 1)
  have e3 := cbL (m + 1 + 1)
  have f1 := cbL j
  push_cast at r2 r3 e2 e3
  have key := alg1 (j : ℚ) (m : ℚ) (((m + j).choose j : ℕ) : ℚ) (((m + 1 + j).choose j : ℕ) : ℚ)
    (((m + 1 + 1 + j).choose j : ℕ) : ℚ) (((m + 1 + 1 + 1 + j).choose j : ℕ) : ℚ)
    (((m + (j + 1)).choose (j + 1) : ℕ) : ℚ) ((Nat.centralBinom m : ℕ) : ℚ)
    ((Nat.centralBinom (m + 1) : ℕ) : ℚ) ((Nat.centralBinom (m + 1 + 1) : ℕ) : ℚ)
    ((Nat.centralBinom (m + 1 + 1 + 1) : ℕ) : ℚ) ((Nat.centralBinom j : ℕ) : ℚ)
    ((Nat.centralBinom (j + 1) : ℕ) : ℚ) (by positivity) (by positivity)
    r1 (by linear_combination r2) (by linear_combination r3) r4 e1 (by linear_combination e2)
    (by linear_combination e3) f1
  unfold G1
  rw [hF0, hF1, hF2, hF3]
  push_cast
  linear_combination key

theorem F1_b0 (n : ℕ) : F1 n n = ((Nat.centralBinom n : ℕ) : ℚ) := by
  have h := F1n 0 n
  simp only [Nat.zero_add, Nat.choose_self, Nat.centralBinom_zero] at h
  rw [h]; push_cast; ring

theorem F1_b1 (n : ℕ) : F1 (n + 1) n = ((n : ℚ) + 1) ^ 2 * 2 * ((Nat.centralBinom n : ℕ) : ℚ) := by
  have h := F1n 1 n
  rw [show n + 1 = 1 + n by omega, h]
  have r := chL1 0 n
  simp only [Nat.zero_add, Nat.choose_self] at r
  have c : Nat.centralBinom 1 = 2 := by decide
  rw [c]
  push_cast at r ⊢
  have r' : (((1 + n).choose n : ℕ) : ℚ) = (n : ℚ) + 1 := by linear_combination r
  rw [r']

theorem F1_b2 (n : ℕ) :
    F1 (n + 2) n = (((n : ℚ) + 1) * ((n : ℚ) + 2) / 2) ^ 2 * 6 * ((Nat.centralBinom n : ℕ) : ℚ) := by
  have h := F1n 2 n
  rw [show n + 2 = 2 + n by omega, h]
  have r := chL1 0 n
  simp only [Nat.zero_add, Nat.choose_self] at r
  have r2 := chL1 1 n
  have c : Nat.centralBinom 2 = 6 := by decide
  rw [c]
  push_cast at r r2 ⊢
  have r' : (((1 + n).choose n : ℕ) : ℚ) = (n : ℚ) + 1 := by linear_combination r
  have r2' : (((1 + 1 + n).choose n : ℕ) : ℚ) = ((n : ℚ) + 1) * ((n : ℚ) + 2) / 2 := by
    rw [r'] at r2
    linear_combination (1 / 2 : ℚ) * r2
  rw [show 2 + n = 1 + 1 + n by omega, r2']

def D (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), F1 n j

theorem alg1b (n c0 c1 c2 : ℚ) (hn : 0 ≤ n) (e1 : c1 * (n + 1) = c0 * (2 * (2 * n + 1)))
    (e2 : c2 * (n + 2) = c1 * (2 * (2 * n + 3))) :
    a2c n * (((n + 1) * (n + 2) / 2) ^ 2 * 6 * c0 + ((n + 1) + 1) ^ 2 * 2 * c1 + c2)
      + a1c n * ((n + 1) ^ 2 * 2 * c0 + c1) + a0c n * c0
      + n ^ 3 * (2 * n - 2 * n + 1) * xc n n * c0 / ((n + 1 - n) ^ 3 * (n + 2 - n) ^ 3) = 0 := by
  have h1 : n + 1 ≠ 0 := by positivity
  have h2 : n + 2 ≠ 0 := by positivity
  have c1e : c1 = c0 * (2 * (2 * n + 1)) / (n + 1) := by field_simp; linear_combination e1
  have c2e : c2 = c1 * (2 * (2 * n + 3)) / (n + 2) := by field_simp; linear_combination e2
  have k1 : n + 1 - n = 1 := by ring
  have k2 : n + 2 - n = 2 := by ring
  rw [k1, k2, c2e, c1e]
  unfold a2c a1c a0c xc
  field_simp
  ring

theorem rec1 (n : ℕ) : a2c n * D (n + 2) + a1c n * D (n + 1) + a0c n * D n = 0 := by
  have tele : ∑ j ∈ range n, (a2c n * F1 (n + 2) j + a1c n * F1 (n + 1) j + a0c n * F1 n j)
      = G1 n n - G1 n 0 := by
    rw [← Finset.sum_range_sub (G1 n) n]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + j := ⟨n - 1 - j, by omega⟩
    have := interior1 m j
    rw [show m + 1 + j + 2 = m + 1 + 1 + 1 + j by omega, show m + 1 + j + 1 = m + 1 + 1 + j by omega]
    exact this
  have hG0 : G1 n 0 = 0 := by unfold G1; simp
  have hGn : G1 n n = (n : ℚ) ^ 3 * (2 * (n : ℚ) - 2 * n + 1) * xc n n * ((Nat.centralBinom n : ℕ) : ℚ)
      / (((n : ℚ) + 1 - n) ^ 3 * ((n : ℚ) + 2 - n) ^ 3) := by
    unfold G1; rw [F1_b0]
  have hD0 : D n = ∑ j ∈ range n, F1 n j + F1 n n := by
    unfold D; rw [Finset.sum_range_succ]
  have hD1 : D (n + 1) = ∑ j ∈ range n, F1 (n + 1) j + F1 (n + 1) n + F1 (n + 1) (n + 1) := by
    unfold D; rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hD2 : D (n + 2) = ∑ j ∈ range n, F1 (n + 2) j + F1 (n + 2) n + F1 (n + 2) (n + 1)
      + F1 (n + 2) (n + 2) := by
    unfold D; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have b21 : F1 (n + 2) (n + 1) = (((n + 1 : ℕ) : ℚ) + 1) ^ 2 * 2 * ((Nat.centralBinom (n + 1) : ℕ) : ℚ) :=
    F1_b1 (n + 1)
  have e1 := cbL n
  have e2 : ((Nat.centralBinom (n + 2) : ℕ) : ℚ) * ((n : ℚ) + 2)
      = ((Nat.centralBinom (n + 1) : ℕ) : ℚ) * (2 * (2 * (n : ℚ) + 3)) := by
    have := cbL (n + 1)
    push_cast at this
    linear_combination this
  have key := alg1b (n : ℚ) ((Nat.centralBinom n : ℕ) : ℚ) ((Nat.centralBinom (n + 1) : ℕ) : ℚ)
    ((Nat.centralBinom (n + 2) : ℕ) : ℚ) (by positivity) e1 e2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at tele
  rw [hD0, hD1, hD2, F1_b0 n, F1_b0 (n + 1), F1_b0 (n + 2), F1_b1 n, F1_b2 n, b21]
  rw [hG0, hGn] at tele
  push_cast
  linear_combination tele + key


/-! ### The second sum -/

def F2 (n j : ℕ) : ℚ :=
  (4 : ℚ) ^ (n - 2 * j) * ((((2 * j).choose j) ^ 2 * (3 * j).choose j : ℕ) : ℚ) * (((n + j).choose (3 * j) : ℕ) : ℚ)

theorem F2n (m j : ℕ) :
    F2 (m + 2 * j) j = (4 : ℚ) ^ m * ((Nat.centralBinom j : ℕ) : ℚ) ^ 2 * (((3 * j).choose j : ℕ) : ℚ)
      * (((m + 3 * j).choose (3 * j) : ℕ) : ℚ) := by
  unfold F2 Nat.centralBinom
  have e1 : m + 2 * j - 2 * j = m := by omega
  have e2 : m + 2 * j + j = m + 3 * j := by omega
  rw [e1, e2]
  push_cast
  ring

theorem Tstep (j : ℕ) :
    (((3 * (j + 1)).choose (j + 1) : ℕ) : ℚ) * (2 * ((j : ℚ) + 1) * (2 * (j : ℚ) + 1))
      = (((3 * j).choose j : ℕ) : ℚ) * (3 * (3 * (j : ℚ) + 2) * (3 * (j : ℚ) + 1)) := by
  have h1 := chL2 (2 * j + 1 + 1) j
  have h2 := chL1 (2 * j + 1) j
  have h3 := chL1 (2 * j) j
  rw [show 3 * (j + 1) = 2 * j + 1 + 1 + (j + 1) by omega, show 3 * j = 2 * j + j by omega]
  push_cast at h1 h2 h3 ⊢
  have a1 : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  have a2 : (2 * (j : ℚ) + 1 + 1) ≠ 0 := by positivity
  have a3 : ((j : ℚ) + 1) ≠ 0 := by positivity
  have e3 : (((2 * j + 1 + j).choose j : ℕ) : ℚ)
      = (((2 * j + j).choose j : ℕ) : ℚ) * (2 * (j : ℚ) + j + 1) / (2 * (j : ℚ) + 1) := by
    field_simp; linear_combination h3
  have e2 : (((2 * j + 1 + 1 + j).choose j : ℕ) : ℚ)
      = (((2 * j + 1 + j).choose j : ℕ) : ℚ) * (2 * (j : ℚ) + 1 + j + 1) / (2 * (j : ℚ) + 1 + 1) := by
    field_simp; linear_combination h2
  have e1 : (((2 * j + 1 + 1 + (j + 1)).choose (j + 1) : ℕ) : ℚ)
      = (((2 * j + 1 + 1 + j).choose j : ℕ) : ℚ) * (2 * (j : ℚ) + 1 + 1 + j + 1) / ((j : ℚ) + 1) := by
    field_simp; linear_combination h1
  rw [e1, e2, e3]
  field_simp
  ring

theorem Bstep (m j : ℕ) :
    (((m + 3 * (j + 1)).choose (3 * (j + 1)) : ℕ) : ℚ)
        * ((3 * (j : ℚ) + 1) * (3 * (j : ℚ) + 2) * (3 * (j : ℚ) + 3))
      = (((m + 3 * j).choose (3 * j) : ℕ) : ℚ)
        * (((m : ℚ) + 3 * j + 1) * ((m : ℚ) + 3 * j + 2) * ((m : ℚ) + 3 * j + 3)) := by
  have h1 := chL2 m (3 * j)
  have h2 := chL2 m (3 * j + 1)
  have h3 := chL2 m (3 * j + 1 + 1)
  rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by omega]
  push_cast at h1 h2 h3 ⊢
  have a1 : (3 * (j : ℚ) + 1) ≠ 0 := by positivity
  have a2 : (3 * (j : ℚ) + 1 + 1) ≠ 0 := by positivity
  have a3 : (3 * (j : ℚ) + 1 + 1 + 1) ≠ 0 := by positivity
  have e1 : (((m + (3 * j + 1)).choose (3 * j + 1) : ℕ) : ℚ)
      = (((m + 3 * j).choose (3 * j) : ℕ) : ℚ) * ((m : ℚ) + 3 * j + 1) / (3 * (j : ℚ) + 1) := by
    field_simp; linear_combination h1
  have e2 : (((m + (3 * j + 1 + 1)).choose (3 * j + 1 + 1) : ℕ) : ℚ)
      = (((m + (3 * j + 1)).choose (3 * j + 1) : ℕ) : ℚ) * ((m : ℚ) + (3 * j + 1) + 1) / (3 * (j : ℚ) + 1 + 1) := by
    field_simp; linear_combination h2
  have e3 : (((m + (3 * j + 1 + 1 + 1)).choose (3 * j + 1 + 1 + 1) : ℕ) : ℚ)
      = (((m + (3 * j + 1 + 1)).choose (3 * j + 1 + 1) : ℕ) : ℚ) * ((m : ℚ) + (3 * j + 1 + 1) + 1)
        / (3 * (j : ℚ) + 1 + 1 + 1) := by
    field_simp; linear_combination h3
  rw [e3, e2, e1]
  field_simp
  ring

def G2 (n j : ℕ) : ℚ :=
  -192 * (3 * (n : ℚ) + 4) * (j : ℚ) ^ 4 * F2 n j / (((n : ℚ) + 1 - 2 * j) * ((n : ℚ) + 2 - 2 * j))

theorem alg2 (j m P b B1 B2 B3 B4 Bn d0 d1 t0 t1 : ℚ) (hj : 0 ≤ j) (hm : 0 ≤ m)
    (r1 : B1 * (m + 1) = b * (m + 3 * j + 1)) (r2 : B2 * (m + 2) = B1 * (m + 3 * j + 2))
    (r3 : B3 * (m + 3) = B2 * (m + 3 * j + 3)) (r4 : B4 * (m + 4) = B3 * (m + 3 * j + 4))
    (rn : Bn * ((3 * j + 1) * (3 * j + 2) * (3 * j + 3)) = b * ((m + 3 * j + 1) * (m + 3 * j + 2) * (m + 3 * j + 3)))
    (f1 : d1 * (j + 1) = d0 * (2 * (2 * j + 1)))
    (g1 : t1 * (2 * (j + 1) * (2 * j + 1)) = t0 * (3 * (3 * j + 2) * (3 * j + 1))) :
    a2c (m + 2 + 2 * j) * (256 * P * d0 ^ 2 * t0 * B4) + a1c (m + 2 + 2 * j) * (64 * P * d0 ^ 2 * t0 * B3)
      + a0c (m + 2 + 2 * j) * (16 * P * d0 ^ 2 * t0 * B2)
    = -192 * (3 * (m + 2 + 2 * j) + 4) * (j + 1) ^ 4 * (P * d1 ^ 2 * t1 * Bn)
        / (((m + 2 + 2 * j) + 1 - 2 * (j + 1)) * ((m + 2 + 2 * j) + 2 - 2 * (j + 1)))
      - -192 * (3 * (m + 2 + 2 * j) + 4) * j ^ 4 * (16 * P * d0 ^ 2 * t0 * B2)
        / (((m + 2 + 2 * j) + 1 - 2 * j) * ((m + 2 + 2 * j) + 2 - 2 * j)) := by
  have h1 : m + 1 ≠ 0 := by positivity
  have h2 : m + 2 ≠ 0 := by positivity
  have h3 : m + 3 ≠ 0 := by positivity
  have h4 : m + 4 ≠ 0 := by positivity
  have hj1 : j + 1 ≠ 0 := by positivity
  have hj2 : 2 * j + 1 ≠ 0 := by positivity
  have hj3 : 3 * j + 1 ≠ 0 := by positivity
  have hj4 : 3 * j + 2 ≠ 0 := by positivity
  have hj5 : 3 * j + 3 ≠ 0 := by positivity
  have B1e : B1 = b * (m + 3 * j + 1) / (m + 1) := by field_simp; linear_combination r1
  have B2e : B2 = B1 * (m + 3 * j + 2) / (m + 2) := by field_simp; linear_combination r2
  have B3e : B3 = B2 * (m + 3 * j + 3) / (m + 3) := by field_simp; linear_combination r3
  have B4e : B4 = B3 * (m + 3 * j + 4) / (m + 4) := by field_simp; linear_combination r4
  have Bne : Bn = b * ((m + 3 * j + 1) * (m + 3 * j + 2) * (m + 3 * j + 3))
      / ((3 * j + 1) * (3 * j + 2) * (3 * j + 3)) := by field_simp; linear_combination rn
  have d1e : d1 = d0 * (2 * (2 * j + 1)) / (j + 1) := by field_simp; linear_combination f1
  have t1e : t1 = t0 * (3 * (3 * j + 2) * (3 * j + 1)) / (2 * (j + 1) * (2 * j + 1)) := by
    field_simp; linear_combination g1
  have k1 : (m + 2 + 2 * j) + 1 - 2 * (j + 1) = m + 1 := by ring
  have k2 : (m + 2 + 2 * j) + 2 - 2 * (j + 1) = m + 2 := by ring
  have k3 : (m + 2 + 2 * j) + 1 - 2 * j = m + 3 := by ring
  have k4 : (m + 2 + 2 * j) + 2 - 2 * j = m + 4 := by ring
  rw [k1, k2, k3, k4, B4e, B3e, B2e, B1e, Bne, d1e, t1e]
  unfold a2c a1c a0c
  field_simp
  ring

theorem interior2 (m j : ℕ) :
    a2c ((m + 1 + 1 + 2 * j : ℕ) : ℚ) * F2 (m + 1 + 1 + 1 + 1 + 2 * j) j
      + a1c ((m + 1 + 1 + 2 * j : ℕ) : ℚ) * F2 (m + 1 + 1 + 1 + 2 * j) j
      + a0c ((m + 1 + 1 + 2 * j : ℕ) : ℚ) * F2 (m + 1 + 1 + 2 * j) j
    = G2 (m + 1 + 1 + 2 * j) (j + 1) - G2 (m + 1 + 1 + 2 * j) j := by
  have hF0 := F2n (m + 1 + 1) j
  have hF1 := F2n (m + 1 + 1 + 1) j
  have hF2 := F2n (m + 1 + 1 + 1 + 1) j
  have hF3 : F2 (m + 1 + 1 + 2 * j) (j + 1) = (4 : ℚ) ^ m * ((Nat.centralBinom (j + 1) : ℕ) : ℚ) ^ 2
      * (((3 * (j + 1)).choose (j + 1) : ℕ) : ℚ) * (((m + 3 * (j + 1)).choose (3 * (j + 1)) : ℕ) : ℚ) := by
    rw [show m + 1 + 1 + 2 * j = m + 2 * (j + 1) by omega]
    exact F2n m (j + 1)
  have r1 := chL1 m (3 * j)
  have r2 := chL1 (m + 1) (3 * j)
  have r3 := chL1 (m + 1 + 1) (3 * j)
  have r4 := chL1 (m + 1 + 1 + 1) (3 * j)
  have rn := Bstep m j
  have f1 := cbL j
  have g1 := Tstep j
  push_cast at r1 r2 r3 r4
  have key := alg2 (j : ℚ) (m : ℚ) ((4 : ℚ) ^ m) (((m + 3 * j).choose (3 * j) : ℕ) : ℚ)
    (((m + 1 + 3 * j).choose (3 * j) : ℕ) : ℚ) (((m + 1 + 1 + 3 * j).choose (3 * j) : ℕ) : ℚ)
    (((m + 1 + 1 + 1 + 3 * j).choose (3 * j) : ℕ) : ℚ) (((m + 1 + 1 + 1 + 1 + 3 * j).choose (3 * j) : ℕ) : ℚ)
    (((m + 3 * (j + 1)).choose (3 * (j + 1)) : ℕ) : ℚ) ((Nat.centralBinom j : ℕ) : ℚ)
    ((Nat.centralBinom (j + 1) : ℕ) : ℚ) (((3 * j).choose j : ℕ) : ℚ) (((3 * (j + 1)).choose (j + 1) : ℕ) : ℚ)
    (by positivity) (by positivity)
    (by linear_combination r1) (by linear_combination r2) (by linear_combination r3)
    (by linear_combination r4) rn f1 g1
  unfold G2
  rw [hF0, hF1, hF2, hF3]
  unfold a2c a1c a0c at key ⊢
  push_cast
  linear_combination key


theorem sb1 (k : ℕ) : (((1 + k).choose k : ℕ) : ℚ) = (k : ℚ) + 1 := by
  have r := chL1 0 k
  simp only [Nat.zero_add, Nat.choose_self] at r
  push_cast at r
  linear_combination r

theorem sb2 (k : ℕ) : (((1 + 1 + k).choose k : ℕ) : ℚ) = ((k : ℚ) + 1) * ((k : ℚ) + 2) / 2 := by
  have r := chL1 1 k
  rw [sb1 k] at r
  push_cast at r
  linear_combination (1 / 2 : ℚ) * r

theorem sb3 (k : ℕ) :
    (((1 + 1 + 1 + k).choose k : ℕ) : ℚ) = ((k : ℚ) + 1) * ((k : ℚ) + 2) * ((k : ℚ) + 3) / 6 := by
  have r := chL1 (1 + 1) k
  rw [sb2 k] at r
  push_cast at r
  linear_combination (1 / 3 : ℚ) * r

theorem F2_b0 (t : ℕ) :
    F2 (2 * t) t = ((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ) := by
  have h := F2n 0 t
  simp only [Nat.zero_add, Nat.choose_self] at h
  rw [h]; push_cast; ring

theorem F2_b1 (t : ℕ) :
    F2 (2 * t + 1) t = 4 * ((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ)
      * (3 * (t : ℚ) + 1) := by
  have h := F2n 1 t
  rw [show 2 * t + 1 = 1 + 2 * t by omega, h, sb1 (3 * t)]
  push_cast; ring

theorem F2_b2 (t : ℕ) :
    F2 (2 * t + 2) t = 16 * ((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ)
      * ((3 * (t : ℚ) + 1) * (3 * (t : ℚ) + 2) / 2) := by
  have h := F2n (1 + 1) t
  rw [show 2 * t + 2 = 1 + 1 + 2 * t by omega, h, sb2 (3 * t)]
  push_cast; ring

theorem F2_b3 (t : ℕ) :
    F2 (2 * t + 3) t = 64 * ((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ)
      * ((3 * (t : ℚ) + 1) * (3 * (t : ℚ) + 2) * (3 * (t : ℚ) + 3) / 6) := by
  have h := F2n (1 + 1 + 1) t
  rw [show 2 * t + 3 = 1 + 1 + 1 + 2 * t by omega, h, sb3 (3 * t)]
  push_cast; ring

def E (n : ℕ) : ℚ := ∑ j ∈ range (n / 2 + 1), F2 n j

theorem tele2 (n : ℕ) :
    ∑ j ∈ range (n / 2), (a2c n * F2 (n + 2) j + a1c n * F2 (n + 1) j + a0c n * F2 n j)
      = G2 n (n / 2) - G2 n 0 := by
  rw [← Finset.sum_range_sub (G2 n) (n / 2)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 + 1 + 2 * j := ⟨n - 2 - 2 * j, by omega⟩
  subst hm
  have := interior2 m j
  rw [show m + 1 + 1 + 2 * j + 2 = m + 1 + 1 + 1 + 1 + 2 * j by omega,
    show m + 1 + 1 + 2 * j + 1 = m + 1 + 1 + 1 + 2 * j by omega]
  exact this

theorem alg2e (t d0 d1 t0 t1 : ℚ) (ht : 0 ≤ t) (f1 : d1 * (t + 1) = d0 * (2 * (2 * t + 1)))
    (g1 : t1 * (2 * (t + 1) * (2 * t + 1)) = t0 * (3 * (3 * t + 2) * (3 * t + 1))) :
    a2c (2 * t) * (16 * d0 ^ 2 * t0 * ((3 * t + 1) * (3 * t + 2) / 2) + d1 ^ 2 * t1)
      + a1c (2 * t) * (4 * d0 ^ 2 * t0 * (3 * t + 1)) + a0c (2 * t) * (d0 ^ 2 * t0)
      + -192 * (3 * (2 * t) + 4) * t ^ 4 * (d0 ^ 2 * t0) / ((2 * t + 1 - 2 * t) * (2 * t + 2 - 2 * t)) = 0 := by
  have hj1 : t + 1 ≠ 0 := by positivity
  have hj2 : 2 * t + 1 ≠ 0 := by positivity
  have d1e : d1 = d0 * (2 * (2 * t + 1)) / (t + 1) := by field_simp; linear_combination f1
  have t1e : t1 = t0 * (3 * (3 * t + 2) * (3 * t + 1)) / (2 * (t + 1) * (2 * t + 1)) := by
    field_simp; linear_combination g1
  have k1 : 2 * t + 1 - 2 * t = 1 := by ring
  have k2 : 2 * t + 2 - 2 * t = 2 := by ring
  rw [k1, k2, d1e, t1e]
  unfold a2c a1c a0c
  field_simp
  ring

theorem alg2o (t d0 d1 t0 t1 : ℚ) (ht : 0 ≤ t) (f1 : d1 * (t + 1) = d0 * (2 * (2 * t + 1)))
    (g1 : t1 * (2 * (t + 1) * (2 * t + 1)) = t0 * (3 * (3 * t + 2) * (3 * t + 1))) :
    a2c (2 * t + 1) * (64 * d0 ^ 2 * t0 * ((3 * t + 1) * (3 * t + 2) * (3 * t + 3) / 6)
        + 4 * d1 ^ 2 * t1 * (3 * (t + 1) + 1))
      + a1c (2 * t + 1) * (16 * d0 ^ 2 * t0 * ((3 * t + 1) * (3 * t + 2) / 2) + d1 ^ 2 * t1)
      + a0c (2 * t + 1) * (4 * d0 ^ 2 * t0 * (3 * t + 1))
      + -192 * (3 * (2 * t + 1) + 4) * t ^ 4 * (4 * d0 ^ 2 * t0 * (3 * t + 1))
          / ((2 * t + 1 + 1 - 2 * t) * (2 * t + 1 + 2 - 2 * t)) = 0 := by
  have hj1 : t + 1 ≠ 0 := by positivity
  have hj2 : 2 * t + 1 ≠ 0 := by positivity
  have d1e : d1 = d0 * (2 * (2 * t + 1)) / (t + 1) := by field_simp; linear_combination f1
  have t1e : t1 = t0 * (3 * (3 * t + 2) * (3 * t + 1)) / (2 * (t + 1) * (2 * t + 1)) := by
    field_simp; linear_combination g1
  have k1 : 2 * t + 1 + 1 - 2 * t = 2 := by ring
  have k2 : 2 * t + 1 + 2 - 2 * t = 3 := by ring
  rw [k1, k2, d1e, t1e]
  unfold a2c a1c a0c
  field_simp
  ring

theorem rec2 (n : ℕ) : a2c n * E (n + 2) + a1c n * E (n + 1) + a0c n * E n = 0 := by
  have tele := tele2 n
  have hG0 : G2 n 0 = 0 := by unfold G2; simp
  rw [hG0, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at tele
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · have q0 : 2 * t / 2 = t := by omega
    have q1 : (2 * t + 1) / 2 = t := by omega
    have q2 : (2 * t + 2) / 2 = t + 1 := by omega
    rw [q0] at tele
    have hE0 : E (2 * t) = ∑ j ∈ range t, F2 (2 * t) j + F2 (2 * t) t := by
      unfold E; rw [q0, Finset.sum_range_succ]
    have hE1 : E (2 * t + 1) = ∑ j ∈ range t, F2 (2 * t + 1) j + F2 (2 * t + 1) t := by
      unfold E; rw [q1, Finset.sum_range_succ]
    have hE2 : E (2 * t + 2) = ∑ j ∈ range t, F2 (2 * t + 2) j + F2 (2 * t + 2) t
        + F2 (2 * t + 2) (t + 1) := by
      unfold E; rw [q2, Finset.sum_range_succ, Finset.sum_range_succ]
    have b22 : F2 (2 * t + 2) (t + 1) = ((Nat.centralBinom (t + 1) : ℕ) : ℚ) ^ 2
        * (((3 * (t + 1)).choose (t + 1) : ℕ) : ℚ) := by
      rw [show 2 * t + 2 = 2 * (t + 1) by omega]; exact F2_b0 (t + 1)
    have key := alg2e (t : ℚ) ((Nat.centralBinom t : ℕ) : ℚ) ((Nat.centralBinom (t + 1) : ℕ) : ℚ)
      (((3 * t).choose t : ℕ) : ℚ) (((3 * (t + 1)).choose (t + 1) : ℕ) : ℚ) (by positivity)
      (cbL t) (Tstep t)
    have hGn : G2 (2 * t) t = -192 * (3 * (2 * (t : ℚ)) + 4) * (t : ℚ) ^ 4
        * (((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ))
        / ((2 * (t : ℚ) + 1 - 2 * t) * (2 * (t : ℚ) + 2 - 2 * t)) := by
      unfold G2; rw [F2_b0]; push_cast; ring
    rw [hGn] at tele
    rw [hE0, hE1, hE2, b22, F2_b0, F2_b1, F2_b2]
    unfold a2c a1c a0c at key tele ⊢
    push_cast at tele ⊢
    linear_combination tele + key
  · have q0 : (2 * t + 1) / 2 = t := by omega
    have q1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
    have q2 : (2 * t + 1 + 2) / 2 = t + 1 := by omega
    rw [q0] at tele
    have hE0 : E (2 * t + 1) = ∑ j ∈ range t, F2 (2 * t + 1) j + F2 (2 * t + 1) t := by
      unfold E; rw [q0, Finset.sum_range_succ]
    have hE1 : E (2 * t + 1 + 1) = ∑ j ∈ range t, F2 (2 * t + 1 + 1) j + F2 (2 * t + 1 + 1) t
        + F2 (2 * t + 1 + 1) (t + 1) := by
      unfold E; rw [q1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hE2 : E (2 * t + 1 + 2) = ∑ j ∈ range t, F2 (2 * t + 1 + 2) j + F2 (2 * t + 1 + 2) t
        + F2 (2 * t + 1 + 2) (t + 1) := by
      unfold E; rw [q2, Finset.sum_range_succ, Finset.sum_range_succ]
    have b11 : F2 (2 * t + 1 + 1) t = 16 * ((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ)
        * ((3 * (t : ℚ) + 1) * (3 * (t : ℚ) + 2) / 2) := F2_b2 t
    have b12 : F2 (2 * t + 1 + 1) (t + 1) = ((Nat.centralBinom (t + 1) : ℕ) : ℚ) ^ 2
        * (((3 * (t + 1)).choose (t + 1) : ℕ) : ℚ) := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega]; exact F2_b0 (t + 1)
    have b21 : F2 (2 * t + 1 + 2) t = 64 * ((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ)
        * ((3 * (t : ℚ) + 1) * (3 * (t : ℚ) + 2) * (3 * (t : ℚ) + 3) / 6) := F2_b3 t
    have b22 : F2 (2 * t + 1 + 2) (t + 1) = 4 * ((Nat.centralBinom (t + 1) : ℕ) : ℚ) ^ 2
        * (((3 * (t + 1)).choose (t + 1) : ℕ) : ℚ) * (3 * ((t + 1 : ℕ) : ℚ) + 1) := by
      rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega]; exact F2_b1 (t + 1)
    have key := alg2o (t : ℚ) ((Nat.centralBinom t : ℕ) : ℚ) ((Nat.centralBinom (t + 1) : ℕ) : ℚ)
      (((3 * t).choose t : ℕ) : ℚ) (((3 * (t + 1)).choose (t + 1) : ℕ) : ℚ) (by positivity)
      (cbL t) (Tstep t)
    have hGn : G2 (2 * t + 1) t = -192 * (3 * (2 * (t : ℚ) + 1) + 4) * (t : ℚ) ^ 4
        * (4 * ((Nat.centralBinom t : ℕ) : ℚ) ^ 2 * (((3 * t).choose t : ℕ) : ℚ) * (3 * (t : ℚ) + 1))
        / ((2 * (t : ℚ) + 1 + 1 - 2 * t) * (2 * (t : ℚ) + 1 + 2 - 2 * t)) := by
      unfold G2; rw [F2_b1]; push_cast; ring
    rw [hGn] at tele
    rw [hE0, hE1, hE2, b11, b12, b21, b22, F2_b1]
    unfold a2c a1c a0c at key tele ⊢
    push_cast at tele ⊢
    linear_combination tele + key

theorem D_eq_E : ∀ k : ℕ, D k = E k ∧ D (k + 1) = E (k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [D, E, F1, F2]
    · simp [D, E, F1, F2, Finset.sum_range_succ]
      norm_num
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := rec1 k
    have h2 := rec2 k
    have ha : a2c (k : ℚ) ≠ 0 := by unfold a2c; positivity
    have : a2c (k : ℚ) * (D (k + 2) - E (k + 2)) = 0 := by
      rw [ih.1, ih.2] at h1
      linear_combination h1 - h2
    have h3 := (mul_eq_zero.mp this).resolve_left ha
    exact sub_eq_zero.mp h3

end OMA.DombAux

theorem OMA.solution : OMA.R_oeis_a228289_R1.H1 := by
  intro k
  have h := (OMA.DombAux.D_eq_E k).1
  have hD : ((OMA.S_oeis_a228289.domb k : ℤ) : ℚ) = OMA.DombAux.D k := by
    unfold OMA.S_oeis_a228289.domb OMA.DombAux.D OMA.DombAux.F1
    push_cast
    rfl
  have hE : (((∑ j ∈ Finset.range (k / 2 + 1), (4 : ℤ) ^ (k - 2 * j)
      * (((2 * j).choose j ^ 2 * (3 * j).choose j : ℕ) : ℤ) * ((k + j).choose (3 * j) : ℤ)) : ℤ) : ℚ)
      = OMA.DombAux.E k := by
    unfold OMA.DombAux.E OMA.DombAux.F2
    push_cast
    rfl
  have key : ((OMA.S_oeis_a228289.domb k : ℤ) : ℚ) = (((∑ j ∈ Finset.range (k / 2 + 1), (4 : ℤ) ^ (k - 2 * j)
      * (((2 * j).choose j ^ 2 * (3 * j).choose j : ℕ) : ℤ) * ((k + j).choose (3 * j) : ℤ)) : ℤ) : ℚ) := by
    rw [hD, hE, h]
  exact_mod_cast key
