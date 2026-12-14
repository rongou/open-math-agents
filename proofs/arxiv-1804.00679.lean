import OMAStatements.S_arxiv_1804_00679
import Mathlib

-- The line classes on S_8 (arXiv:1804.00679, Section 2). Sort the coefficients (Tuple.sort).
-- Σ (3 a_i - d)² = 9 + 6d - d² ≥ 0 bounds d to [-1, 7]. For d ≠ 3 the sum of the
-- nonnegative integers (b_i - v)(b_i - v - 1) is ≤ 0 for a suitable v, so every b_i lies in
-- [v, v + 1] and the linear sum and the order fix the tuple; for d = 3, Σ (b_i - 1)² = 2.

namespace OMA.Proof_arxiv_1804_00679

theorem nn (b v : ℤ) : 0 ≤ (b - v) * (b - v - 1) := by
  rcases le_or_gt b v with h | h
  · nlinarith
  · nlinarith

theorem sum8 (v b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) :
    0 ≤ (b0 - v) * (b0 - v - 1) + (b1 - v) * (b1 - v - 1) + (b2 - v) * (b2 - v - 1) +
      (b3 - v) * (b3 - v - 1) + (b4 - v) * (b4 - v - 1) + (b5 - v) * (b5 - v - 1) +
      (b6 - v) * (b6 - v - 1) + (b7 - v) * (b7 - v - 1) := by
  have n0 := nn b0 v; have n1 := nn b1 v; have n2 := nn b2 v; have n3 := nn b3 v
  have n4 := nn b4 v; have n5 := nn b5 v; have n6 := nn b6 v; have n7 := nn b7 v
  linarith

theorem two_vals' (b v : ℤ) (h : (b - v) * (b - v - 1) ≤ 0) : v ≤ b ∧ b ≤ v + 1 := by
  have h' : (b - v) * (b - v - 1) = 0 := le_antisymm h (nn b v)
  rcases mul_eq_zero.mp h' with h0 | h0 <;> constructor <;> linarith

theorem pin (v b0 b1 b2 b3 b4 b5 b6 b7 : ℤ)
    (hs : (b0 - v) * (b0 - v - 1) + (b1 - v) * (b1 - v - 1) + (b2 - v) * (b2 - v - 1) +
      (b3 - v) * (b3 - v - 1) + (b4 - v) * (b4 - v - 1) + (b5 - v) * (b5 - v - 1) +
      (b6 - v) * (b6 - v - 1) + (b7 - v) * (b7 - v - 1) ≤ 0) :
    (v ≤ b0 ∧ b0 ≤ v + 1) ∧ (v ≤ b1 ∧ b1 ≤ v + 1) ∧ (v ≤ b2 ∧ b2 ≤ v + 1) ∧
    (v ≤ b3 ∧ b3 ≤ v + 1) ∧ (v ≤ b4 ∧ b4 ≤ v + 1) ∧ (v ≤ b5 ∧ b5 ≤ v + 1) ∧
    (v ≤ b6 ∧ b6 ≤ v + 1) ∧ (v ≤ b7 ∧ b7 ≤ v + 1) := by
  generalize e0 : (b0 - v) * (b0 - v - 1) = x0 at hs
  generalize e1 : (b1 - v) * (b1 - v - 1) = x1 at hs
  generalize e2 : (b2 - v) * (b2 - v - 1) = x2 at hs
  generalize e3 : (b3 - v) * (b3 - v - 1) = x3 at hs
  generalize e4 : (b4 - v) * (b4 - v - 1) = x4 at hs
  generalize e5 : (b5 - v) * (b5 - v - 1) = x5 at hs
  generalize e6 : (b6 - v) * (b6 - v - 1) = x6 at hs
  generalize e7 : (b7 - v) * (b7 - v - 1) = x7 at hs
  have n0 := nn b0 v; have n1 := nn b1 v; have n2 := nn b2 v; have n3 := nn b3 v
  have n4 := nn b4 v; have n5 := nn b5 v; have n6 := nn b6 v; have n7 := nn b7 v
  rw [e0] at n0; rw [e1] at n1; rw [e2] at n2; rw [e3] at n3
  rw [e4] at n4; rw [e5] at n5; rw [e6] at n6; rw [e7] at n7
  refine ⟨two_vals' _ _ (by omega), two_vals' _ _ (by omega), two_vals' _ _ (by omega),
    two_vals' _ _ (by omega), two_vals' _ _ (by omega), two_vals' _ _ (by omega),
    two_vals' _ _ (by omega), two_vals' _ _ (by omega)⟩

theorem sq_ge (b : ℤ) : b - 1 ≤ (b - 1) ^ 2 := by
  nlinarith [nn b 1]

theorem sq_ge' (b : ℤ) : 1 - b ≤ (b - 1) ^ 2 := by
  nlinarith [nn b 0]

theorem lo (x : ℤ) (hx : (x - 1) ^ 2 ≤ 2) : 0 ≤ x ∧ x ≤ 2 := by
  constructor <;> nlinarith

theorem dbound (d : ℤ) (hq : 0 ≤ -d ^ 2 + 6 * d + 9) : -1 ≤ d ∧ d ≤ 7 := by
  constructor <;> nlinarith

theorem case0 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : (0 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (0 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
    ![b0, b1, b2, b3, b4, b5, b6, b7] = ![-1, 0, 0, 0, 0, 0, 0, 0] := by
  obtain ⟨m01, m12, m23, m34, m45, m56, m67⟩ := m
  have := pin (-1) b0 b1 b2 b3 b4 b5 b6 b7
    (by linear_combination (-1 : ℤ) * h1 + (2 * (-1) + 1) * h2)
  clear h1
  have e : b0 = -1 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

theorem case1 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : (1 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (1 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
    ![b0, b1, b2, b3, b4, b5, b6, b7] = ![0, 0, 0, 0, 0, 0, 1, 1] := by
  obtain ⟨m01, m12, m23, m34, m45, m56, m67⟩ := m
  have := pin (0) b0 b1 b2 b3 b4 b5 b6 b7
    (by linear_combination (-1 : ℤ) * h1 + (2 * (0) + 1) * h2)
  clear h1
  have e : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 1 ∧ b7 = 1 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

theorem case2 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : (2 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (2 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
    ![b0, b1, b2, b3, b4, b5, b6, b7] = ![0, 0, 0, 1, 1, 1, 1, 1] := by
  obtain ⟨m01, m12, m23, m34, m45, m56, m67⟩ := m
  have := pin (0) b0 b1 b2 b3 b4 b5 b6 b7
    (by linear_combination (-1 : ℤ) * h1 + (2 * (0) + 1) * h2)
  clear h1
  have e : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1 ∧ b6 = 1 ∧ b7 = 1 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

theorem case4 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : (4 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (4 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
    ![b0, b1, b2, b3, b4, b5, b6, b7] = ![1, 1, 1, 1, 1, 2, 2, 2] := by
  obtain ⟨m01, m12, m23, m34, m45, m56, m67⟩ := m
  have := pin (1) b0 b1 b2 b3 b4 b5 b6 b7
    (by linear_combination (-1 : ℤ) * h1 + (2 * (1) + 1) * h2)
  clear h1
  have e : b0 = 1 ∧ b1 = 1 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 2 ∧ b6 = 2 ∧ b7 = 2 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

theorem case5 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : (5 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (5 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
    ![b0, b1, b2, b3, b4, b5, b6, b7] = ![1, 1, 2, 2, 2, 2, 2, 2] := by
  obtain ⟨m01, m12, m23, m34, m45, m56, m67⟩ := m
  have := pin (1) b0 b1 b2 b3 b4 b5 b6 b7
    (by linear_combination (-1 : ℤ) * h1 + (2 * (1) + 1) * h2)
  clear h1
  have e : b0 = 1 ∧ b1 = 1 ∧ b2 = 2 ∧ b3 = 2 ∧ b4 = 2 ∧ b5 = 2 ∧ b6 = 2 ∧ b7 = 2 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

theorem case6 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : (6 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (6 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
    ![b0, b1, b2, b3, b4, b5, b6, b7] = ![2, 2, 2, 2, 2, 2, 2, 3] := by
  obtain ⟨m01, m12, m23, m34, m45, m56, m67⟩ := m
  have := pin (2) b0 b1 b2 b3 b4 b5 b6 b7
    (by linear_combination (-1 : ℤ) * h1 + (2 * (2) + 1) * h2)
  clear h1
  have e : b0 = 2 ∧ b1 = 2 ∧ b2 = 2 ∧ b3 = 2 ∧ b4 = 2 ∧ b5 = 2 ∧ b6 = 2 ∧ b7 = 3 := by omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

theorem casem1 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ)
    (h1 : (-1 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (-1 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) : False := by
  have h := sum8 (-1) b0 b1 b2 b3 b4 b5 b6 b7
  have : (b0 - (-1)) * (b0 - (-1) - 1) + (b1 - (-1)) * (b1 - (-1) - 1) + (b2 - (-1)) * (b2 - (-1) - 1) +
      (b3 - (-1)) * (b3 - (-1) - 1) + (b4 - (-1)) * (b4 - (-1) - 1) + (b5 - (-1)) * (b5 - (-1) - 1) +
      (b6 - (-1)) * (b6 - (-1) - 1) + (b7 - (-1)) * (b7 - (-1) - 1) = -2 := by
    linear_combination (-1 : ℤ) * h1 + (2 * (-1) + 1) * h2
  linarith

theorem case7 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ)
    (h1 : (7 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (7 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) : False := by
  have h := sum8 (2) b0 b1 b2 b3 b4 b5 b6 b7
  have : (b0 - (2)) * (b0 - (2) - 1) + (b1 - (2)) * (b1 - (2) - 1) + (b2 - (2)) * (b2 - (2) - 1) +
      (b3 - (2)) * (b3 - (2) - 1) + (b4 - (2)) * (b4 - (2) - 1) + (b5 - (2)) * (b5 - (2) - 1) +
      (b6 - (2)) * (b6 - (2) - 1) + (b7 - (2)) * (b7 - (2) - 1) = -2 := by
    linear_combination (-1 : ℤ) * h1 + (2 * (2) + 1) * h2
  linarith

theorem case3 (b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : (3 : ℤ) ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * (3 : ℤ) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
    ![b0, b1, b2, b3, b4, b5, b6, b7] = ![0, 1, 1, 1, 1, 1, 1, 2] := by
  obtain ⟨m01, m12, m23, m34, m45, m56, m67⟩ := m
  have hs : (b0 - 1) ^ 2 + (b1 - 1) ^ 2 + (b2 - 1) ^ 2 + (b3 - 1) ^ 2 + (b4 - 1) ^ 2 +
      (b5 - 1) ^ 2 + (b6 - 1) ^ 2 + (b7 - 1) ^ 2 = 2 := by linear_combination (-1 : ℤ) * h1 + 2 * h2
  have hb0 : b0 ≤ 0 := by
    by_contra hc
    have e : b0 = 1 ∧ b1 = 1 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1 ∧ b6 = 1 ∧ b7 = 1 := by omega
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
    norm_num at h1
  clear h1
  have p0 := sq_ge b0
  have q0 := sq_ge' b0
  have p1 := sq_ge b1
  have q1 := sq_ge' b1
  have p2 := sq_ge b2
  have q2 := sq_ge' b2
  have p3 := sq_ge b3
  have q3 := sq_ge' b3
  have p4 := sq_ge b4
  have q4 := sq_ge' b4
  have p5 := sq_ge b5
  have q5 := sq_ge' b5
  have p6 := sq_ge b6
  have q6 := sq_ge' b6
  have p7 := sq_ge b7
  have q7 := sq_ge' b7
  generalize (b0 - 1) ^ 2 = t0 at hs p0 q0
  generalize (b1 - 1) ^ 2 = t1 at hs p1 q1
  generalize (b2 - 1) ^ 2 = t2 at hs p2 q2
  generalize (b3 - 1) ^ 2 = t3 at hs p3 q3
  generalize (b4 - 1) ^ 2 = t4 at hs p4 q4
  generalize (b5 - 1) ^ 2 = t5 at hs p5 q5
  generalize (b6 - 1) ^ 2 = t6 at hs p6 q6
  generalize (b7 - 1) ^ 2 = t7 at hs p7 q7
  have z1 : 0 ≤ t1 := by linarith [p1, q1]
  have z2 : 0 ≤ t2 := by linarith [p2, q2]
  have z3 : 0 ≤ t3 := by linarith [p3, q3]
  have z4 : 0 ≤ t4 := by linarith [p4, q4]
  have z5 : 0 ≤ t5 := by linarith [p5, q5]
  have z6 : 0 ≤ t6 := by linarith [p6, q6]
  have z7 : 0 ≤ t7 := by linarith [p7, q7]
  have e0 : b0 = 0 := by linarith
  subst e0
  have hb1 : 1 ≤ b1 := by
    by_contra hc
    have : b1 = 0 := by omega
    subst this
    linarith
  have hb6 : b6 ≤ 1 := by
    by_contra hc
    linarith
  have e : b1 = 1 ∧ b2 = 1 ∧ b3 = 1 ∧ b4 = 1 ∧ b5 = 1 ∧ b6 = 1 ∧ b7 = 2 := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by linarith⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

theorem core (d b0 b1 b2 b3 b4 b5 b6 b7 : ℤ) (m : b0 ≤ b1 ∧ b1 ≤ b2 ∧ b2 ≤ b3 ∧ b3 ≤ b4 ∧ b4 ≤ b5 ∧ b5 ≤ b6 ∧ b6 ≤ b7)
    (h1 : d ^ 2 - (b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2 + b6 ^ 2 + b7 ^ 2) = -1) (h2 : 3 * d - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) = 1) :
        (d = 0 ∧ ![b0, b1, b2, b3, b4, b5, b6, b7] = ![-1, 0, 0, 0, 0, 0, 0, 0]) ∨
        (d = 1 ∧ ![b0, b1, b2, b3, b4, b5, b6, b7] = ![0, 0, 0, 0, 0, 0, 1, 1]) ∨
        (d = 2 ∧ ![b0, b1, b2, b3, b4, b5, b6, b7] = ![0, 0, 0, 1, 1, 1, 1, 1]) ∨
        (d = 3 ∧ ![b0, b1, b2, b3, b4, b5, b6, b7] = ![0, 1, 1, 1, 1, 1, 1, 2]) ∨
        (d = 4 ∧ ![b0, b1, b2, b3, b4, b5, b6, b7] = ![1, 1, 1, 1, 1, 2, 2, 2]) ∨
        (d = 5 ∧ ![b0, b1, b2, b3, b4, b5, b6, b7] = ![1, 1, 2, 2, 2, 2, 2, 2]) ∨
        (d = 6 ∧ ![b0, b1, b2, b3, b4, b5, b6, b7] = ![2, 2, 2, 2, 2, 2, 2, 3]) := by
  have key : (3 * b0 - d) ^ 2 + (3 * b1 - d) ^ 2 + (3 * b2 - d) ^ 2 + (3 * b3 - d) ^ 2 + (3 * b4 - d) ^ 2 + (3 * b5 - d) ^ 2 + (3 * b6 - d) ^ 2 + (3 * b7 - d) ^ 2 = -d ^ 2 + 6 * d + 9 := by
    linear_combination (-9) * h1 + 6 * d * h2
  have hq : 0 ≤ -d ^ 2 + 6 * d + 9 := by rw [← key]; positivity
  obtain ⟨hd1, hd2⟩ := dbound d hq
  clear key hq
  interval_cases d
  · exact (casem1 _ _ _ _ _ _ _ _ h1 h2).elim
  · exact Or.inl ⟨rfl, case0 _ _ _ _ _ _ _ _ m h1 h2⟩
  · exact Or.inr (Or.inl ⟨rfl, case1 _ _ _ _ _ _ _ _ m h1 h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, case2 _ _ _ _ _ _ _ _ m h1 h2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, case3 _ _ _ _ _ _ _ _ m h1 h2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, case4 _ _ _ _ _ _ _ _ m h1 h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, case5 _ _ _ _ _ _ _ _ m h1 h2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, case6 _ _ _ _ _ _ _ _ m h1 h2⟩)))))
  · exact (case7 _ _ _ _ _ _ _ _ h1 h2).elim

theorem main_proof : ∀ (d : ℤ) (a : Fin 8 → ℤ),
    (d ^ 2 - ∑ i, a i ^ 2 = -1 ∧ 3 * d - ∑ i, a i = 1) ↔
      ∃ σ : Equiv.Perm (Fin 8),
        (d = 0 ∧ a ∘ σ = ![-1, 0, 0, 0, 0, 0, 0, 0]) ∨
        (d = 1 ∧ a ∘ σ = ![0, 0, 0, 0, 0, 0, 1, 1]) ∨
        (d = 2 ∧ a ∘ σ = ![0, 0, 0, 1, 1, 1, 1, 1]) ∨
        (d = 3 ∧ a ∘ σ = ![0, 1, 1, 1, 1, 1, 1, 2]) ∨
        (d = 4 ∧ a ∘ σ = ![1, 1, 1, 1, 1, 2, 2, 2]) ∨
        (d = 5 ∧ a ∘ σ = ![1, 1, 2, 2, 2, 2, 2, 2]) ∨
        (d = 6 ∧ a ∘ σ = ![2, 2, 2, 2, 2, 2, 2, 3]) := by
  intro d a
  have hs1 : ∀ σ : Equiv.Perm (Fin 8), ∑ i, a i = ∑ i, (a ∘ σ) i := fun σ =>
    (Equiv.sum_comp σ a).symm
  have hs2 : ∀ σ : Equiv.Perm (Fin 8), ∑ i, a i ^ 2 = ∑ i, (a ∘ σ) i ^ 2 := fun σ =>
    (Equiv.sum_comp σ (fun i => a i ^ 2)).symm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Tuple.sort a, ?_⟩
    have hmono : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
    rw [hs2 (Tuple.sort a)] at h1
    rw [hs1 (Tuple.sort a)] at h2
    have hv : a ∘ Tuple.sort a = ![(a ∘ Tuple.sort a) 0, (a ∘ Tuple.sort a) 1,
        (a ∘ Tuple.sort a) 2, (a ∘ Tuple.sort a) 3, (a ∘ Tuple.sort a) 4,
        (a ∘ Tuple.sort a) 5, (a ∘ Tuple.sort a) 6, (a ∘ Tuple.sort a) 7] := by
      funext i; fin_cases i <;> rfl
    rw [hv]
    simp only [Fin.sum_univ_eight] at h1 h2
    exact core d _ _ _ _ _ _ _ _
      ⟨hmono (by decide), hmono (by decide), hmono (by decide), hmono (by decide),
        hmono (by decide), hmono (by decide), hmono (by decide)⟩ h1 h2
  · rintro ⟨σ, h⟩
    rw [hs2 σ, hs1 σ]
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      · rw [h]; simp [Fin.sum_univ_eight]

end OMA.Proof_arxiv_1804_00679

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00679.main := OMA.Proof_arxiv_1804_00679.main_proof
