import Mathlib.Tactic.Ring

-- Formalization of mo-454384:
-- How does the number of connected components of the Neron model change in a family of abelian varieties?
-- Formalizes:
-- 1. Kodaira-Neron uniform component-group bound max(-i, 4) on p-adic compacta v_p(j) >= i
--    for the Weierstrass elliptic family y^2 = x^3 + a x + b.
-- 2. Explicit unboundedness on the non-compact base S(Q_p) via a = -3, b = 2 + p^m (p >= 5 prime),
--    where -v_p(j(a, b)) = m for every m >= 1.
-- 3. Exact p-adic ultrametric local constancy of v_p(Delta) and v_p(j) on p-adic open balls
--    (and positivity of v_p(j) near a = 0), explaining boundedness on every compact subset.
-- 4. Higher-dimensional abelian varieties: Grothendieck-Raynaud monodromy determinant |Phi| = det(M)
--    for 2x2 symmetric positive-definite monodromy matrices (Hadamard bound, uniform compact bound B^2,
--    GL_2(Z) congruence invariance, and exact split vs coupled family contrast m^2 vs 2m - 1),
--    plus g-fold product scaling B^g.

namespace OMA.S_mo_454384

/-- Concrete primality predicate on ℕ (Euclid's lemma form). -/
def isPrime (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ a b : ℕ, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Reduced Weierstrass discriminant factor Δ₀(a, b) = 4a³ + 27b² of y² = x³ + ax + b. -/
def weierstrassDisc (a b : ℤ) : ℤ :=
  4 * a ^ 3 + 27 * b ^ 2

/-- Numerator of the j-invariant j(a, b) = 2⁸ · (3a)³ / (4a³ + 27b²) = 6912 a³ / Δ₀(a, b). -/
def jNum (a : ℤ) : ℤ :=
  6912 * a ^ 3

/-- Exact p-adic valuation predicate v_p(n) = v on ℤ: p^v ∣ n and ¬ (p^(v+1) ∣ n). -/
def hasPadicVal (p : ℕ) (n : ℤ) (v : ℕ) : Prop :=
  (p : ℤ) ^ v ∣ n ∧ ¬ (p : ℤ) ^ (v + 1) ∣ n

/-- Kodaira-Neron component group order bound on the compactum v_p(j) ≥ i:
    if v_p(j) = vN - vD ≥ i, then both the multiplicative order max(vD - vN, 1)
    and any non-multiplicative Kodaira-Neron order (≤ 4) are bounded by max(-i, 4). -/
def neronCompactBound (i : ℤ) : ℤ :=
  max (-i) 4

/-- Multiplicative-reduction component group order from v_p(j) = vN - vD:
    equals -v_p(j) = vD - vN when v_p(j) < 0, and 1 otherwise. -/
def multCompOrder (vN vD : ℕ) : ℤ :=
  max ((vD : ℤ) - (vN : ℤ)) 1

/-- Determinant of a 2×2 symmetric monodromy pairing matrix [[m11, m12], [m12, m22]],
    giving the exact order |Φ(A)| of the Neron component group of a semistable abelian surface. -/
def monodromyDet2 (m11 m12 m22 : ℤ) : ℤ :=
  m11 * m22 - m12 ^ 2

/-- Upper-left entry of the congruent monodromy matrix Uᵀ M U for U = [[u11, u12], [u21, u22]]. -/
def cong11 (m11 m12 m22 u11 u21 : ℤ) : ℤ :=
  m11 * u11 ^ 2 + 2 * m12 * u11 * u21 + m22 * u21 ^ 2

/-- Off-diagonal entry of the congruent monodromy matrix Uᵀ M U. -/
def cong12 (m11 m12 m22 u11 u12 u21 u22 : ℤ) : ℤ :=
  m11 * u11 * u12 + m12 * (u11 * u22 + u12 * u21) + m22 * u21 * u22

/-- Lower-right entry of the congruent monodromy matrix Uᵀ M U. -/
def cong22 (m11 m12 m22 u12 u22 : ℤ) : ℤ :=
  m11 * u12 ^ 2 + 2 * m12 * u12 * u22 + m22 * u22 ^ 2

/-- Product of the first g terms of a valuation sequence f : ℕ → ℕ,
    representing |Φ(E₁ × … × E_g)| = ∏_{k=0}^{g-1} f(k) for a product of g elliptic curves. -/
def prodNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | g + 1 => prodNat f g * f g

/-- Main theorem for mo-454384 (variation of Neron component group size in families):
    1. Uniform Kodaira-Neron bound on compacta v_p(j) ≥ i: whenever v_p(j) = vN - vD ≥ i,
       both multCompOrder vN vD and every non-multiplicative order c ≤ 4 are bounded by
       neronCompactBound i = max (-i) 4.
    2. Explicit unboundedness on S(Q_p): for every prime p ≥ 5 and every m ≥ 1, the
       concrete family (a, b) = (-3, 2 + p^m) satisfies weierstrassDisc (-3) (2 + p^m) ≠ 0,
       exact valuations v_p(Δ₀) = m and v_p(jNum) = 0, and hence multCompOrder 0 m = m
       (unbounded as m → ∞).
    3. Exact p-adic ultrametric local constancy on open balls:
       (a) Around any (a₀, b₀) with v_p(Δ₀(a₀, b₀)) = d and v_p(jNum(a₀)) = r, for every
           M ≥ max d r + 1 and all u, v ∈ ℤ, the perturbed point (a₀ + p^M u, b₀ + p^M v)
           has identical valuations v_p(Δ₀) = d and v_p(jNum) = r, hence constant multCompOrder.
       (b) Around (0, b₀) with v_p(Δ₀(0, b₀)) = d, for every M ≥ d + 1 and all u, v ∈ ℤ,
           v_p(Δ₀(p^M u, b₀ + p^M v)) = d while p^(3M) ∣ jNum(p^M u) with 3M > d.
    4. Higher-dimensional abelian varieties (Grothendieck-Raynaud monodromy pairing):
       (a) For any 2×2 symmetric positive-definite monodromy matrix M = [[m11, m12], [m12, m22]]
           (0 < m11 and 0 < det M), we have 0 < m22, 1 ≤ det M ≤ m11 * m22 (Hadamard bound,
           with equality iff m12 = 0), and if m11 ≤ B, m22 ≤ B then det M ≤ B².
       (b) GL_2(Z) congruence invariance: for any U with det(U) = ±1, det(Uᵀ M U) = det(M).
       (c) Split vs coupled family contrast: for every m ≥ 1, both [[m, 0], [0, m]] and
           [[m, m - 1], [m - 1, m]] are SPD with identical diagonal valuations m, yet have
           component group orders m² and 2m - 1 respectively (strictly distinct for m ≥ 2).
       (d) g-fold product scaling: for any g ≥ 1, B ≥ 1, and 1 ≤ f(k) ≤ B for k < g,
           1 ≤ prodNat f g ≤ B^g, with equality attained at the constant tuple f(k) = B. -/
theorem main :
    (∀ (i : ℤ) (vN vD : ℕ), i ≤ (vN : ℤ) - (vD : ℤ) →
      multCompOrder vN vD ≤ neronCompactBound i ∧
      (∀ c : ℤ, c ≤ 4 → c ≤ neronCompactBound i)) ∧
    (∀ (p : ℕ), isPrime p → 5 ≤ p → ∀ (m : ℕ), 1 ≤ m →
      weierstrassDisc (-3) (2 + (p : ℤ) ^ m) = 27 * (p : ℤ) ^ m * (4 + (p : ℤ) ^ m) ∧
      weierstrassDisc (-3) (2 + (p : ℤ) ^ m) ≠ 0 ∧
      hasPadicVal p (weierstrassDisc (-3) (2 + (p : ℤ) ^ m)) m ∧
      hasPadicVal p (jNum (-3)) 0 ∧
      multCompOrder 0 m = (m : ℤ)) ∧
    (∀ (p : ℕ) (a₀ b₀ u v : ℤ) (d r M : ℕ),
      (hasPadicVal p (weierstrassDisc a₀ b₀) d → hasPadicVal p (jNum a₀) r →
        d + 1 ≤ M → r + 1 ≤ M →
        hasPadicVal p (weierstrassDisc (a₀ + (p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
        hasPadicVal p (jNum (a₀ + (p : ℤ) ^ M * u)) r) ∧
      (hasPadicVal p (weierstrassDisc 0 b₀) d → d + 1 ≤ M →
        hasPadicVal p (weierstrassDisc ((p : ℤ) ^ M * u) (b₀ + (p : ℤ) ^ M * v)) d ∧
        (p : ℤ) ^ (3 * M) ∣ jNum ((p : ℤ) ^ M * u) ∧
        d < 3 * M)) ∧
    ((∀ (m11 m12 m22 : ℤ), 0 < m11 → 0 < monodromyDet2 m11 m12 m22 →
      0 < m22 ∧
      1 ≤ monodromyDet2 m11 m12 m22 ∧
      monodromyDet2 m11 m12 m22 ≤ m11 * m22 ∧
      (monodromyDet2 m11 m12 m22 = m11 * m22 ↔ m12 = 0) ∧
      (∀ B : ℤ, m11 ≤ B → m22 ≤ B → monodromyDet2 m11 m12 m22 ≤ B ^ 2)) ∧
     (∀ (m11 m12 m22 u11 u12 u21 u22 : ℤ),
      (u11 * u22 - u12 * u21 = 1 ∨ u11 * u22 - u12 * u21 = -1) →
      monodromyDet2 (cong11 m11 m12 m22 u11 u21)
        (cong12 m11 m12 m22 u11 u12 u21 u22)
        (cong22 m11 m12 m22 u12 u22) = monodromyDet2 m11 m12 m22) ∧
     (∀ m : ℤ, 1 ≤ m →
      monodromyDet2 m 0 m = m ^ 2 ∧
      monodromyDet2 m (m - 1) m = 2 * m - 1 ∧
      0 < monodromyDet2 m 0 m ∧
      0 < monodromyDet2 m (m - 1) m ∧
      (2 ≤ m → monodromyDet2 m (m - 1) m < monodromyDet2 m 0 m)) ∧
     (∀ (g B : ℕ) (f : ℕ → ℕ), 1 ≤ B →
      (∀ k, k < g → 1 ≤ f k ∧ f k ≤ B) →
      1 ≤ prodNat f g ∧ prodNat f g ≤ B ^ g ∧ prodNat (fun _ => B) g = B ^ g)) := by
  sorry

end OMA.S_mo_454384
