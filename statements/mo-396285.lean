import Mathlib.Tactic.Ring

-- Formalization of mo-396285: Infinitely many nonempty Seiberg-Witten moduli spaces
-- Formalizes the Chern-Weil energy identity and signature dichotomy on the concrete
-- unimodular intersection lattice Z^{b_+} x Z^{b_-}:
-- 1. Wu's characteristic (spin^c) equivalence: Q(c, v) = Q(v, v) (mod 2) iff all entries are odd.
-- 2. Generic finiteness box bound: uniform self-dual bound E_+(x) <= B together with
--    virtual-dimension lower bound 4 d(x, y) >= C bounds E_-(y), total L^2 energy E_+ + E_-,
--    and every coordinate |x_i| <= B, |y_j| <= B - C_Q (confining spin^c classes to a finite box).
-- 3. Sharp non-generic dichotomy (dropping d >= 0):
--    - If b_- = 0 (definite), E_+(x) <= B alone still forces a finite coordinate box.
--    - If b_- >= 1 (indefinite), every base characteristic class with E_+(x_0) <= B generates
--      an infinite family of pairwise distinct characteristic (spin^c) classes with constant E_+ <= B
--      and Q(x_0, y_k) -> -infinity (hence virtual dimension -> -infinity).
-- 4. Concrete Kahler ASD-twist family on X # 2 CP^2-bar (b_+ > 1, equal-area exceptional classes
--    E_1, E_2): twisting by 2k(E_1 - E_2) preserves characteristic parity and Kahler pairing omega . c
--    while shifting c^2 by 4k(c_0 . (E_1 - E_2)) - 8k^2 and virtual dimension by k(c_0 . (E_1 - E_2)) - 2k^2.

namespace OMA.S_mo_396285

/-- Sum of squares of the first n entries of an integer sequence: ∑_{i=0}^{n-1} v(i)². -/
def sumSq (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumSq v n + v n ^ 2

/-- Standard Euclidean dot product of the first n entries: ∑_{i=0}^{n-1} u(i) · v(i). -/
def dotN (u v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => dotN u v n + u n * v n

/-- Bilinear intersection pairing Q_X((x, y), (u, w)) = x · u - y · w on Z^{b_+} × Z^{b_-}. -/
def interPair (bp bm : ℕ) (x y u w : ℕ → ℤ) : ℤ :=
  dotN x u bp - dotN y w bm

/-- Chern-Weil self-intersection square c₁(s)² = E_+(x) - E_-(y) on Z^{b_+} × Z^{b_-}. -/
def interSq (bp bm : ℕ) (x y : ℕ → ℤ) : ℤ :=
  sumSq x bp - sumSq y bm

/-- Total harmonic L² energy E_+(x) + E_-(y) on Z^{b_+} × Z^{b_-}. -/
def totalEnergy (bp bm : ℕ) (x y : ℕ → ℤ) : ℤ :=
  sumSq x bp + sumSq y bm

/-- Four times the Seiberg-Witten virtual dimension 4 d(s) = c₁(s)² - (2χ + 3σ)
    for a simply connected 4-manifold with b₂⁺ = bp, b₂⁻ = bm (so 2χ + 3σ = 4 + 5 bp - bm). -/
def swVirtDim4 (bp bm : ℕ) (x y : ℕ → ℤ) : ℤ :=
  interSq bp bm x y - (4 + 5 * (bp : ℤ) - (bm : ℤ))

/-- Wu characteristic predicate: (x, y) is characteristic for Q_X on Z^{b_+} × Z^{b_-},
    i.e. Q_X((x, y), (u, w)) ≡ Q_X((u, w), (u, w)) (mod 2) for all (u, w). -/
def isCharacteristic (bp bm : ℕ) (x y : ℕ → ℤ) : Prop :=
  ∀ u w : ℕ → ℤ, 2 ∣ (interPair bp bm x y u w - interSq bp bm u w)

/-- Coordinatewise oddness on Z^{b_+} × Z^{b_-}. -/
def allOdd (bp bm : ℕ) (x y : ℕ → ℤ) : Prop :=
  (∀ i, i < bp → ∃ m : ℤ, x i = 2 * m + 1) ∧
  (∀ j, j < bm → ∃ m : ℤ, y j = 2 * m + 1)

/-- Shifted anti-self-dual vector y_k obtained by adding 2k to coordinate 0 of y₀. -/
def shiftASD0 (y₀ : ℕ → ℤ) (k : ℤ) : ℕ → ℤ :=
  fun j => if j = 0 then y₀ 0 + 2 * k else y₀ j

/-- Kahler ASD-twist on X # 2 CP²-bar (bm ≥ 2): adds 2k to coordinate 0 (E₁) and
    subtracts 2k from coordinate 1 (E₂), corresponding to c_k = c₀ + 2k(E₁ - E₂). -/
def kahlerTwistASD (y₀ : ℕ → ℤ) (k : ℤ) : ℕ → ℤ :=
  fun j => if j = 0 then y₀ 0 + 2 * k else if j = 1 then y₀ 1 - 2 * k else y₀ j

/-- Kahler pairing ω · (x, y) with equal area α on the two exceptional classes E₁, E₂
    (coordinates 0 and 1 of y) and arbitrary weights ω⁺ on x and ω⁻ on remaining y_j. -/
def kahlerPairingEqualArea (bp bm : ℕ) (ωp ωm : ℕ → ℤ) (α : ℤ) (x y : ℕ → ℤ) : ℤ :=
  dotN ωp x bp -
    (if 2 ≤ bm then α * y 0 + α * y 1 + (dotN ωm y bm - ωm 0 * y 0 - ωm 1 * y 1)
     else dotN ωm y bm)

/-- Main theorem for mo-396285 (Infinitely many nonempty Seiberg-Witten moduli spaces):
    1. Wu characteristic equivalence: on Z^{b_+} × Z^{b_-}, (x, y) is characteristic (spin^c)
       iff all coordinates x_i (i < b_+) and y_j (j < b_-) are odd.
    2. Generic finiteness box bound: for any uniform Weitzenbock self-dual bound E_+(x) ≤ B
       and any virtual-dimension lower bound swVirtDim4 bp bm x y ≥ D (e.g. D = 0 for generic
       (g, μ)), setting C = 4 + 5 bp - bm + D we have:
       - E_-(y) ≤ B - C and totalEnergy bp bm x y ≤ 2 B - C,
       - every coordinate satisfies x_i² ≤ B (i < bp) and y_j² ≤ B - C (j < bm),
         hence -B ≤ x_i ≤ B and -(B - C) ≤ y_j ≤ B - C.
    3. Sharp non-generic dichotomy (only E_+(x) ≤ B, without d ≥ 0):
       (a) Definite case (bm = 0): E_-(y) = 0 and E_+(x) ≤ B alone bounds every x_i² ≤ B.
       (b) Indefinite case (bm ≥ 1): for any characteristic (x₀, y₀) with E_+(x₀) ≤ B,
           the family (x₀, shiftASD0 y₀ k) (k ∈ ℤ) consists of pairwise distinct characteristic
           classes with constant E_+(x₀) ≤ B, exact Chern-Weil square
           interSq bp bm x₀ (shiftASD0 y₀ k) = interSq bp bm x₀ y₀ - 4 k y₀ 0 - 4 k²,
           and for every threshold T ∈ ℤ there exists k ∈ ℤ with swVirtDim4 < T.
    4. Concrete Kahler ASD-twist family on X # 2 CP²-bar (bp ≥ 2, bm ≥ 2):
       for any characteristic (x₀, y₀) and equal-area Kahler form (α on E₁, E₂), the twisted
       family (x₀, kahlerTwistASD y₀ k) (k ∈ ℤ) consists of pairwise distinct characteristic
       classes preserving the Kahler pairing (pure ASD twist), with exact Chern-Weil square
       interSq bp bm x₀ (kahlerTwistASD y₀ k) = interSq bp bm x₀ y₀ - 4 k (y₀ 0 - y₀ 1) - 8 k²
       and virtual dimension swVirtDim4 dropping below any threshold T ∈ ℤ. -/
theorem main :
    (∀ (bp bm : ℕ) (x y : ℕ → ℤ),
      isCharacteristic bp bm x y ↔ allOdd bp bm x y) ∧
    (∀ (bp bm : ℕ) (x y : ℕ → ℤ) (B D : ℤ),
      sumSq x bp ≤ B → D ≤ swVirtDim4 bp bm x y →
      let C : ℤ := 4 + 5 * (bp : ℤ) - (bm : ℤ) + D
      sumSq y bm ≤ B - C ∧
      totalEnergy bp bm x y ≤ 2 * B - C ∧
      (∀ i, i < bp → x i ^ 2 ≤ B ∧ -B ≤ x i ∧ x i ≤ B) ∧
      (∀ j, j < bm → y j ^ 2 ≤ B - C ∧ -(B - C) ≤ y j ∧ y j ≤ B - C)) ∧
    ((∀ (bp : ℕ) (x y : ℕ → ℤ) (B : ℤ),
      sumSq x bp ≤ B →
      sumSq y 0 = 0 ∧ (∀ i, i < bp → x i ^ 2 ≤ B ∧ -B ≤ x i ∧ x i ≤ B)) ∧
     (∀ (bp bm : ℕ), 1 ≤ bm →
      ∀ (x₀ y₀ : ℕ → ℤ) (B : ℤ),
        isCharacteristic bp bm x₀ y₀ → sumSq x₀ bp ≤ B →
        (∀ k : ℤ, isCharacteristic bp bm x₀ (shiftASD0 y₀ k)) ∧
        (∀ k₁ k₂ : ℤ, shiftASD0 y₀ k₁ = shiftASD0 y₀ k₂ → k₁ = k₂) ∧
        (∀ k : ℤ, interSq bp bm x₀ (shiftASD0 y₀ k) =
          interSq bp bm x₀ y₀ - 4 * k * y₀ 0 - 4 * k ^ 2) ∧
        (∀ T : ℤ, ∃ k : ℤ, swVirtDim4 bp bm x₀ (shiftASD0 y₀ k) < T))) ∧
    (∀ (bp bm : ℕ), 2 ≤ bp → 2 ≤ bm →
      ∀ (x₀ y₀ ωp ωm : ℕ → ℤ) (α : ℤ),
        isCharacteristic bp bm x₀ y₀ →
        (∀ k : ℤ, isCharacteristic bp bm x₀ (kahlerTwistASD y₀ k)) ∧
        (∀ k₁ k₂ : ℤ, kahlerTwistASD y₀ k₁ = kahlerTwistASD y₀ k₂ → k₁ = k₂) ∧
        (∀ k : ℤ, kahlerPairingEqualArea bp bm ωp ωm α x₀ (kahlerTwistASD y₀ k) =
          kahlerPairingEqualArea bp bm ωp ωm α x₀ y₀) ∧
        (∀ k : ℤ, interSq bp bm x₀ (kahlerTwistASD y₀ k) =
          interSq bp bm x₀ y₀ - 4 * k * (y₀ 0 - y₀ 1) - 8 * k ^ 2) ∧
        (∀ T : ℤ, ∃ k : ℤ, swVirtDim4 bp bm x₀ (kahlerTwistASD y₀ k) < T)) := by
  sorry

end OMA.S_mo_396285
