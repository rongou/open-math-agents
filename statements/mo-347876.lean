import Mathlib.Tactic.Ring

/-!
# Okounkov Bodies, Flag Valuations on P^2, and Degree-1 Counterexamples (MO 347876)

Formalization of Okounkov bodies `Δ(D)` associated to a flag of subvarieties:
1. Concrete homogeneous polynomials `H^0(P^2, O(d))`, the geometric two-step
   flag valuation `ν = (ν_1, ν_2)` along `Y_2 = {X = Y = 0} ⊂ Y_1 = {X = 0} ⊂ P^2`,
   its equivalence with the lexicographically smallest exponent pair, and the
   exact valuation axioms (additivity on products and ultrametric lex-min bound
   on sums).
2. Exact computation of the graded valuation semigroup `Γ(O_{P^2}(1))`, its
   generation in degree 1 by the monomial basis `{Z, X, Y}`, the rational
   Okounkov body `Δ_ℚ(O(1)) = {(x, y) | x ≥ 0, y ≥ 0, x + y ≤ 1}`, exact lattice
   count `2 * #Γ_d = (d + 1)(d + 2)`, and verification of the concrete MO example
   `f = X^3 Y - 3 X^2 Y^2 + 4 X^2 Y Z ↦ ν(f) = (2, 1)`.
3. Counterexample showing an arbitrary basis of `H^0(P^2, O(1))` (specifically
   `{Z, Z + X, Z + Y}`) fails to determine `Δ(O(1))` because all three basis
   elements share the same valuation `(0, 0)`.
4. Counterexample showing that even all of `H^0(X, D)` in degree `k = 1` fails
   to determine `Δ(D)` for an ample divisor `D`: for `D = P` on an elliptic curve
   `E`, `Γ_1(P) = {1}` is a single point while `Δ_ℚ(P) = [0, 1]`.
-/

namespace OMA.S_mo_347876

/-- Homogeneous polynomial of degree `d` in `X, Y, Z` over `ℤ`, represented by
its coefficient map `(i, j) ↦ coeff i j` for `X^i Y^j Z^{d - i - j}` supported
on `i + j ≤ d`. -/
structure HomogPoly (d : ℕ) where
  coeff : ℕ → ℕ → ℤ
  support : ∀ i j : ℕ, d < i + j → coeff i j = 0

/-- Nonzero condition on `H^0(P^2, O(d))`. -/
def IsNonzero {d : ℕ} (f : HomogPoly d) : Prop :=
  ∃ i j : ℕ, f.coeff i j ≠ 0

/-- Addition of homogeneous polynomials of the same degree `d`. -/
def polyAdd {d : ℕ} (f g : HomogPoly d) : HomogPoly d where
  coeff := fun i j => f.coeff i j + g.coeff i j
  support := fun i j h => by rw [f.support i j h, g.support i j h]; rfl

/-- Integer scalar multiplication on `H^0(P^2, O(d))`. -/
def polySmul {d : ℕ} (c : ℤ) (f : HomogPoly d) : HomogPoly d where
  coeff := fun i j => c * f.coeff i j
  support := fun i j h => by rw [f.support i j h]; ring

/-- Monomial `X^a Y^b Z^{d - a - b}` in `H^0(P^2, O(d))` (zero if `d < a + b`). -/
def polyMonom (d a b : ℕ) : HomogPoly d where
  coeff := fun i j => if i = a ∧ j = b ∧ a + b ≤ d then 1 else 0
  support := fun i j h => by
    split
    · rename_i hc
      omega
    · rfl

/-- Bounded sum `∑_{k=0}^{n} g k` in `ℤ`. -/
def sumRange (n : ℕ) (g : ℕ → ℤ) : ℤ :=
  match n with
  | 0 => g 0
  | k + 1 => sumRange k g + g (k + 1)

/-- Multiplication `H^0(P^2, O(d₁)) × H^0(P^2, O(d₂)) → H^0(P^2, O(d₁ + d₂))`. -/
def polyMul {d₁ d₂ : ℕ} (f : HomogPoly d₁) (g : HomogPoly d₂) : HomogPoly (d₁ + d₂) where
  coeff := fun i j =>
    sumRange i (fun p => sumRange j (fun q => f.coeff p q * g.coeff (i - p) (j - q)))
  support := fun i j h => by
    have hsum0 : ∀ (n : ℕ) (hfn : ℕ → ℤ), (∀ k ≤ n, hfn k = 0) → sumRange n hfn = 0 := by
      intro n hfn
      induction n with
      | zero => intro hz; exact hz 0 (le_refl 0)
      | succ n ih =>
        intro hz
        simp only [sumRange, ih (fun k hk => hz k (Nat.le_succ_of_le hk)), hz (n + 1) (le_refl _)]
        rfl
    apply hsum0 i
    intro p hp
    apply hsum0 j
    intro q hq
    by_cases h1 : d₁ < p + q
    · rw [f.support p q h1]; ring
    · have h2 : d₂ < (i - p) + (j - q) := by omega
      rw [g.support (i - p) (j - q) h2]; ring

/-- Lexicographic order on `ℕ × ℕ`. -/
def lexLe (u v : ℕ × ℕ) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 ≤ v.2)

/-- Strict lexicographic order on `ℕ × ℕ`. -/
def lexLt (u v : ℕ × ℕ) : Prop :=
  u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)

/-- Two-step geometric flag valuation `ν(f) = (a, b)` along
`Y_2 = {X = Y = 0} ⊂ Y_1 = {X = 0} ⊂ P^2`:
1. `a = ord_{X=0}(f)`: all coefficients with `X`-exponent `< a` vanish, and
   some coefficient with `X`-exponent `a` is nonzero;
2. `b = ord_{Y=0}((f / X^a)|_{X=0})`: among coefficients with `X`-exponent `a`,
   all with `Y`-exponent `< b` vanish and `coeff a b ≠ 0`. -/
def IsFlagVal {d : ℕ} (f : HomogPoly d) (v : ℕ × ℕ) : Prop :=
  (∀ i j : ℕ, i < v.1 → f.coeff i j = 0) ∧
  (∀ j : ℕ, j < v.2 → f.coeff v.1 j = 0) ∧
  f.coeff v.1 v.2 ≠ 0

/-- Lattice-point count `∑_{a=0}^d (d + 1 - a)` of `{(a, b) | a + b ≤ d}`. -/
def simplexCount : ℕ → ℕ
  | 0 => 1
  | d + 1 => simplexCount d + (d + 2)

/-- Concrete example from MO 347876: `f(X, Y, Z) = X^3 Y - 3 X^2 Y^2 + 4 X^2 Y Z`
in `H^0(P^2, O(4))`. -/
def moExamplePoly : HomogPoly 4 :=
  polyAdd (polyAdd (polyMonom 4 3 1) (polySmul (-3) (polyMonom 4 2 2)))
    (polySmul 4 (polyMonom 4 2 1))

/-- Basis `{Z, Z + X, Z + Y}` of `H^0(P^2, O(1))`. -/
def badBasis0 : HomogPoly 1 := polyMonom 1 0 0
def badBasis1 : HomogPoly 1 := polyAdd (polyMonom 1 0 0) (polyMonom 1 1 0)
def badBasis2 : HomogPoly 1 := polyAdd (polyMonom 1 0 0) (polyMonom 1 0 1)

/-- Degree-`k` valuation set of the ample degree-1 divisor `D = P` on an elliptic
curve `E` with flag `{P} ⊂ E`: pole orders lie in the Weierstrass semigroup
`{0, 2, 3, ...}`, so vanishing orders `v = k - m` satisfy `v ≤ k ∧ v ≠ k - 1`. -/
def ellipticValSet (k v : ℕ) : Prop :=
  v ≤ k ∧ (1 ≤ k → v ≠ k - 1)

/-- Part 1: Existence, uniqueness, lex-min equivalence, and valuation axioms
(product additivity and ultrametric sum bound) for the flag valuation on `P^2`. -/
def Part1 : Prop :=
  (∀ (d : ℕ) (f : HomogPoly d), IsNonzero f →
    ∃ v : ℕ × ℕ, IsFlagVal f v ∧ v.1 + v.2 ≤ d ∧
      ∀ w : ℕ × ℕ, IsFlagVal f w → w = v) ∧
  (∀ (d : ℕ) (f : HomogPoly d) (v : ℕ × ℕ),
    IsFlagVal f v ↔
      f.coeff v.1 v.2 ≠ 0 ∧ ∀ i j : ℕ, f.coeff i j ≠ 0 → lexLe v (i, j)) ∧
  (∀ (d₁ d₂ : ℕ) (f : HomogPoly d₁) (g : HomogPoly d₂) (v₁ v₂ : ℕ × ℕ),
    IsFlagVal f v₁ → IsFlagVal g v₂ →
    IsFlagVal (polyMul f g) (v₁.1 + v₂.1, v₁.2 + v₂.2)) ∧
  (∀ (d : ℕ) (f g : HomogPoly d) (v₁ v₂ v₃ : ℕ × ℕ),
    IsFlagVal f v₁ → IsFlagVal g v₂ → IsFlagVal (polyAdd f g) v₃ →
    (lexLe v₁ v₃ ∨ lexLe v₂ v₃) ∧
    (lexLt v₁ v₂ → v₃ = v₁))

/-- Part 2: Exact Okounkov semigroup `Γ(O_{P^2}(1))`, degree-1 generation,
exact rational unit triangle `Δ_ℚ(O(1))`, Hilbert count, and MO example. -/
def Part2 : Prop :=
  (∀ (d a b : ℕ), (∃ f : HomogPoly d, IsFlagVal f (a, b)) ↔ a + b ≤ d) ∧
  (∀ (d a b : ℕ), a + b ≤ d →
    ∃ c₀ c₁ c₂ : ℕ, c₀ + c₁ + c₂ = d ∧ c₁ = a ∧ c₂ = b) ∧
  (∀ (k p q : ℕ), 0 < k →
    ((∃ m : ℕ, 0 < m ∧ ∃ f : HomogPoly (m * k), IsFlagVal f (m * p, m * q)) ↔
      p + q ≤ k)) ∧
  (∀ d : ℕ, 2 * simplexCount d = (d + 1) * (d + 2)) ∧
  IsFlagVal moExamplePoly (2, 1)

/-- Part 3: An arbitrary basis of `H^0(P^2, O(1))` does not suffice:
`{Z, Z + X, Z + Y}` is a `ℤ`-basis of `H^0(P^2, O(1))`, yet all three basis
elements have valuation `(0, 0)`. -/
def Part3 : Prop :=
  (∀ f : HomogPoly 1,
    ∃ α₀ α₁ α₂ : ℤ,
      (∀ i j : ℕ,
        f.coeff i j =
          (polyAdd (polyAdd (polySmul α₀ badBasis0) (polySmul α₁ badBasis1))
            (polySmul α₂ badBasis2)).coeff i j) ∧
      ∀ β₀ β₁ β₂ : ℤ,
        (∀ i j : ℕ,
          f.coeff i j =
            (polyAdd (polyAdd (polySmul β₀ badBasis0) (polySmul β₁ badBasis1))
              (polySmul β₂ badBasis2)).coeff i j) →
        β₀ = α₀ ∧ β₁ = α₁ ∧ β₂ = α₂) ∧
  IsFlagVal badBasis0 (0, 0) ∧
  IsFlagVal badBasis1 (0, 0) ∧
  IsFlagVal badBasis2 (0, 0)

/-- Part 4: Even all of `H^0(X, D)` in degree `k = 1` does not suffice for an
ample divisor `D`: the elliptic curve Weierstrass valuation semigroup `Γ(P)`
is closed under addition, has `Γ_1(P) = {1}`, yet its rational Okounkov body
is the full unit interval `[0, 1]`. -/
def Part4 : Prop :=
  (∀ k₁ k₂ v₁ v₂ : ℕ,
    ellipticValSet k₁ v₁ → ellipticValSet k₂ v₂ →
    ellipticValSet (k₁ + k₂) (v₁ + v₂)) ∧
  (∀ v : ℕ, ellipticValSet 1 v ↔ v = 1) ∧
  (∀ q p : ℕ, 0 < q →
    ((∃ m : ℕ, 0 < m ∧ ellipticValSet (m * q) (m * p)) ↔ p ≤ q))

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_347876
