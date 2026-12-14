import Mathlib.Algebra.Order.Field.Rat

namespace OMA.S_mo_224521

/-!
# Explicit Moduli of Uniform Continuity in RCA_0 and Analytic Number Theory

Following Simpson's *Subsystems of Second Order Arithmetic* (§IV.2) and the question of
explicit computable moduli of uniform continuity for complex analytic functions in analytic
number theory, we formalize over the Gaussian rationals `Q[i]` (`QComplex`) and `Q`:
1. Exact RCA_0 moduli of uniform continuity (`HasUniformModulus`) and Lipschitz bounds
   (`IsLipschitzOn`), with primitive-recursive closure under Lipschitz bounds, sums,
   compositions, and bounded products.
2. Complex polynomials and truncated power series `evalPoly` on closed disks `closedDisk R`,
   with exact Lipschitz bound `polyLipBound B R N = sum_{n=0}^{N-1} n * B n * R^(n-1)`.
3. Uniform-limit modulus transfer theorem in RCA_0 (`unifLimitModulus`): any function
   uniformly approximated by a computable sequence with explicit convergence rate inherits
   an explicit computable modulus of uniform continuity.
4. Analytic number theory examples:
   - Complex exponential partial sums `expPartial N z = sum_{n=0}^{N-1} z^n / n!` satisfy
     the `N`-uniform Lipschitz bound `3` and modulus `k ↦ 3 * (k + 1)` on `closedDisk 1`.
   - General Dirichlet series / Riemann zeta partial sums `dirichletPartial a phi N s`
     with `|a_n| <= B` and `1 / n^2`-Lipschitz terms `phi n` satisfy the `N`-uniform
     Lipschitz bound `2 * B` and modulus `k ↦ 2 * B * (k + 1)` (via `sum_{n=1}^N 1/n^2 <= 2`),
     transferring directly to any uniform limit `L(s)` via `unifLimitModulus`.
5. Simpson's RCA_0 constructive boundedness and finite-grid supremum approximation theorem
   on `[0, 1]` (`approxSup`): any function with a modulus of uniform continuity is effectively
   approximated from above within `1 / (k + 1)` by its maximum on the `h(k) + 1` rational grid.
-/

/-- Gaussian rational number `re + im * i` in `Q[i]`. -/
structure QComplex where
  re : ℚ
  im : ℚ

/-- Zero in `Q[i]`. -/
def qcZero : QComplex := ⟨0, 0⟩

/-- Multiplicative identity `1` in `Q[i]`. -/
def qcOne : QComplex := ⟨1, 0⟩

/-- Embedding of `ℚ` into `Q[i]`. -/
def qcOfRat (q : ℚ) : QComplex := ⟨q, 0⟩

/-- Addition in `Q[i]`. -/
def qcAdd (z w : QComplex) : QComplex := ⟨z.re + w.re, z.im + w.im⟩

/-- Subtraction in `Q[i]`. -/
def qcSub (z w : QComplex) : QComplex := ⟨z.re - w.re, z.im - w.im⟩

/-- Multiplication in `Q[i]`. -/
def qcMul (z w : QComplex) : QComplex :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Natural-number power in `Q[i]`. -/
def qcPow (z : QComplex) : Nat → QComplex
  | 0 => qcOne
  | n + 1 => qcMul (qcPow z n) z

/-- Squared Euclidean modulus `|z|^2 = re(z)^2 + im(z)^2` in `ℚ`. -/
def qcNormSq (z : QComplex) : ℚ :=
  z.re * z.re + z.im * z.im

/-- Closed disk `|z| <= R` in `Q[i]`. -/
def closedDisk (R : ℚ) (z : QComplex) : Prop :=
  qcNormSq z ≤ R * R

/-- Explicit RCA_0 modulus of uniform continuity on a domain `D ⊆ Q[i]`:
    `|z - w| <= 1 / (h k + 1)` implies `|f z - f w| <= 1 / (k + 1)`. -/
def HasUniformModulus (D : QComplex → Prop) (f : QComplex → QComplex) (h : Nat → Nat) : Prop :=
  ∀ (k : Nat) (z w : QComplex), D z → D w →
    qcNormSq (qcSub z w) * (((h k + 1 : Nat) : ℚ) * ((h k + 1 : Nat) : ℚ)) ≤ 1 →
    qcNormSq (qcSub (f z) (f w)) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) ≤ 1

/-- Rational Lipschitz bound `|f z - f w| <= L * |z - w|` on `D ⊆ Q[i]`. -/
def IsLipschitzOn (D : QComplex → Prop) (f : QComplex → QComplex) (L : ℚ) : Prop :=
  0 ≤ L ∧ ∀ z w : QComplex, D z → D w →
    qcNormSq (qcSub (f z) (f w)) ≤ L * L * qcNormSq (qcSub z w)

/-- Explicit modulus derived from a natural-number Lipschitz constant `L`. -/
def lipModulus (L : Nat) (k : Nat) : Nat := L * (k + 1)

/-- Explicit modulus for the sum `f + g` of two uniformly continuous functions. -/
def sumModulus (hf hg : Nat → Nat) (k : Nat) : Nat :=
  max (hf (2 * k + 1)) (hg (2 * k + 1))

/-- Explicit modulus for the composition `g ∘ f`. -/
def compModulus (hf hg : Nat → Nat) (k : Nat) : Nat :=
  hf (hg k)

/-- Explicit modulus for the product `f * g` of functions bounded by `M`. -/
def mulModulus (M : Nat) (hf hg : Nat → Nat) (k : Nat) : Nat :=
  max (hf (2 * M * (k + 1))) (hg (2 * M * (k + 1)))

/-- Explicit modulus for a uniform limit with convergence rate `r` and term moduli `h`. -/
def unifLimitModulus (r : Nat → Nat) (h : Nat → Nat → Nat) (k : Nat) : Nat :=
  h (r k) (3 * k + 2)

/-- Truncated complex power series `sum_{n=0}^{N-1} a_n z^n`. -/
def evalPoly (a : Nat → QComplex) : Nat → QComplex → QComplex
  | 0, _ => qcZero
  | n + 1, z => qcAdd (evalPoly a n z) (qcMul (a n) (qcPow z n))

/-- Explicit Lipschitz majorant `sum_{n=0}^{N-1} n * B n * R^(n-1)` for `evalPoly`. -/
def polyLipBound (B : Nat → ℚ) (R : ℚ) : Nat → ℚ
  | 0 => 0
  | n + 1 => polyLipBound B R n + (n : ℚ) * B n * R ^ (n - 1)

/-- Factorial `n!` on `Nat`. -/
def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Truncated complex exponential series `sum_{n=0}^{N-1} z^n / n!`. -/
def expPartial (N : Nat) (z : QComplex) : QComplex :=
  evalPoly (fun n => qcOfRat (1 / (natFact n : ℚ))) N z

/-- Truncated Dirichlet series `sum_{n=1}^{N} a_n * phi_n(s)`. -/
def dirichletPartial (a : Nat → QComplex) (phi : Nat → QComplex → QComplex) :
    Nat → QComplex → QComplex
  | 0, _ => qcZero
  | n + 1, s => qcAdd (dirichletPartial a phi n s) (qcMul (a (n + 1)) (phi (n + 1) s))

/-- Explicit RCA_0 modulus of uniform continuity for `f : ℚ → ℚ` on `[0, 1]`. -/
def HasRealUniformModulus (f : ℚ → ℚ) (h : Nat → Nat) : Prop :=
  ∀ (k : Nat) (x y : ℚ), 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (x - y) * (x - y) * (((h k + 1 : Nat) : ℚ) * ((h k + 1 : Nat) : ℚ)) ≤ 1 →
    (f x - f y) * (f x - f y) * (((k + 1 : Nat) : ℚ) * ((k + 1 : Nat) : ℚ)) ≤ 1

/-- Maximum of `f` on the rational grid `{0/m, 1/m, ..., j/m}`. -/
def gridMax (f : ℚ → ℚ) (m : Nat) : Nat → ℚ
  | 0 => f 0
  | j + 1 => max (gridMax f m j) (f (((j + 1 : Nat) : ℚ) / ((m : Nat) : ℚ)))

/-- Effective grid approximation to `sup_{x ∈ [0, 1]} f(x)` at precision `1 / (k + 1)`. -/
def approxSup (f : ℚ → ℚ) (h : Nat → Nat) (k : Nat) : ℚ :=
  gridMax f (h k + 1) (h k + 1)

/-- Main theorem: RCA_0 closure algebra for moduli of uniform continuity, complex power series
    majorants, uniform-limit modulus transfer, explicit moduli for complex exponential and
    Dirichlet / Riemann zeta series, and effective grid supremum approximation on `[0, 1]`. -/
theorem main :
    ((∀ (D : QComplex → Prop) (f : QComplex → QComplex) (L : Nat),
        IsLipschitzOn D f (L : ℚ) → HasUniformModulus D f (lipModulus L)) ∧
     (∀ (D : QComplex → Prop) (f g : QComplex → QComplex) (hf hg : Nat → Nat),
        HasUniformModulus D f hf → HasUniformModulus D g hg →
        HasUniformModulus D (fun z => qcAdd (f z) (g z)) (sumModulus hf hg)) ∧
     (∀ (D1 D2 : QComplex → Prop) (f g : QComplex → QComplex) (hf hg : Nat → Nat),
        (∀ z, D1 z → D2 (f z)) →
        HasUniformModulus D1 f hf → HasUniformModulus D2 g hg →
        HasUniformModulus D1 (fun z => g (f z)) (compModulus hf hg)) ∧
     (∀ (D : QComplex → Prop) (f g : QComplex → QComplex) (M : Nat) (hf hg : Nat → Nat),
        (∀ z, D z → qcNormSq (f z) ≤ (M : ℚ) * (M : ℚ)) →
        (∀ z, D z → qcNormSq (g z) ≤ (M : ℚ) * (M : ℚ)) →
        HasUniformModulus D f hf → HasUniformModulus D g hg →
        HasUniformModulus D (fun z => qcMul (f z) (g z)) (mulModulus M hf hg))) ∧
    (∀ (a : Nat → QComplex) (B : Nat → ℚ) (R : ℚ) (N : Nat),
        0 ≤ R →
        (∀ n, n < N → 0 ≤ B n ∧ qcNormSq (a n) ≤ B n * B n) →
        IsLipschitzOn (closedDisk R) (evalPoly a N) (polyLipBound B R N)) ∧
    (∀ (D : QComplex → Prop) (f : QComplex → QComplex) (seq : Nat → QComplex → QComplex)
        (r : Nat → Nat) (h : Nat → Nat → Nat),
        (∀ k z, D z →
          qcNormSq (qcSub (f z) (seq (r k) z)) *
            (((3 * k + 3 : Nat) : ℚ) * ((3 * k + 3 : Nat) : ℚ)) ≤ 1) →
        (∀ n, HasUniformModulus D (seq n) (h n)) →
        HasUniformModulus D f (unifLimitModulus r h)) ∧
    ((∀ N : Nat,
        IsLipschitzOn (closedDisk 1) (expPartial N) 3 ∧
        HasUniformModulus (closedDisk 1) (expPartial N) (lipModulus 3)) ∧
     (∀ (D : QComplex → Prop) (a : Nat → QComplex) (phi : Nat → QComplex → QComplex)
        (B : Nat) (N : Nat),
        (∀ n, 1 ≤ n → n ≤ N → qcNormSq (a n) ≤ (B : ℚ) * (B : ℚ)) →
        (∀ n, 1 ≤ n → n ≤ N → IsLipschitzOn D (phi n) (1 / ((n : ℚ) * (n : ℚ)))) →
        IsLipschitzOn D (dirichletPartial a phi N) ((2 * B : Nat) : ℚ) ∧
        HasUniformModulus D (dirichletPartial a phi N) (lipModulus (2 * B)))) ∧
    (∀ (f : ℚ → ℚ) (h : Nat → Nat),
        HasRealUniformModulus f h →
        (∀ k : Nat, ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ f x = approxSup f h k) ∧
        (∀ (k : Nat) (x : ℚ), 0 ≤ x → x ≤ 1 →
          f x ≤ approxSup f h k + 1 / ((k + 1 : Nat) : ℚ))) := by
  sorry

end OMA.S_mo_224521
