import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# BV Structure on Cyclic / Hochschild Cohomology (`mo-251944`)

For an associative algebra `A` over a commutative ring `k`, does the Hochschild/cyclic cohomology
of `A` carry a Batalin–Vilkovisky (BV) algebra structure without assuming `A` is Frobenius?

This file formalizes the complete answer from first principles:
1. **Obstruction for Non-Frobenius Associative Algebras**: For the 3-dimensional commutative
   associative algebra `A = k[x, y]/(x², xy, y²)` (`TruncPoly2 k`) over any nontrivial commutative
   ring `k`:
   - `TruncPoly2 k` is **not Frobenius** (no `k`-linear functional `λ : A → k` induces a
     nondegenerate pairing `(u, v) ↦ λ(u * v)`).
   - **No** additive BV operator `Δ : Der_k(A) → A` can generate the Gerstenhaber bracket
     `[D, z] = D(z)` on `(HH⁰(A), HH¹(A))` via `D(z) = Δ(z • D) - z * Δ(D)`.
2. **Positive Case for Symmetric Frobenius Algebras**: For the 2-dimensional dual numbers algebra
   `F = k[x]/(x²)` (`DualNum k`):
   - `DualNum k` **is symmetric Frobenius** via `λ(a, b) = b`.
   - On the canonical derivation module `{c • E | c : k}` (where `E(a, b) = (0, b)`), the
     `k`-linear operator `Δ(c • E) = (-c, 0)` satisfies the BV identity
     `D(z) = Δ(z • D) - z * Δ(D)` for all `z ∈ F`.
3. **Universal Mixed Complex `(b, B)` on Cyclic Cochains in All Degrees**: For **any** unital
   associative ring `A` (Frobenius or not) and any commutative ring `k`, the cochain spaces
   `Cochain k A n := (Fin (n + 1) → A) → k` carry the Hochschild coboundary `b`, the acyclic bar
   coboundary `b'`, the cyclic operator `λ`, the norm `N`, the extra degeneracy `s`, and Connes'
   cyclic coboundary `B = N ∘ s ∘ (1 - λ)` satisfying for **every** `n : ℕ` and `f`:
   - `b' (s f) + s (b' f) = f` (contracting homotopy for `b'`),
   - `(1 - λ) ∘ N = 0` and `N ∘ (1 - λ) = 0`,
   - `(1 - λ) ∘ b = b' ∘ (1 - λ)` and `b ∘ N = N ∘ b'`,
   - `b (b f) = 0`, `B (B f) = 0`, and `b (B f) + B (b f) = 0` (mixed complex).
-/

namespace OMA.S_mo_251944

section TruncPoly2Model

/-- The 3-dimensional commutative algebra `k[x, y]/(x², xy, y²)` represented as triples `(c₀, c₁, c₂)`. -/
structure TruncPoly2 (k : Type*) where
  /-- Constant term. -/
  c0 : k
  /-- Coefficient of `x`. -/
  c1 : k
  /-- Coefficient of `y`. -/
  c2 : k

variable {k : Type*} [CommRing k]

/-- Addition on `TruncPoly2 k`. -/
def TruncPoly2.add (u v : TruncPoly2 k) : TruncPoly2 k :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2⟩

/-- Negation on `TruncPoly2 k`. -/
def TruncPoly2.neg (u : TruncPoly2 k) : TruncPoly2 k :=
  ⟨-u.c0, -u.c1, -u.c2⟩

/-- Multiplication on `k[x, y]/(x², xy, y²)`: `(a₀ + a₁x + a₂y)(b₀ + b₁x + b₂y) = a₀b₀ + (a₀b₁ + a₁b₀)x + (a₀b₂ + a₂b₀)y`. -/
def TruncPoly2.mul (u v : TruncPoly2 k) : TruncPoly2 k :=
  ⟨u.c0 * v.c0, u.c0 * v.c1 + u.c1 * v.c0, u.c0 * v.c2 + u.c2 * v.c0⟩

/-- Scalar multiplication on `TruncPoly2 k`. -/
def TruncPoly2.smul (r : k) (u : TruncPoly2 k) : TruncPoly2 k :=
  ⟨r * u.c0, r * u.c1, r * u.c2⟩

/-- Zero element of `TruncPoly2 k`. -/
def TruncPoly2.zero : TruncPoly2 k := ⟨0, 0, 0⟩

/-- A `k`-derivation of `TruncPoly2 k` (`HH¹(A)` since `A` is commutative). -/
structure DerTruncPoly2 (k : Type*) [CommRing k] where
  /-- Underlying function `A → A`. -/
  toFun : TruncPoly2 k → TruncPoly2 k
  /-- Additivity. -/
  map_add : ∀ u v : TruncPoly2 k, toFun (u.add v) = (toFun u).add (toFun v)
  /-- `k`-linearity. -/
  map_smul : ∀ (r : k) (u : TruncPoly2 k), toFun (TruncPoly2.smul r u) = TruncPoly2.smul r (toFun u)
  /-- Leibniz rule. -/
  leibniz : ∀ u v : TruncPoly2 k, toFun (u.mul v) = (u.mul (toFun v)).add ((toFun u).mul v)

/-- Pointwise sum of two `k`-derivations of `TruncPoly2 k`. -/
def DerTruncPoly2.add (D₁ D₂ : DerTruncPoly2 k) : DerTruncPoly2 k where
  toFun w := (D₁.toFun w).add (D₂.toFun w)
  map_add u v := by
    rw [D₁.map_add, D₂.map_add]
    unfold TruncPoly2.add
    dsimp only
    congr 1 <;> ac_rfl
  map_smul r u := by
    rw [D₁.map_smul, D₂.map_smul]
    unfold TruncPoly2.add TruncPoly2.smul
    simp only [mul_add]
  leibniz u v := by
    rw [D₁.leibniz, D₂.leibniz]
    unfold TruncPoly2.add TruncPoly2.mul
    simp only [mul_add, add_mul]
    congr 1 <;> ac_rfl

/-- The `A`-module action `(z • D)(w) = z * D(w)` of `HH⁰(A) = A` on `HH¹(A) = Der_k(A)`. -/
def DerTruncPoly2.act (z : TruncPoly2 k) (D : DerTruncPoly2 k) : DerTruncPoly2 k where
  toFun w := z.mul (D.toFun w)
  map_add u v := by
    rw [D.map_add]
    unfold TruncPoly2.mul TruncPoly2.add
    simp only [mul_add]
    congr 1 <;> ac_rfl
  map_smul r u := by
    rw [D.map_smul]
    unfold TruncPoly2.mul TruncPoly2.smul
    simp only [mul_add]
    congr 1
    · rw [mul_left_comm]
    · rw [mul_left_comm z.c0, mul_left_comm z.c1]
    · rw [mul_left_comm z.c0, mul_left_comm z.c2]
  leibniz u v := by
    rw [D.leibniz]
    unfold TruncPoly2.mul TruncPoly2.add
    simp only [mul_add, add_mul, mul_assoc]
    congr 1
    · rw [mul_left_comm z.c0 u.c0]
    · simp only [mul_left_comm z.c0 u.c0, mul_left_comm z.c0 u.c1,
        mul_left_comm z.c1 u.c0]
      ac_rfl
    · simp only [mul_left_comm z.c0 u.c0, mul_left_comm z.c0 u.c2,
        mul_left_comm z.c2 u.c0]
      ac_rfl

/-- A `k`-linear functional `λ : TruncPoly2 k → k`. -/
structure LinearFormTruncPoly2 (k : Type*) [CommRing k] where
  /-- Underlying function. -/
  toFun : TruncPoly2 k → k
  /-- Additivity. -/
  map_add : ∀ u v : TruncPoly2 k, toFun (u.add v) = toFun u + toFun v
  /-- `k`-linearity. -/
  map_smul : ∀ (r : k) (u : TruncPoly2 k), toFun (TruncPoly2.smul r u) = r * toFun u

end TruncPoly2Model

section DualNumModel

/-- The 2-dimensional symmetric Frobenius algebra `k[x]/(x²)` represented as pairs `(c₀, c₁)`. -/
structure DualNum (k : Type*) where
  /-- Constant term. -/
  c0 : k
  /-- Coefficient of `x`. -/
  c1 : k

variable {k : Type*} [CommRing k]

/-- Multiplication on `k[x]/(x²)`. -/
def DualNum.mul (u v : DualNum k) : DualNum k :=
  ⟨u.c0 * v.c0, u.c0 * v.c1 + u.c1 * v.c0⟩

/-- Addition on `k[x]/(x²)`. -/
def DualNum.add (u v : DualNum k) : DualNum k :=
  ⟨u.c0 + v.c0, u.c1 + v.c1⟩

/-- Negation on `k[x]/(x²)`. -/
def DualNum.neg (u : DualNum k) : DualNum k :=
  ⟨-u.c0, -u.c1⟩

/-- The Frobenius trace `λ(a + b x) = b` on `k[x]/(x²)`. -/
def DualNum.trace (u : DualNum k) : k := u.c1

/-- The Euler derivation `c • (x ∂_x)` on `k[x]/(x²)`, sending `(a, b) ↦ (0, c * b)`. -/
def DualNum.eulerDer (c : k) (u : DualNum k) : DualNum k :=
  ⟨0, c * u.c1⟩

end DualNumModel

section CyclicMixedComplex

variable {k A : Type*} [CommRing k] [Ring A]

/-- Cochain space `C^n(A, A^*) = ((Fin (n + 1) → A) → k)` computing Hochschild & cyclic cohomology. -/
abbrev Cochain (k A : Type*) (n : ℕ) := (Fin (n + 1) → A) → k

/-- Face map `∂_i : A^{n+2} → A^{n+1}` multiplying positions `i` and `i+1` (for `i ≤ n`),
    or wrapping `a_{n+1} * a_0` (for `i = n+1`). -/
def faceTuple {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 2) → A) : Fin (n + 1) → A :=
  fun m =>
    if h : i.1 ≤ n then
      if m.1 < i.1 then a ⟨m.1, by omega⟩
      else if m.1 = i.1 then a ⟨i.1, by omega⟩ * a ⟨i.1 + 1, by omega⟩
      else a ⟨m.1 + 1, by omega⟩
    else
      if m.1 = 0 then a ⟨n + 1, by omega⟩ * a ⟨0, by omega⟩
      else a ⟨m.1, by omega⟩

/-- Cyclic shift `t_n(a_0, …, a_n) = (a_n, a_0, …, a_{n-1})`. -/
def cycTuple {n : ℕ} (a : Fin (n + 1) → A) : Fin (n + 1) → A :=
  fun m => if m.1 = 0 then a ⟨n, by omega⟩ else a ⟨m.1 - 1, by omega⟩

/-- Sign `(-1 : k) ^ m`. -/
def signPow (k : Type*) [CommRing k] (m : ℕ) : k := (-1 : k) ^ m

/-- Acyclic bar coboundary `b' : C^n → C^{n+1}`. -/
def barCoboundary {n : ℕ} (f : Cochain k A n) : Cochain k A (n + 1) :=
  fun a => ∑ i : Fin (n + 1), signPow k i.1 * f (faceTuple ⟨i.1, by omega⟩ a)

/-- Hochschild coboundary `b : C^n → C^{n+1}`. -/
def hochCoboundary {n : ℕ} (f : Cochain k A n) : Cochain k A (n + 1) :=
  fun a => ∑ i : Fin (n + 2), signPow k i.1 * f (faceTuple i a)

/-- Cyclic operator `(λ f)(a) = (-1)^n f(t_n a)` on `C^n`. -/
def cycOp {n : ℕ} (f : Cochain k A n) : Cochain k A n :=
  fun a => signPow k n * f (cycTuple a)

/-- Iterated cyclic operator `λ^r` on `C^n`. -/
def cycOpPow {n : ℕ} : ℕ → Cochain k A n → Cochain k A n
  | 0, f => f
  | r + 1, f => cycOp (cycOpPow r f)

/-- Cyclic norm operator `N = ∑_{r=0}^n λ^r` on `C^n`. -/
def normOp {n : ℕ} (f : Cochain k A n) : Cochain k A n :=
  fun a => ∑ r : Fin (n + 1), cycOpPow r.1 f a

/-- Extra degeneracy `s : C^{n+1} → C^n`, `(s f)(a_0, …, a_n) = f(1, a_0, …, a_n)`. -/
def extraDeg {n : ℕ} (f : Cochain k A (n + 1)) : Cochain k A n :=
  fun a => f (Fin.cons 1 a)

/-- Connes' cyclic coboundary `B = N ∘ s ∘ (1 - λ) : C^{n+1} → C^n`. -/
def connesB {n : ℕ} (f : Cochain k A (n + 1)) : Cochain k A n :=
  normOp (extraDeg (fun a => f a - cycOp f a))

end CyclicMixedComplex

/--
**Main Theorem (`mo-251944`)**:
1. **Non-Frobenius Obstruction (`A = k[x, y]/(x², xy, y²)`)**: Over any nontrivial commutative
   ring `k`:
   - `TruncPoly2 k` is not Frobenius: every `k`-linear functional `λ` has a nonzero kernel element
     `v ≠ 0` orthogonal to all of `A`.
   - No additive BV operator `Δ : DerTruncPoly2 k → TruncPoly2 k` can satisfy the BV bracket
     identity `D(z) = Δ(z • D) - z * Δ(D)` for all `z` and `D`.
2. **Symmetric Frobenius Positive Case (`F = k[x]/(x²)`)**: Over any commutative ring `k`:
   - `DualNum.trace` is a symmetric nondegenerate Frobenius form (`trace(u * v) = trace(v * u)`,
     and `(∀ w, trace(v * w) = 0) → v = 0`).
   - `Δ(c) = ⟨-c, 0⟩` satisfies the BV identity `eulerDer c z = Δ(z.c0 * c) - z * Δ(c)` for all
     `c : k` and `z : DualNum k` (matching `(z • (c • E)) = (z.c0 * c) • E`).
3. **Universal Cyclic Mixed Complex `(b, B)`**: For any commutative ring `k`, any unital
   associative ring `A`, any `n : ℕ`, and any cochain `f`:
   - `b' (s f) + s (b' f) = f` (extra degeneracy contracting homotopy),
   - `(1 - λ) (N f) = 0` and `N ((1 - λ) f) = 0`,
   - `(1 - λ) (b f) = b' ((1 - λ) f)` and `b (N f) = N (b' f)`,
   - `b (b f) = 0`, `B (B f) = 0`, and `b (B f) + B (b f) = 0`.
-/
theorem main :
    (∀ (k : Type*) [CommRing k] [Nontrivial k],
      (∀ lam : LinearFormTruncPoly2 k,
        ∃ v : TruncPoly2 k, v ≠ TruncPoly2.zero ∧ ∀ w : TruncPoly2 k, lam.toFun (v.mul w) = 0) ∧
      ¬ ∃ Delta : DerTruncPoly2 k → TruncPoly2 k,
          (∀ D₁ D₂, Delta (D₁.add D₂) = (Delta D₁).add (Delta D₂)) ∧
          (∀ (z : TruncPoly2 k) (D : DerTruncPoly2 k),
            D.toFun z = (Delta (DerTruncPoly2.act z D)).add (z.mul (Delta D)).neg)) ∧
    (∀ (k : Type*) [CommRing k],
      (∀ u v : DualNum k, (u.mul v).trace = (v.mul u).trace) ∧
      (∀ v : DualNum k, (∀ w : DualNum k, (v.mul w).trace = 0) → v = ⟨0, 0⟩) ∧
      (∀ (c : k) (z : DualNum k),
        DualNum.eulerDer c z =
          (DualNum.mk (-(z.c0 * c)) 0).add (z.mul ⟨-c, 0⟩).neg)) ∧
    (∀ (k A : Type*) [CommRing k] [Ring A] (n : ℕ),
      (∀ (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A),
        barCoboundary (extraDeg f) a + extraDeg (barCoboundary f) a = f a) ∧
      (∀ (f : Cochain k A n) (a : Fin (n + 1) → A),
        normOp f a - cycOp (normOp f) a = 0 ∧
        normOp (fun x => f x - cycOp f x) a = 0) ∧
      (∀ (f : Cochain k A n) (a : Fin (n + 2) → A),
        hochCoboundary f a - cycOp (hochCoboundary f) a =
          barCoboundary (fun x => f x - cycOp f x) a ∧
        hochCoboundary (normOp f) a = normOp (barCoboundary f) a) ∧
      (∀ (f : Cochain k A n) (a : Fin (n + 3) → A),
        hochCoboundary (hochCoboundary f) a = 0) ∧
      (∀ (f : Cochain k A (n + 2)) (a : Fin (n + 1) → A),
        connesB (connesB f) a = 0) ∧
      (∀ (f : Cochain k A (n + 1)) (a : Fin (n + 2) → A),
        hochCoboundary (connesB f) a + connesB (hochCoboundary f) a = 0)) := by
  sorry

end OMA.S_mo_251944
