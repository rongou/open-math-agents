import Mathlib.Algebra.Ring.Defs

/-!
# Square-Zero Extensions Mod `p^n` (MO 455743)

A surjective homomorphism of commutative rings `f : R → A` with kernel `I` is an
ordinary square-zero extension when `I² = 0`, in which case split extensions and
deformations are classified linearly by derivations / the cotangent complex.
MO 455743 asks whether there is a classification of **square-zero-mod-`k`**
extensions (`I² ⊆ k R`, e.g. `k = p^n`) in discrete commutative algebra and how
this compares with the classical linear theory.

We formalize the complete discrete commutative-algebraic theory:
1. **General characterization of square-zero-mod-`k` extensions (`I² ⊆ k R`)**:
   - `I² ⊆ k R` holds if and only if `(f⁻¹(k A))² ⊆ k R` (equivalently, the
     reduction `R / k R → A / k A` is an ordinary square-zero extension).
   - The `R`-action on `I = ker f` descends to a well-defined `A`-action modulo `k R`.
   - Unlike `k = 0`, `I` need not consist of nilpotents: for every `k ≥ 2`, the
     canonical quotient `ℤ → ℤ / k ℤ` is square-zero-mod-`k` yet has no nonzero
     nilpotent elements in its kernel.
2. **Canonical split square-zero-mod-`k` extension `R_k(A) = A[x] / (x² - k x)`
   and exact section classification**:
   - Concretely realized on `A × A` with multiplication
     `(a, b) ·_k (c, d) = (a c, a d + b c + k b d)`, `R_k(A)` is a commutative
     ring whose first projection `π : R_k(A) → A` is surjective with
     `(ker π)² ⊆ k R_k(A)`.
   - Ring sections `a ↦ (a, d a)` of `π : R_k(A) → A` correspond **bijectively**
     to **`k`-deformed derivations** (`d 1 = 0`, `d (a + b) = d a + d b`, and
     `d (a b) = a d b + b d a + k d a d b`, the Joyal–Buium `δ`-ring /
     `k`-difference operator equation).
   - Every `k`-deformed derivation `d` induces a ring endomorphism
     `φ(a) = a + k d(a)` lifting `id_A` mod `k A`; conversely, when `A` is
     `k`-torsion-free, every endomorphism `φ` with `φ(a) - a = k b(a)` arises
     from a unique `k`-deformed derivation `b`.
3. **Linearity (`k = 0`) vs. Nonlinearity Obstruction (`k ≠ 0`)**:
   - For `k = 0`, `k`-deformed derivations form an `A`-module (closed under
     pointwise addition and `A`-scalar multiplication).
   - For every `k ≠ 0` (in particular every prime power `k = p^n`), there exists
     a commutative ring `A` and a `k`-deformed derivation `d : A → A` whose sum
     `d + d` is **not** a `k`-deformed derivation, showing why linear cotangent
     classification breaks down for `k ≠ 0`.
-/

namespace OMA.S_mo_455743

/-- Ring homomorphism predicate between commutative rings. -/
def IsRingHom {R A : Type} [CommRing R] [CommRing A] (f : R → A) : Prop :=
  f 1 = 1 ∧
  (∀ x y : R, f (x + y) = f x + f y) ∧
  (∀ x y : R, f (x * y) = f x * f y)

/-- A map `f : R → A` is square-zero-mod-`k` if `(ker f)² ⊆ k R`. -/
def IsSqZeroMod {R A : Type} [CommRing R] [CommRing A] (k : Int) (f : R → A) : Prop :=
  ∀ a b : R, f a = 0 → f b = 0 → ∃ r : R, a * b = (k : R) * r

/-- Addition on the canonical `k`-deformed split extension `R_k(A) = A[x]/(x² - k x)`. -/
def sqModAdd {A : Type} [CommRing A] (p q : A × A) : A × A :=
  (p.1 + q.1, p.2 + q.2)

/-- Multiplication on `R_k(A) = A[x]/(x² - k x)`:
`(a + b x)(c + d x) = a c + (a d + b c + k b d) x`. -/
def sqModMul {A : Type} [CommRing A] (k : Int) (p q : A × A) : A × A :=
  (p.1 * q.1, p.1 * q.2 + p.2 * q.1 + (k : A) * (p.2 * q.2))

/-- A `k`-deformed derivation (`k`-difference operator) on a commutative ring `A`:
`d 1 = 0`, additive, and `d (a b) = a d b + b d a + k d a d b`. -/
def IsKDeriv {A : Type} [CommRing A] (k : Int) (d : A → A) : Prop :=
  d 1 = 0 ∧
  (∀ a b : A, d (a + b) = d a + d b) ∧
  (∀ a b : A, d (a * b) = a * d b + b * d a + (k : A) * (d a * d b))

/-- Complete discrete commutative-algebraic theory of square-zero-mod-`k` extensions
(MO 455743):
1. Characterization via preimage `(f⁻¹(k A))² ⊆ k R`, well-definedness of the
   induced `A`-action on `ker f` modulo `k R`, and non-nilpotency of `ℤ → ℤ/kℤ`.
2. Commutative ring laws and square-zero-mod-`k` property of `R_k(A) = A[x]/(x² - k x)`,
   exact bijection between ring sections of `R_k(A) → A` and `k`-deformed
   derivations, and exact correspondence with ring endomorphisms congruent to
   `id_A` mod `k A` in the `k`-torsion-free case.
3. Closure under addition and `A`-scaling when `k = 0`, contrasted with explicit
   failure of additive closure for every `k ≠ 0`. -/
theorem main :
    -- Part 1: General characterization of square-zero-mod-k extensions
    ((∀ (R A : Type) [CommRing R] [CommRing A] (k : Int) (f : R → A),
        IsRingHom f → (∀ a : A, ∃ r : R, f r = a) →
        (IsSqZeroMod k f ↔
          ∀ a b : R, (∃ x : A, f a = (k : A) * x) → (∃ y : A, f b = (k : A) * y) →
            ∃ r : R, a * b = (k : R) * r)) ∧
      (∀ (R A : Type) [CommRing R] [CommRing A] (k : Int) (f : R → A),
        IsRingHom f → IsSqZeroMod k f →
        ∀ r₁ r₂ a : R, f r₁ = f r₂ → f a = 0 →
          ∃ r : R, r₁ * a - r₂ * a = (k : R) * r) ∧
      (∀ k : Int, 2 ≤ k →
        (∀ a b : Int, a % k = 0 → b % k = 0 → ∃ r : Int, a * b = k * r) ∧
        k % k = 0 ∧ k ≠ 0 ∧ (∀ a : Int, a % k = 0 → a * a = 0 → a = 0))) ∧
    -- Part 2: Canonical split extension R_k(A) = A[x]/(x² - k x) and classification
    ((∀ (A : Type) [CommRing A] (k : Int),
        (∀ p q r : A × A, sqModMul k (sqModMul k p q) r = sqModMul k p (sqModMul k q r)) ∧
        (∀ p q : A × A, sqModMul k p q = sqModMul k q p) ∧
        (∀ p : A × A, sqModMul k (1, 0) p = p) ∧
        (∀ p q r : A × A,
          sqModMul k p (sqModAdd q r) = sqModAdd (sqModMul k p q) (sqModMul k p r)) ∧
        (∀ p q : A × A, (sqModMul k p q).1 = p.1 * q.1) ∧
        (∀ p q : A × A, p.1 = 0 → q.1 = 0 →
          ∃ r : A × A, sqModMul k p q = sqModMul k ((k : A), 0) r)) ∧
      (∀ (A : Type) [CommRing A] (k : Int) (d : A → A),
        ((d 1 = 0 ∧
          (∀ a b : A, ((a + b, d (a + b)) : A × A) = sqModAdd (a, d a) (b, d b)) ∧
          (∀ a b : A, ((a * b, d (a * b)) : A × A) = sqModMul k (a, d a) (b, d b))) ↔
          IsKDeriv k d)) ∧
      (∀ (A : Type) [CommRing A] (k : Int) (d : A → A),
        IsKDeriv k d →
        IsRingHom (fun a : A => a + (k : A) * d a) ∧
        ∀ a : A, ∃ b : A, (a + (k : A) * d a) - a = (k : A) * b) ∧
      (∀ (A : Type) [CommRing A] (k : Int),
        (∀ x : A, (k : A) * x = 0 → x = 0) →
        ∀ (φ b : A → A), IsRingHom φ → (∀ a : A, φ a - a = (k : A) * b a) →
          IsKDeriv k b ∧
          ∀ d : A → A, (∀ a : A, φ a = a + (k : A) * d a) → d = b)) ∧
    -- Part 3: Linearity at k = 0 vs. nonlinearity obstruction for every k ≠ 0
    ((∀ (A : Type) [CommRing A] (d₁ d₂ : A → A) (c : A),
        IsKDeriv 0 d₁ → IsKDeriv 0 d₂ →
        IsKDeriv 0 (fun a => d₁ a + d₂ a) ∧ IsKDeriv 0 (fun a => c * d₁ a)) ∧
      (∀ k : Int, k ≠ 0 →
        ∃ (A : Type) (_ : CommRing A) (d : A → A),
          IsKDeriv k d ∧ ¬ IsKDeriv k (fun a => d a + d a))) := by
  sorry

end OMA.S_mo_455743
