import Mathlib.Algebra.Field.Defs

/-!
# Generalizing von Staudt's Synthetic Construction of the Complex Numbers (MO 224887)

Starting from the real projective plane, von Staudt constructed the complex
projective plane by adjoining two conjugate points for each elliptic (fixed-point-free)
projective involution on a real line, distinguishing the two conjugate points via
the "sense" (orientation/order) of the involution. Veblen and Young (Vol. I Prop. K₂,
Vol. II p. 9) suggest generalizing this to arbitrary Pappian projective spaces over
fields, and MO 224887 asks how this works over unordered (e.g. finite) fields and why
distinguishing the two conjugate points requires extra data.

We formalize the complete algebraic-projective theory over arbitrary fields `k`
(`char k ≠ 2`):
1. **Projective involutions and the elliptic/hyperbolic criterion**:
   A projective involution on `ℙ¹(k)` is given by a traceless `2 × 2` matrix
   `M = [[a, b], [c, -a]]` with `Δ = a² + b c = -det M ≠ 0`. It has a fixed
   ("double") point in `ℙ¹(k)` if and only if `Δ` is a square in `k`; hence
   elliptic involutions correspond precisely to non-squares `Δ` (which
   automatically forces `b ≠ 0` and `c ≠ 0`).
2. **Generalized von Staudt extension `K = k(√Δ)` without order/sense**:
   For every elliptic involution `(a, b, c)` over any field `k` (`2 ≠ 0`), the
   quadratic extension `K = k × k` with `quadMul Δ` is a field in which the
   involution acquires **exactly two** distinct conjugate fixed points
   `P₊ = ((a, 1), (c, 0))` and `P₋ = ((a, -1), (c, 0))`. Moreover, Galois
   conjugation `quadConj (u, v) = (u, -v)` is a field automorphism fixing `k`
   pointwise, commuting with the involution, and swapping `P₊ ↔ P₋` — explaining
   precisely why no purely projective-incidence property over `k` can distinguish
   `P₊` from `P₋` without choosing an algebraic orientation or an order.
3. **Unordered finite field witness (`𝔽₃`)**:
   There exists a field `k` of characteristic `3` with `3` elements (`{0, 1, -1}`),
   in which `-1` is a non-square (so `(0, -1, 1)` is elliptic and splits over
   `k(√(-1)) ≅ 𝔽₉`), yet `k` admits **no** additive strict order.
4. **Multi-involution obstruction (Veblen–Young Proposition K₂)**:
   Over any field where `2, 3, 6` are non-squares (concretely witnessed in `ℚ`
   via `p² ≠ 2 q², 3 q², 6 q²` in `ℤ`), splitting `(0, 2, 1)` via `k(√2)` still
   leaves `(0, 3, 1)` fixed-point-free, showing why iterated quadratic extensions
   are required to split arbitrary finite families of elliptic involutions.
-/

namespace OMA.S_mo_224887

/-- Projective equivalence in `ℙ¹(k)`: `(x₁, y₁) ~ (x₂, y₂)` iff `x₁ y₂ = x₂ y₁`. -/
def projEq1 {k : Type} [CommRing k] (p q : k × k) : Prop :=
  p.1 * q.2 = q.1 * p.2

/-- Action of a traceless `2 × 2` projective involution `M = [[a, b], [c, -a]]`
on homogeneous coordinates `(x, y)` of `ℙ¹(k)`. -/
def invAct {k : Type} [CommRing k] (a b c : k) (p : k × k) : k × k :=
  (a * p.1 + b * p.2, c * p.1 - a * p.2)

/-- Addition on the quadratic extension `k(√Δ) = k × k`. -/
def quadAdd {k : Type} [CommRing k] (p q : k × k) : k × k :=
  (p.1 + q.1, p.2 + q.2)

/-- Multiplication on `k(√Δ) = k × k`: `(u₁ + v₁√Δ)(u₂ + v₂√Δ)`. -/
def quadMul {k : Type} [CommRing k] (Δ : k) (p q : k × k) : k × k :=
  (p.1 * q.1 + Δ * (p.2 * q.2), p.1 * q.2 + p.2 * q.1)

/-- Galois conjugation `σ(u + v√Δ) = u - v√Δ` on `k(√Δ)`. -/
def quadConj {k : Type} [CommRing k] (p : k × k) : k × k :=
  (p.1, -p.2)

/-- Projective equivalence in `ℙ¹(k(√Δ))`. -/
def quadProjEq {k : Type} [CommRing k] (Δ : k) (P Q : (k × k) × (k × k)) : Prop :=
  quadMul Δ P.1 Q.2 = quadMul Δ Q.1 P.2

/-- Extension of the projective involution `M = [[a, b], [c, -a]]` to `ℙ¹(k(√Δ))`. -/
def quadInvAct {k : Type} [CommRing k] (Δ a b c : k) (P : (k × k) × (k × k)) :
    (k × k) × (k × k) :=
  (quadAdd (quadMul Δ (a, 0) P.1) (quadMul Δ (b, 0) P.2),
   quadAdd (quadMul Δ (c, 0) P.1) (quadMul Δ (-a, 0) P.2))

/-- Complete formalization of MO 224887 (*Generalizing von Staudt's synthetic
construction of the complex numbers*):
1. Involution law and exact elliptic/hyperbolic criterion over any field `k` (`2 ≠ 0`).
2. Quadratic field extension `K = k(√Δ)` splitting any elliptic involution into
   two distinct conjugate double points `P₊, P₋` swapped by Galois conjugation.
3. Unordered finite field `𝔽₃` witness: admits an elliptic involution split by
   `𝔽₉` despite admitting no compatible strict order.
4. Multi-involution obstruction (`2, 3, 6` non-squares, realized over `ℚ`):
   `k(√2)` splits `(0, 2, 1)` but still leaves `(0, 3, 1)` without double points. -/
theorem main :
    -- Part 1: Involution law and elliptic/hyperbolic criterion over any Field k (2 ≠ 0)
    ((∀ (k : Type) [Field k] (a b c : k), (2 : k) ≠ 0 → a * a + b * c ≠ 0 →
        (∀ p : k × k,
          invAct a b c (invAct a b c p) = ((a * a + b * c) * p.1, (a * a + b * c) * p.2) ∧
          projEq1 (invAct a b c (invAct a b c p)) p) ∧
        ((∃ p : k × k, (p.1 ≠ 0 ∨ p.2 ≠ 0) ∧ projEq1 (invAct a b c p) p) ↔
          ∃ s : k, s * s = a * a + b * c))) ∧
    -- Part 2: Generalized von Staudt quadratic extension K = k(√Δ) and Galois symmetry
    ((∀ (k : Type) [Field k] (a b c : k), (2 : k) ≠ 0 →
        (∀ s : k, s * s ≠ a * a + b * c) →
        let Δ : k := a * a + b * c
        let P₁ : (k × k) × (k × k) := ((a, 1), (c, 0))
        let P₂ : (k × k) × (k × k) := ((a, -1), (c, 0))
        -- (2a) Non-degeneracy of elliptic involution and field laws of K = k(√Δ)
        (b ≠ 0 ∧ c ≠ 0 ∧ Δ ≠ 0) ∧
        (∀ x y z : k × k, quadMul Δ (quadMul Δ x y) z = quadMul Δ x (quadMul Δ y z)) ∧
        (∀ x y : k × k, quadMul Δ x y = quadMul Δ y x) ∧
        (∀ x : k × k, quadMul Δ (1, 0) x = x) ∧
        (∀ x y z : k × k,
          quadMul Δ x (quadAdd y z) = quadAdd (quadMul Δ x y) (quadMul Δ x z)) ∧
        (∀ z : k × k, (z.1 ≠ 0 ∨ z.2 ≠ 0) → ∃ w : k × k, quadMul Δ z w = (1, 0)) ∧
        -- (2b) Exactly two distinct double points P₁, P₂ in ℙ¹(K)
        quadProjEq Δ (quadInvAct Δ a b c P₁) P₁ ∧
        quadProjEq Δ (quadInvAct Δ a b c P₂) P₂ ∧
        (¬ quadProjEq Δ P₁ P₂) ∧
        (∀ P : (k × k) × (k × k),
          ((P.1.1 ≠ 0 ∨ P.1.2 ≠ 0) ∨ (P.2.1 ≠ 0 ∨ P.2.2 ≠ 0)) →
          quadProjEq Δ (quadInvAct Δ a b c P) P →
          quadProjEq Δ P P₁ ∨ quadProjEq Δ P P₂) ∧
        -- (2c) Galois conjugation fixes k, preserves the involution, and swaps P₁ ↔ P₂
        (quadConj (1, (0 : k)) = (1, 0) ∧
          (∀ x y : k × k, quadConj (quadAdd x y) = quadAdd (quadConj x) (quadConj y)) ∧
          (∀ x y : k × k, quadConj (quadMul Δ x y) = quadMul Δ (quadConj x) (quadConj y)) ∧
          (∀ x : k, quadConj (x, 0) = (x, 0)) ∧
          (∀ P : (k × k) × (k × k),
            (quadConj (quadInvAct Δ a b c P).1, quadConj (quadInvAct Δ a b c P).2) =
              quadInvAct Δ a b c (quadConj P.1, quadConj P.2)) ∧
          (quadConj P₁.1, quadConj P₁.2) = P₂ ∧
          (quadConj P₂.1, quadConj P₂.2) = P₁))) ∧
    -- Part 3: Unordered finite field witness (𝔽₃)
    ((∃ (k : Type) (_ : Field k), (1 : k) + 1 + 1 = 0 ∧ ∀ x : k, x = 0 ∨ x = 1 ∨ x = -1) ∧
      (∀ (k : Type) [Field k], (1 : k) + 1 + 1 = 0 → (∀ x : k, x = 0 ∨ x = 1 ∨ x = -1) →
        (2 : k) ≠ 0 ∧ (∀ s : k, s * s ≠ -1) ∧
        ¬ ∃ lt : k → k → Prop,
          (∀ x, ¬ lt x x) ∧
          (∀ x y z, lt x y → lt y z → lt x z) ∧
          (∀ x y z, lt x y → lt (x + z) (y + z)) ∧
          (lt 0 1 ∨ lt 1 0))) ∧
    -- Part 4: Multi-involution obstruction (Veblen–Young Proposition K₂)
    ((∀ (k : Type) [Field k], (2 : k) ≠ 0 →
        (∀ s : k, s * s ≠ 2 ∧ s * s ≠ 3 ∧ s * s ≠ 6) →
        ∀ u v : k, quadMul 2 (u, v) (u, v) ≠ (3, 0)) ∧
      (∀ p q : Int, q ≠ 0 →
        p * p ≠ 2 * (q * q) ∧ p * p ≠ 3 * (q * q) ∧ p * p ≠ 6 * (q * q))) := by
  sorry

end OMA.S_mo_224887
