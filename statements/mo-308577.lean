import Mathlib.Logic.Basic

/-!
# Positive and Non-Negative Sectional Curvature of Semi-Riemannian Metrics (mo-308577)

Source: https://mathoverflow.net/questions/308577/positive-and-non-negative-sectional-curvature-of-semi-riemannian-metrics

In semi-Riemannian geometry of indefinite signature (p, q) with p >= 1, q >= 1, and
dimension n = p + q >= 3, sectional curvature is defined on all nondegenerate 2-planes
(those whose Gram determinant Q(x, y) = g(x, x) g(y, y) - g(x, y)^2 is nonzero).
Unlike Riemannian geometry, Kulkarni's theorem (1979) shows that any one-sided bound
on sectional curvature (in particular K >= 0 or K > 0) forces the algebraic curvature
tensor to have constant sectional curvature.

We formalize this completely over any ordered field k (with explicit realization on Rat):
1. Kulkarni's lower-bound rigidity: K >= C on all nondegenerate 2-planes implies
   constant sectional curvature c >= C.
2. Kulkarni's upper-bound rigidity: K <= C on all nondegenerate 2-planes implies
   constant sectional curvature c <= C.
3. Specialization to non-negative (K >= 0) and positive (K > 0) sectional curvature:
   both force constant sectional curvature (c >= 0, resp. c > 0).
4. Causal sign-split and unboundedness on Lorentzian 3-space (p = 2, q = 1, modeling
   S^2 x R_1): an explicit non-constant algebraic curvature tensor with K >= 0 on all
   definite planes (Q > 0) and K <= 0 on all indefinite planes (Q < 0), whose sectional
   curvature is unbounded both above and below on nondegenerate planes.
5. Sharp Riemannian contrast (p = 3, q = 0, modeling S^2 x R): an explicit non-constant
   algebraic curvature tensor with 0 <= K <= 1 on all nondegenerate 2-planes, together
   with non-vacuity of the ordered field structure on Rat.
-/

namespace OMA.S_mo_308577

/-- A linearly ordered field structure on a carrier type `k`. -/
structure OrderedField (k : Type) where
  zero : k
  one : k
  add : k → k → k
  neg : k → k
  mul : k → k → k
  inv : k → k
  le : k → k → Prop
  lt : k → k → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

/-- Recursive finite sum of elements indexed by `Fin n`. -/
def finSum {k : Type} (F : OrderedField k) : {n : Nat} → (Fin n → k) → k
  | 0, _ => F.zero
  | n + 1, f => F.add (finSum F (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Coordinatewise addition in `Fin n → k`. -/
def vecAdd {k : Type} (F : OrderedField k) {n : Nat} (x y : Fin n → k) : Fin n → k :=
  fun i => F.add (x i) (y i)

/-- Coordinatewise scalar multiplication in `Fin n → k`. -/
def vecSmul {k : Type} (F : OrderedField k) {n : Nat} (c : k) (x : Fin n → k) : Fin n → k :=
  fun i => F.mul c (x i)

/-- Diagonal metric sign (+1 for the first `p` coordinates, -1 for the remaining `q`). -/
def sigSign {k : Type} (F : OrderedField k) (p q : Nat) (i : Fin (p + q)) : k :=
  if i.val < p then F.one else F.neg F.one

/-- Standard semi-Riemannian inner product of signature `(p, q)` on `k^(p + q)`. -/
def semiInner {k : Type} (F : OrderedField k) (p q : Nat) (x y : Fin (p + q) → k) : k :=
  finSum F (fun i => F.mul (sigSign F p q i) (F.mul (x i) (y i)))

/-- Gram determinant `Q(x, y) = g(x, x) g(y, y) - g(x, y)^2` of a pair of vectors. -/
def gramDet {k : Type} (F : OrderedField k) (p q : Nat) (x y : Fin (p + q) → k) : k :=
  F.add (F.mul (semiInner F p q x x) (semiInner F p q y y))
        (F.neg (F.mul (semiInner F p q x y) (semiInner F p q x y)))

/-- An algebraic curvature tensor on `k^n`: multilinear in the first slot,
skew-symmetric in the first pair, pair-symmetric, and satisfying the first Bianchi identity. -/
structure AlgCurvTensor {k : Type} (F : OrderedField k) (n : Nat) where
  R : (Fin n → k) → (Fin n → k) → (Fin n → k) → (Fin n → k) → k
  add_left : ∀ x₁ x₂ y z w, R (vecAdd F x₁ x₂) y z w = F.add (R x₁ y z w) (R x₂ y z w)
  smul_left : ∀ c x y z w, R (vecSmul F c x) y z w = F.mul c (R x y z w)
  skew_left : ∀ x y z w, R x y z w = F.neg (R y x z w)
  pair_symm : ∀ x y z w, R x y z w = R z w x y
  bianchi : ∀ x y z w, F.add (F.add (R x y z w) (R y z x w)) (R z x y w) = F.zero

/-- Sectional curvature `K(x, y) = R(x, y, x, y) / Q(x, y)` on a 2-plane spanned by `(x, y)`. -/
def secCurv {k : Type} (F : OrderedField k) {p q : Nat}
    (T : AlgCurvTensor F (p + q)) (x y : Fin (p + q) → k) : k :=
  F.mul (T.R x y x y) (F.inv (gramDet F p q x y))

/-- The canonical curvature tensor of constant sectional curvature `c` in signature `(p, q)`. -/
def constCurvTensor {k : Type} (F : OrderedField k) (p q : Nat) (c : k)
    (x y z w : Fin (p + q) → k) : k :=
  F.mul c (F.add (F.mul (semiInner F p q x z) (semiInner F p q y w))
                 (F.neg (F.mul (semiInner F p q x w) (semiInner F p q y z))))

/-- Predicate asserting that `T` has constant sectional curvature `c` in signature `(p, q)`. -/
def HasConstSecCurv {k : Type} (F : OrderedField k) (p q : Nat)
    (T : AlgCurvTensor F (p + q)) (c : k) : Prop :=
  ∀ x y z w, T.R x y z w = constCurvTensor F p q c x y z w

/-- Main theorem for mo-308577: Kulkarni's rigidity for bounded, non-negative, and positive
sectional curvature in indefinite signature `(p, q)` (`p ≥ 1, q ≥ 1, p + q ≥ 3`), together
with the Lorentzian sign-split/unboundedness example and the sharp Riemannian contrast. -/
theorem main :
    (∀ (k : Type) (F : OrderedField k) (p q : Nat),
      p ≥ 1 → q ≥ 1 → p + q ≥ 3 →
      ∀ (T : AlgCurvTensor F (p + q)) (C : k),
        (∀ x y, gramDet F p q x y ≠ F.zero → F.le C (secCurv F T x y)) →
        ∃ c : k, F.le C c ∧ HasConstSecCurv F p q T c)
    ∧
    (∀ (k : Type) (F : OrderedField k) (p q : Nat),
      p ≥ 1 → q ≥ 1 → p + q ≥ 3 →
      ∀ (T : AlgCurvTensor F (p + q)) (C : k),
        (∀ x y, gramDet F p q x y ≠ F.zero → F.le (secCurv F T x y) C) →
        ∃ c : k, F.le c C ∧ HasConstSecCurv F p q T c)
    ∧
    (∀ (k : Type) (F : OrderedField k) (p q : Nat),
      p ≥ 1 → q ≥ 1 → p + q ≥ 3 →
      ∀ (T : AlgCurvTensor F (p + q)),
        ((∀ x y, gramDet F p q x y ≠ F.zero → F.le F.zero (secCurv F T x y)) →
          ∃ c : k, F.le F.zero c ∧ HasConstSecCurv F p q T c)
        ∧
        ((∀ x y, gramDet F p q x y ≠ F.zero → F.lt F.zero (secCurv F T x y)) →
          ∃ c : k, F.lt F.zero c ∧ HasConstSecCurv F p q T c))
    ∧
    (∀ (k : Type) (F : OrderedField k),
      ∃ T : AlgCurvTensor F (2 + 1),
        (∀ x y, F.lt F.zero (gramDet F 2 1 x y) → F.le F.zero (secCurv F T x y)) ∧
        (∀ x y, F.lt (gramDet F 2 1 x y) F.zero → F.le (secCurv F T x y) F.zero) ∧
        (∀ c : k, ¬ HasConstSecCurv F 2 1 T c) ∧
        (∀ M : k,
          (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt M (secCurv F T x y)) ∧
          (∃ x y, gramDet F 2 1 x y ≠ F.zero ∧ F.lt (secCurv F T x y) M)))
    ∧
    ((∀ (k : Type) (F : OrderedField k),
      ∃ T : AlgCurvTensor F (3 + 0),
        (∀ x y, gramDet F 3 0 x y ≠ F.zero →
          F.le F.zero (secCurv F T x y) ∧ F.le (secCurv F T x y) F.one) ∧
        (∀ c : k, ¬ HasConstSecCurv F 3 0 T c))
     ∧
     Nonempty (OrderedField Rat)) := by
  sorry

end OMA.S_mo_308577
