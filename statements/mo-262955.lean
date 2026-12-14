import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_262955

/-!
# Groups of Heisenberg Type (Kaplan 1980): Structure, Fundamental-Solution
# Gradient Identity, and Generalization of the Classical Heisenberg Group

This file formalizes A. Kaplan's (1980) algebraic theory of Lie algebras and
2-step nilpotent groups of Heisenberg type (H-type groups), introduced to
generalize the classical Heisenberg group and construct explicit fundamental
solutions for hypoelliptic sub-Laplacians via composition of quadratic forms:

1. **Clifford anticommutation and composition of quadratic forms**: from the
   Kaplan adjoint condition `⟨J z x, y⟩_V = ⟨z, [x, y]⟩_Z` and Clifford axiom
   `J z (J z x) = -⟨z, z⟩_Z • x`, we prove skew-symmetry of `J z`, the
   polarized Clifford relation `J z (J w x) + J w (J z x) = -2⟨z, w⟩_Z • x`,
   the quadratic-form composition law `|J z x|² = |z|² |x|²`, and bracket
   non-degeneracy `⟨[x, J z x], z⟩_Z = |z|² |x|²`.
2. **H-type group law, commutators, center, and 2-step nilpotency**: equipping
   `V × Z` with the 2-step Baker-Campbell-Hausdorff product
   `(v₁, z₁) * (v₂, z₂) = (v₁ + v₂, z₁ + z₂ + [v₁, v₂])` gives a 2-step
   nilpotent group whose commutator is `(0, 2 • [v₁, v₂])`; when the inner
   products are positive definite and `Z` is nontrivial, the group center is
   precisely `{(0, z) | z ∈ Z}`.
3. **Homogeneous dilations and Kaplan's Korányi-norm gradient identity**:
   the dilation `δ_t(v, z) = (t • v, t² • z)` is a group endomorphism, the
   quartic Korányi norm `N₄(v, z) = |v|⁴ + 16 |z|²` is homogeneous of degree 4,
   and the horizontal gradient vector `G(v, z) = |v|² • v + 4 • J z v` obeys
   Kaplan's key factorization `|G(v, z)|² = |v|² · N₄(v, z)`.
4. **Strict generalization of the classical Heisenberg group**: both the
   classical Heisenberg algebra `(ℤ², ℤ)` (1-dimensional center) and the
   quaternionic H-type algebra `(ℤ⁴, ℤ³)` (3-dimensional center with three
   pairwise orthogonal unit vectors) are positive-definite H-type algebras.
-/

/-- A `ℤ`-module (abelian group with `Int` scalar multiplication). -/
structure IntMod where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : Int → carrier → carrier
  add_comm : ∀ x y : carrier, add x y = add y x
  add_assoc : ∀ x y z : carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : carrier, add zero x = x
  add_neg_cancel : ∀ x : carrier, add x (neg x) = zero
  smul_add : ∀ (a : Int) (x y : carrier), smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ (a b : Int) (x : carrier), smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ (a b : Int) (x : carrier), smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x : carrier, smul 1 x = x

/-- A 2-step nilpotent Lie algebra of Heisenberg type (Kaplan 1980) over `ℤ`,
given by `n = V ⊕ Z` with symmetric bilinear inner products `ipV`, `ipZ`,
alternating bilinear bracket `bracket : V × V → Z`, and Clifford map
`J : Z → End(V)`. -/
structure HTypeLieAlg where
  V : IntMod
  Z : IntMod
  ipV : V.carrier → V.carrier → Int
  ipZ : Z.carrier → Z.carrier → Int
  ipV_symm : ∀ x y : V.carrier, ipV x y = ipV y x
  ipV_add_left : ∀ x₁ x₂ y : V.carrier, ipV (V.add x₁ x₂) y = ipV x₁ y + ipV x₂ y
  ipV_smul_left : ∀ (a : Int) (x y : V.carrier), ipV (V.smul a x) y = a * ipV x y
  ipZ_symm : ∀ z₁ z₂ : Z.carrier, ipZ z₁ z₂ = ipZ z₂ z₁
  ipZ_add_left : ∀ z₁ z₂ w : Z.carrier, ipZ (Z.add z₁ z₂) w = ipZ z₁ w + ipZ z₂ w
  ipZ_smul_left : ∀ (a : Int) (z w : Z.carrier), ipZ (Z.smul a z) w = a * ipZ z w
  bracket : V.carrier → V.carrier → Z.carrier
  bracket_self : ∀ x : V.carrier, bracket x x = Z.zero
  bracket_add_left : ∀ x₁ x₂ y : V.carrier,
    bracket (V.add x₁ x₂) y = Z.add (bracket x₁ y) (bracket x₂ y)
  bracket_add_right : ∀ x y₁ y₂ : V.carrier,
    bracket x (V.add y₁ y₂) = Z.add (bracket x y₁) (bracket x y₂)
  bracket_smul_left : ∀ (a : Int) (x y : V.carrier),
    bracket (V.smul a x) y = Z.smul a (bracket x y)
  J : Z.carrier → V.carrier → V.carrier
  J_add_left : ∀ (z w : Z.carrier) (x : V.carrier),
    J (Z.add z w) x = V.add (J z x) (J w x)
  J_add_right : ∀ (z : Z.carrier) (x y : V.carrier),
    J z (V.add x y) = V.add (J z x) (J z y)
  J_smul_right : ∀ (z : Z.carrier) (a : Int) (x : V.carrier),
    J z (V.smul a x) = V.smul a (J z x)
  J_adj : ∀ (z : Z.carrier) (x y : V.carrier),
    ipV (J z x) y = ipZ z (bracket x y)
  J_sq : ∀ (z : Z.carrier) (x : V.carrier),
    J z (J z x) = V.smul (-(ipZ z z)) x

/-- Positive definiteness of the inner products on `V` and `Z`. -/
def IsPosDef (L : HTypeLieAlg) : Prop :=
  (∀ x : L.V.carrier, L.ipV x x = 0 → x = L.V.zero) ∧
  (∀ z : L.Z.carrier, L.ipZ z z = 0 → z = L.Z.zero)

/-- Carrier of the 2-step nilpotent H-type group associated to `L`. -/
abbrev HTypeElem (L : HTypeLieAlg) : Type := L.V.carrier × L.Z.carrier

/-- 2-step Baker-Campbell-Hausdorff group multiplication on `V × Z`. -/
def hMul (L : HTypeLieAlg) (p q : HTypeElem L) : HTypeElem L :=
  (L.V.add p.1 q.1, L.Z.add (L.Z.add p.2 q.2) (L.bracket p.1 q.1))

/-- Identity element of the H-type group. -/
def hOne (L : HTypeLieAlg) : HTypeElem L :=
  (L.V.zero, L.Z.zero)

/-- Inverse element in the H-type group. -/
def hInv (L : HTypeLieAlg) (p : HTypeElem L) : HTypeElem L :=
  (L.V.neg p.1, L.Z.neg p.2)

/-- Group commutator `[p, q] = p * q * p⁻¹ * q⁻¹`. -/
def hComm (L : HTypeLieAlg) (p q : HTypeElem L) : HTypeElem L :=
  hMul L (hMul L (hMul L p q) (hInv L p)) (hInv L q)

/-- Parabolic dilation `δ_t(v, z) = (t • v, t² • z)`. -/
def hDilate (L : HTypeLieAlg) (t : Int) (p : HTypeElem L) : HTypeElem L :=
  (L.V.smul t p.1, L.Z.smul (t * t) p.2)

/-- Quartic Korányi norm `N₄(v, z) = |v|⁴ + 16 |z|²`. -/
def koranyi4 (L : HTypeLieAlg) (p : HTypeElem L) : Int :=
  L.ipV p.1 p.1 * L.ipV p.1 p.1 + 16 * L.ipZ p.2 p.2

/-- Horizontal gradient vector `G(v, z) = |v|² • v + 4 • J z v` appearing in
Kaplan's fundamental-solution calculation for the sub-Laplacian. -/
def kaplanGrad (L : HTypeLieAlg) (p : HTypeElem L) : L.V.carrier :=
  L.V.add (L.V.smul (L.ipV p.1 p.1) p.1) (L.V.smul 4 (L.J p.2 p.1))

theorem main :
    -- 1. Clifford anticommutation, quadratic-form composition, and bracket non-degeneracy:
    (∀ (L : HTypeLieAlg),
      (∀ (z : L.Z.carrier) (x y : L.V.carrier),
        L.ipV (L.J z x) y = -(L.ipV x (L.J z y))) ∧
      (∀ (z w : L.Z.carrier) (x : L.V.carrier),
        L.V.add (L.J z (L.J w x)) (L.J w (L.J z x)) =
          L.V.smul (-(2 * L.ipZ z w)) x) ∧
      (∀ (z : L.Z.carrier) (x y : L.V.carrier),
        L.ipV (L.J z x) (L.J z y) = L.ipZ z z * L.ipV x y) ∧
      (∀ (z : L.Z.carrier) (x : L.V.carrier),
        L.ipZ (L.bracket x (L.J z x)) z = L.ipZ z z * L.ipV x x)) ∧
    -- 2. H-type group laws, commutator formula, 2-step nilpotency, and center characterization:
    (∀ (L : HTypeLieAlg),
      (∀ p q r : HTypeElem L,
        hMul L (hMul L p q) r = hMul L p (hMul L q r)) ∧
      (∀ p : HTypeElem L,
        hMul L (hOne L) p = p ∧ hMul L p (hOne L) = p ∧
        hMul L p (hInv L p) = hOne L ∧ hMul L (hInv L p) p = hOne L) ∧
      (∀ p q : HTypeElem L,
        hComm L p q = (L.V.zero, L.Z.smul 2 (L.bracket p.1 q.1))) ∧
      (∀ p q r : HTypeElem L,
        hComm L (hComm L p q) r = hOne L) ∧
      (IsPosDef L → (∃ z₀ : L.Z.carrier, z₀ ≠ L.Z.zero) →
        ∀ p : HTypeElem L,
          (∀ q : HTypeElem L, hMul L p q = hMul L q p) ↔ p.1 = L.V.zero)) ∧
    -- 3. Homogeneous dilations, Korányi norm degree-4 homogeneity, and Kaplan gradient identity:
    (∀ (L : HTypeLieAlg) (t : Int) (p q : HTypeElem L),
      hDilate L t (hMul L p q) = hMul L (hDilate L t p) (hDilate L t q) ∧
      koranyi4 L (hDilate L t p) = (t * t) * (t * t) * koranyi4 L p ∧
      L.ipV (kaplanGrad L p) (kaplanGrad L p) = L.ipV p.1 p.1 * koranyi4 L p) ∧
    -- 4. Classical Heisenberg group (1D center) and quaternionic H-type group (3D center):
    (∃ (H Q : HTypeLieAlg),
      IsPosDef H ∧
      (∃ (e : H.Z.carrier), e ≠ H.Z.zero ∧ ∀ z : H.Z.carrier, ∃ c : Int, z = H.Z.smul c e) ∧
      IsPosDef Q ∧
      (∃ (e₁ e₂ e₃ : Q.Z.carrier),
        Q.ipZ e₁ e₁ = 1 ∧ Q.ipZ e₂ e₂ = 1 ∧ Q.ipZ e₃ e₃ = 1 ∧
        Q.ipZ e₁ e₂ = 0 ∧ Q.ipZ e₁ e₃ = 0 ∧ Q.ipZ e₂ e₃ = 0 ∧
        ∀ (c₁ c₂ c₃ : Int),
          Q.Z.add (Q.Z.add (Q.Z.smul c₁ e₁) (Q.Z.smul c₂ e₂)) (Q.Z.smul c₃ e₃) = Q.Z.zero →
          c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0)) := by
  sorry

end OMA.S_mo_262955
