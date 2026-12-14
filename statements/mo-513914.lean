import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Ring

namespace OMA.S_mo_513914

/-!
# Aschbacher classes of Omega_4^+(q) (MO 513914)

Formalization of the tensor-product / central-product structure of the 4-dimensional
split orthogonal group Omega_4^+(F) over any field F, modeled on the natural 4-dimensional
hyperbolic module V = M_2(F) with quadratic form Q(X) = det(X):
1. Central product homomorphism Phi : SL_2(F) x SL_2(F) -> SO(M_2(F), det) given by
   Phi(A, B)(X) = A X B^T, with exact kernel {(I, I), (-I, -I)} (yielding SL_2 o SL_2
   and projective quotient PSL_2 x PSL_2).
2. Outer automorphism tau(X) = X^T preserving det, involutive, swapping the two tensor
   factors: tau(Phi(A, B)(tau(X))) = Phi(B, A)(X); and degeneration of Aschbacher class C_7
   (the entire group SL_2 x SL_2 preserves the rank <= 1 pure-tensor singular cone).
3. Explicit geometric-to-factor dictionary (Aschbacher classes C_1 and C_2):
   - Singular 1-space <E_11> <-> B x B (product of Borel subgroups).
   - Maximal totally singular 2-space W_L (left ruling) <-> B x SL_2(F);
     right ruling W_R = tau(W_L) <-> SL_2(F) x B.
   - Nondegenerate 1-space <I_2> <-> diagonal subgroup {(A, B) | A B^T = ± I_2}.
   - Orthogonal hyperbolic decomposition M_2(F) = H_1 perp H_2 (diagonal perp anti-diagonal)
     preserved by T x T and anti-diagonal pairs, and swapped by mixed diagonal/anti-diagonal pairs.
4. General Goursat's lemma for subdirect products H <= G_1 x G_2: normal kernels
   N_1 triangleleft G_1, N_2 triangleleft G_2, and the induced coset-graph isomorphism
   G_1 / N_1 =~= G_2 / N_2.
-/

/-- Explicit 2x2 matrices over a field `F`. -/
structure Mat2 (F : Type) where
  a11 : F
  a12 : F
  a21 : F
  a22 : F

/-- Matrix addition on `Mat2 F`. -/
def matAdd {F : Type} [Add F] (X Y : Mat2 F) : Mat2 F :=
  ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩

/-- Scalar multiplication on `Mat2 F`. -/
def matSmul {F : Type} [Mul F] (c : F) (X : Mat2 F) : Mat2 F :=
  ⟨c * X.a11, c * X.a12, c * X.a21, c * X.a22⟩

/-- Matrix multiplication on `Mat2 F`. -/
def matMul {F : Type} [Add F] [Mul F] (X Y : Mat2 F) : Mat2 F :=
  ⟨X.a11 * Y.a11 + X.a12 * Y.a21, X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a21 * Y.a11 + X.a22 * Y.a21, X.a21 * Y.a12 + X.a22 * Y.a22⟩

/-- Matrix transpose on `Mat2 F`. -/
def matTrans {F : Type} (X : Mat2 F) : Mat2 F :=
  ⟨X.a11, X.a21, X.a12, X.a22⟩

/-- Identity 2x2 matrix. -/
def matOne (F : Type) [Zero F] [One F] : Mat2 F :=
  ⟨1, 0, 0, 1⟩

/-- Negation of a 2x2 matrix. -/
def matNeg {F : Type} [Neg F] (X : Mat2 F) : Mat2 F :=
  ⟨-X.a11, -X.a12, -X.a21, -X.a22⟩

/-- Standard singular rank-1 matrix unit `E_11`. -/
def matE11 (F : Type) [Zero F] [One F] : Mat2 F :=
  ⟨1, 0, 0, 0⟩

/-- Determinant quadratic form `Q(X) = det(X)` on the split 4D space `Mat2 F`. -/
def det2 {F : Type} [Sub F] [Mul F] (X : Mat2 F) : F :=
  X.a11 * X.a22 - X.a12 * X.a21

/-- Special linear group `SL_2(F)`. -/
structure SL2 (F : Type) [Sub F] [Mul F] [One F] where
  mat : Mat2 F
  det_eq_one : det2 mat = 1

/-- Identity element of `SL_2(F)`. -/
def sl2One (F : Type) [CommRing F] : SL2 F :=
  ⟨matOne F, by dsimp only [det2, matOne]; ring⟩

/-- Negative identity `-I_2` in `SL_2(F)`. -/
def sl2NegOne (F : Type) [CommRing F] : SL2 F :=
  ⟨matNeg (matOne F), by dsimp only [det2, matNeg, matOne]; ring⟩

/-- Multiplication in `SL_2(F)`. -/
def sl2Mul {F : Type} [CommRing F] (A B : SL2 F) : SL2 F :=
  ⟨matMul A.mat B.mat, by
    have hA := A.det_eq_one
    have hB := B.det_eq_one
    dsimp only [det2, matMul] at hA hB ⊢
    calc (A.mat.a11 * B.mat.a11 + A.mat.a12 * B.mat.a21) *
           (A.mat.a21 * B.mat.a12 + A.mat.a22 * B.mat.a22) -
         (A.mat.a11 * B.mat.a12 + A.mat.a12 * B.mat.a22) *
           (A.mat.a21 * B.mat.a11 + A.mat.a22 * B.mat.a21)
        = (A.mat.a11 * A.mat.a22 - A.mat.a12 * A.mat.a21) *
          (B.mat.a11 * B.mat.a22 - B.mat.a12 * B.mat.a21) := by ring
      _ = 1 * 1 := by rw [hA, hB]
      _ = 1 := by ring⟩

/-- Tensor-product action `Phi(A, B)(X) = A X B^T` of `SL_2(F) x SL_2(F)` on `V = M_2(F)`. -/
def phiAction {F : Type} [CommRing F] (A B : SL2 F) (X : Mat2 F) : Mat2 F :=
  matMul (matMul A.mat X) (matTrans B.mat)

/-- Predicate for upper-triangular matrices in `SL_2(F)` (standard Borel subgroup `B`). -/
def IsUpperTri {F : Type} [Zero F] (M : Mat2 F) : Prop :=
  M.a21 = 0

/-- Predicate for diagonal matrices (standard split torus `T`). -/
def IsDiag {F : Type} [Zero F] (M : Mat2 F) : Prop :=
  M.a12 = 0 ∧ M.a21 = 0

/-- Predicate for anti-diagonal matrices (non-trivial coset of `T` in `N(T)`). -/
def IsAntiDiag {F : Type} [Zero F] (M : Mat2 F) : Prop :=
  M.a11 = 0 ∧ M.a22 = 0

/-- Left maximal totally singular 2-space `W_L` (first-row matrices). -/
def InWL {F : Type} [Zero F] (X : Mat2 F) : Prop :=
  X.a21 = 0 ∧ X.a22 = 0

/-- Right maximal totally singular 2-space `W_R` (first-column matrices). -/
def InWR {F : Type} [Zero F] (X : Mat2 F) : Prop :=
  X.a12 = 0 ∧ X.a22 = 0

/-- Abstract group structure for Goursat's lemma. -/
structure Grp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A subdirect subgroup `H <= G_1 x G_2` surjecting onto both factors. -/
structure SubdirectProd (G₁ G₂ : Grp) where
  mem : G₁.carrier → G₂.carrier → Prop
  one_mem : mem G₁.one G₂.one
  mul_mem : ∀ {a₁ b₁ a₂ b₂}, mem a₁ a₂ → mem b₁ b₂ → mem (G₁.mul a₁ b₁) (G₂.mul a₂ b₂)
  inv_mem : ∀ {a₁ a₂}, mem a₁ a₂ → mem (G₁.inv a₁) (G₂.inv a₂)
  surj_left : ∀ g₁ : G₁.carrier, ∃ g₂ : G₂.carrier, mem g₁ g₂
  surj_right : ∀ g₂ : G₂.carrier, ∃ g₁ : G₁.carrier, mem g₁ g₂

/-- Normal subgroup predicate on `G`. -/
def IsNormalSubgrp (G : Grp) (N : G.carrier → Prop) : Prop :=
  N G.one ∧
  (∀ {a b}, N a → N b → N (G.mul a b)) ∧
  (∀ {a}, N a → N (G.inv a)) ∧
  (∀ g {n}, N n → N (G.mul (G.mul g n) (G.inv g)))

/--
Main theorem for MO 513914 (Aschbacher classes of Omega_4^+(q)):
1. Tensor-product central homomorphism `phiAction : SL_2(F) x SL_2(F) -> O(M_2(F), det)`:
   preserves `det2`, is a group action, and has exact kernel `{(I, I), (-I, -I)}`.
2. Outer involution `matTrans` preserves `det2`, is involutive, swaps the two `SL_2` factors
   under conjugation, and the entire group `SL_2 x SL_2` preserves the pure-tensor singular
   cone `{X | det2 X = 0}` (degeneration of Aschbacher class C_7 in dimension 4).
3. Complete geometric-to-factor dictionary (classes C_1 and C_2):
   - Stabilizer of singular 1-space `<E_11>` is `B x B`.
   - `W_L` and `W_R = tau(W_L)` are totally singular, with stabilizers `B x SL_2(F)` and
     `SL_2(F) x B` respectively.
   - Stabilizer of nondegenerate 1-space `<I_2>` is the diagonal subgroup `A B^T = ± I_2`.
   - `M_2(F) = H_1 perp H_2` (diagonal perp anti-diagonal) is an orthogonal decomposition
     preserved by `T x T` and anti-diagonal pairs, and swapped by mixed diagonal/anti-diagonal pairs.
4. General Goursat's lemma for every subdirect product `H <= G_1 x G_2`: the kernels
   `N_1 = {g_1 | (g_1, 1) in H}` and `N_2 = {g_2 | (1, g_2) in H}` are normal subgroups,
   elements of `H` induce a well-defined coset bijection `G_1/N_1 <-> G_2/N_2`, and `H`
   is saturated by `N_1 x N_2`-cosets.
-/
theorem main :
    (∀ (F : Type) [Field F],
      (∀ (A B : SL2 F) (X : Mat2 F), det2 (phiAction A B X) = det2 X) ∧
      (∀ (A₁ A₂ B₁ B₂ : SL2 F) (X : Mat2 F),
        phiAction (sl2Mul A₁ A₂) (sl2Mul B₁ B₂) X = phiAction A₁ B₁ (phiAction A₂ B₂ X)) ∧
      (∀ (X : Mat2 F), phiAction (sl2One F) (sl2One F) X = X) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, phiAction A B X = X) ↔
        ((A = sl2One F ∧ B = sl2One F) ∨ (A = sl2NegOne F ∧ B = sl2NegOne F)))) ∧
    (∀ (F : Type) [Field F],
      (∀ (X : Mat2 F), det2 (matTrans X) = det2 X) ∧
      (∀ (X : Mat2 F), matTrans (matTrans X) = X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        matTrans (phiAction A B (matTrans X)) = phiAction B A X) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        det2 (phiAction A B X) = 0 ↔ det2 X = 0)) ∧
    (∀ (F : Type) [Field F],
      (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matE11 F) = matSmul c (matE11 F)) ↔
        (IsUpperTri A.mat ∧ IsUpperTri B.mat)) ∧
      (∀ X : Mat2 F, InWL X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X → det2 X = 0) ∧
      (∀ X : Mat2 F, InWR X ↔ InWL (matTrans X)) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWL X → InWL (phiAction A B X)) ↔ IsUpperTri A.mat) ∧
      (∀ (A B : SL2 F),
        (∀ X : Mat2 F, InWR X → InWR (phiAction A B X)) ↔ IsUpperTri B.mat) ∧
      (∀ (A B : SL2 F),
        (∃ c : F, c ≠ 0 ∧ phiAction A B (matOne F) = matSmul c (matOne F)) ↔
        (matMul A.mat (matTrans B.mat) = matOne F ∨
         matMul A.mat (matTrans B.mat) = matNeg (matOne F))) ∧
      (∀ (X₁ X₂ : Mat2 F),
        IsDiag X₁ → IsAntiDiag X₂ → det2 (matAdd X₁ X₂) = det2 X₁ + det2 X₂) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsAntiDiag B.mat)) →
        (IsDiag X → IsDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsAntiDiag (phiAction A B X))) ∧
      (∀ (A B : SL2 F) (X : Mat2 F),
        ((IsDiag A.mat ∧ IsAntiDiag B.mat) ∨ (IsAntiDiag A.mat ∧ IsDiag B.mat)) →
        (IsDiag X → IsAntiDiag (phiAction A B X)) ∧
        (IsAntiDiag X → IsDiag (phiAction A B X)))) ∧
    (∀ (G₁ G₂ : Grp) (H : SubdirectProd G₁ G₂),
      IsNormalSubgrp G₁ (fun g₁ => H.mem g₁ G₂.one) ∧
      IsNormalSubgrp G₂ (fun g₂ => H.mem G₁.one g₂) ∧
      (∀ {g₁ g₁' : G₁.carrier} {g₂ g₂' : G₂.carrier},
        H.mem g₁ g₂ → H.mem g₁' g₂' →
        (H.mem (G₁.mul (G₁.inv g₁) g₁') G₂.one ↔ H.mem G₁.one (G₂.mul (G₂.inv g₂) g₂'))) ∧
      (∀ {g₁ h₁ : G₁.carrier} {g₂ h₂ : G₂.carrier},
        H.mem g₁ g₂ →
        H.mem (G₁.mul (G₁.inv g₁) h₁) G₂.one →
        H.mem G₁.one (G₂.mul (G₂.inv g₂) h₂) →
        H.mem h₁ h₂)) := by
  sorry

end OMA.S_mo_513914
