import Mathlib.Tactic.Ring

namespace OMA.S_mo_514014

/-!
# Maximal compact open subgroups of projective unitary groups and Tits lattices for SU(2, 1; Q_2(i))

This statement formalizes the algebraic resolution of the two questions in MathOverflow 514014:
1. For the ramified quadratic extension Q(i)/Q localized at the dyadic prime pi = 1 + i with
   Tits parameter lam = (-1 - i) / 2 and standard hyperbolic Hermitian form H_J, the stabilizer
   in SU(H_J) of Tits's second lattice L_1 = (1/pi) O_L + O_L + lam O_L is not a proper subgroup
   of SU(H_J; O_L) but equals SU(H_J; O_L) exactly, and is SL_3(O_L)-conjugate to the diagonal
   Picard modular group SU(H_diag; O_L). Meanwhile, Tits's first lattice L_0 = O_L + O_L + lam O_L
   is O_K-integral and defines a strictly incomparable stabilizer in SU(H_J).
2. For the projection SU(H) -> PU(H) = GU(H) / L^x: in odd dimension 3 (n = 2), every similitude
   reduces to U(H) / L^1, the kernel is the norm-1 cube roots of unity, lifting to SU(H) is
   characterized by det(g) in (L^1)^3, and projective lattice stabilizers strictly enlarge images
   of SU-stabilizers via non-cube norm-1 determinants (e.g. (3 + 4i)/5). In even dimension 2
   (n = 1), PU(1, 1) admits an order-2 non-lifting unitary element stabilizing the non-self-dual
   Iwahori lattice O_L + pi O_L without stabilizing O_L^2.
-/

/-- Gaussian rationals Q(i). -/
structure Qi where
  re : ℚ
  im : ℚ

def Qi.zero : Qi := ⟨0, 0⟩
def Qi.one : Qi := ⟨1, 0⟩
def Qi.neg (z : Qi) : Qi := ⟨-z.re, -z.im⟩
def Qi.add (z w : Qi) : Qi := ⟨z.re + w.re, z.im + w.im⟩
def Qi.mul (z w : Qi) : Qi := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def Qi.conj (z : Qi) : Qi := ⟨z.re, -z.im⟩
def Qi.norm (z : Qi) : ℚ := z.re * z.re + z.im * z.im

/-- Dyadic uniformizer pi = 1 + i and Tits parameter lam = (-1 - i)/2 with inverses. -/
def pi : Qi := ⟨1, 1⟩
def lam : Qi := ⟨-1 / 2, -1 / 2⟩
def lamInv : Qi := ⟨-1, 1⟩

/-- Membership in the 2-localization Z_(2) of Q and O_L = Z_(2)[i] of Q(i). -/
def isRatInt2 (q : ℚ) : Prop := q.den % 2 = 1
def isInt2 (z : Qi) : Prop := isRatInt2 z.re ∧ isRatInt2 z.im

abbrev Vec3 := Fin 3 → Qi
abbrev Mat3 := Fin 3 → Fin 3 → Qi

def matId : Mat3 := fun i j => if i = j then Qi.one else Qi.zero
def matScale (c : Qi) (A : Mat3) : Mat3 := fun i j => Qi.mul c (A i j)
def matConjT (A : Mat3) : Mat3 := fun i j => (A j i).conj

def matVec (A : Mat3) (v : Vec3) : Vec3 :=
  fun i => Qi.add (Qi.add (Qi.mul (A i 0) (v 0)) (Qi.mul (A i 1) (v 1))) (Qi.mul (A i 2) (v 2))

def matMul (A B : Mat3) : Mat3 :=
  fun i j =>
    Qi.add (Qi.add (Qi.mul (A i 0) (B 0 j)) (Qi.mul (A i 1) (B 1 j))) (Qi.mul (A i 2) (B 2 j))

def matDet (A : Mat3) : Qi :=
  let t0 := Qi.mul (A 0 0) (Qi.add (Qi.mul (A 1 1) (A 2 2)) (Qi.neg (Qi.mul (A 1 2) (A 2 1))))
  let t1 := Qi.mul (A 0 1) (Qi.add (Qi.mul (A 1 2) (A 2 0)) (Qi.neg (Qi.mul (A 1 0) (A 2 2))))
  let t2 := Qi.mul (A 0 2) (Qi.add (Qi.mul (A 1 0) (A 2 1)) (Qi.neg (Qi.mul (A 1 1) (A 2 0))))
  Qi.add (Qi.add t0 t1) t2

def hermForm (H : Mat3) (u v : Vec3) : Qi :=
  let w := matVec H v
  Qi.add (Qi.add (Qi.mul (u 0).conj (w 0)) (Qi.mul (u 1).conj (w 1))) (Qi.mul (u 2).conj (w 2))

/-- Standard split-rank-1 Hermitian form H_J and diagonal Picard form H_diag. -/
def H_J : Mat3 :=
  fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then Qi.one else Qi.zero

def H_diag : Mat3 :=
  fun i j =>
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then Qi.one
    else if i = 2 ∧ j = 2 then Qi.neg Qi.one
    else Qi.zero

/-- The standard lattice O_L^3 and Tits's two lattices L_0, L_1. -/
def inStd (v : Vec3) : Prop := isInt2 (v 0) ∧ isInt2 (v 1) ∧ isInt2 (v 2)
def inL0 (v : Vec3) : Prop := isInt2 (v 0) ∧ isInt2 (v 1) ∧ isInt2 (Qi.mul (v 2) lamInv)
def inL1 (v : Vec3) : Prop :=
  isInt2 (Qi.mul (v 0) pi) ∧ isInt2 (v 1) ∧ isInt2 (Qi.mul (v 2) lamInv)

/-- Unitary, special unitary, similitude unitary, integral matrix, and lattice stabilizer predicates. -/
def inU (H g : Mat3) : Prop := matMul (matConjT g) (matMul H g) = H
def inSU (H g : Mat3) : Prop := inU H g ∧ matDet g = Qi.one
def inGU (H g : Mat3) (μ : ℚ) : Prop :=
  μ ≠ 0 ∧ matMul (matConjT g) (matMul H g) = matScale ⟨μ, 0⟩ H
def isIntMat (g : Mat3) : Prop := ∀ i j, isInt2 (g i j)
def stabs (L : Vec3 → Prop) (g : Mat3) : Prop := ∀ v, L v ↔ L (matVec g v)

/-- 2 x 2 Hermitian model for PU(1, 1) in even dimension m = 2. -/
abbrev Vec2 := Fin 2 → Qi
abbrev Mat2 := Fin 2 → Fin 2 → Qi

def mat2Id : Mat2 := fun i j => if i = j then Qi.one else Qi.zero
def mat2Scale (c : Qi) (A : Mat2) : Mat2 := fun i j => Qi.mul c (A i j)
def mat2ConjT (A : Mat2) : Mat2 := fun i j => (A j i).conj
def mat2Vec (A : Mat2) (v : Vec2) : Vec2 :=
  fun i => Qi.add (Qi.mul (A i 0) (v 0)) (Qi.mul (A i 1) (v 1))
def mat2Mul (A B : Mat2) : Mat2 :=
  fun i j => Qi.add (Qi.mul (A i 0) (B 0 j)) (Qi.mul (A i 1) (B 1 j))
def mat2Det (A : Mat2) : Qi :=
  Qi.add (Qi.mul (A 0 0) (A 1 1)) (Qi.neg (Qi.mul (A 0 1) (A 1 0)))

def H2 : Mat2 := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then Qi.one else Qi.zero
def inU2 (g : Mat2) : Prop := mat2Mul (mat2ConjT g) (mat2Mul H2 g) = H2
def inSU2 (g : Mat2) : Prop := inU2 g ∧ mat2Det g = Qi.one
def inStd2 (v : Vec2) : Prop := isInt2 (v 0) ∧ isInt2 (v 1)
def inIwahori2 (v : Vec2) : Prop := isInt2 (v 0) ∧ isInt2 (Qi.mul (v 1) ⟨1 / 2, -1 / 2⟩)
def stabs2 (L : Vec2 → Prop) (g : Mat2) : Prop := ∀ v, L v ↔ L (mat2Vec g v)

/-- Complete algebraic resolution of MathOverflow 514014:
1. Tits's parameter lam satisfies lam + lam_bar = -1 and lam O_L = (1/pi) O_L; the stabilizer
   in SU(H_J) of L_1 equals SU(H_J; O_L) exactly (not a proper subgroup) and is SL_3(O_L)-conjugate
   to the diagonal Picard modular group SU(H_diag; O_L).
2. Tits's lattice L_0 is O_K-integral, sits strictly between O_L^3 and L_1, and its stabilizer in
   SU(H_J) is strictly incomparable with SU(H_J; O_L) = Stab(L_1).
3. In odd dimension 3 (PU(2, 1)), every similitude g in GU(H_J, mu) rescales into U(H_J), the
   kernel of SU(H_J) -> PU(H_J) consists of norm-1 cube roots of unity, and g in U(H_J) lifts to
   SU(H_J) iff det(g) is a cube in the norm-1 group L^1.
4. Projective lattice stabilizers in PU(2, 1) strictly enlarge images of SU(2, 1)-stabilizers via
   integral unitary matrices whose norm-1 determinant is not a cube in Q(i)^1.
5. In even dimension 2 (PU(1, 1)), there exists an integral-order-2 unitary matrix with no lift to
   SU(1, 1) that stabilizes the non-self-dual Iwahori lattice O_L + pi O_L but not O_L^2. -/
theorem main :
    (Qi.add lam lam.conj = Qi.neg Qi.one ∧
      (∀ z : Qi, isInt2 (Qi.mul z lamInv) ↔ isInt2 (Qi.mul z pi)) ∧
      (∀ g : Mat3, inSU H_J g → (stabs inL1 g ↔ isIntMat g)) ∧
      (∃ U Uinv : Mat3,
        isIntMat U ∧ isIntMat Uinv ∧
        matDet U = Qi.one ∧
        matMul U Uinv = matId ∧ matMul Uinv U = matId ∧
        matMul (matConjT U) (matMul H_diag U) = H_J ∧
        ∀ g : Mat3,
          (inSU H_J g ∧ stabs inL1 g) ↔
            (inSU H_diag (matMul U (matMul g Uinv)) ∧
              isIntMat (matMul U (matMul g Uinv))))) ∧
    ((∀ v : Vec3, inL0 v → isRatInt2 (hermForm H_J v v).re ∧ (hermForm H_J v v).im = 0) ∧
      (∀ v : Vec3, inStd v → inL0 v) ∧ (∃ v : Vec3, inL0 v ∧ ¬ inStd v) ∧
      (∀ v : Vec3, inL0 v → inL1 v) ∧ (∃ v : Vec3, inL1 v ∧ ¬ inL0 v) ∧
      (∃ g : Mat3, inSU H_J g ∧ stabs inL0 g ∧ ¬ stabs inL1 g) ∧
      (∃ g : Mat3, inSU H_J g ∧ stabs inL1 g ∧ ¬ stabs inL0 g)) ∧
    ((∀ (g : Mat3) (μ : ℚ), inGU H_J g μ → ∃ c : Qi, c ≠ Qi.zero ∧ inU H_J (matScale c g)) ∧
      (∀ (g : Mat3) (c : Qi), inSU H_J g → matScale c g = matId →
        c.norm = 1 ∧ Qi.mul (Qi.mul c c) c = Qi.one) ∧
      (∀ g : Mat3, inU H_J g →
        ((∃ c : Qi, inSU H_J (matScale c g)) ↔
          ∃ w : Qi, w.norm = 1 ∧ Qi.mul (Qi.mul w w) w = matDet g))) ∧
    (∃ g : Mat3,
      inU H_J g ∧ isIntMat g ∧ stabs inStd g ∧ stabs inL0 g ∧ stabs inL1 g ∧
      ∀ c : Qi, ¬ inSU H_J (matScale c g)) ∧
    (∃ g : Mat2,
      inU2 g ∧
      (∃ c : Qi, c.norm = 1 ∧ mat2Mul g g = mat2Scale c mat2Id) ∧
      stabs2 inIwahori2 g ∧
      ¬ stabs2 inStd2 g ∧
      ∀ c : Qi, ¬ inSU2 (mat2Scale c g)) := by
  sorry

end OMA.S_mo_514014
