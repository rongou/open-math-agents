import Mathlib.Logic.Basic

namespace OMA.S_mo_261528

/-- Symplectic orthogonal complement of a subspace V with respect to an alternating form omega. -/
def sympPerp {W : Type} (omega : W → W → Int) (V : W → Prop) (w : W) : Prop :=
  ∀ v : W, V v → omega v w = 0

/-- Standard symplectic form on Z^2: omega_2((x1, y1), (x2, y2)) = x1 * y2 - y1 * x2. -/
def omega2 (u v : Int × Int) : Int :=
  u.1 * v.2 - u.2 * v.1

/-- Standard symplectic form on Z^4: omega_4(u, v) = (u1*v2 - u2*v1) + (u3*v4 - u4*v3). -/
def omega4 (u v : (Int × Int) × (Int × Int)) : Int :=
  (u.1.1 * v.1.2 - u.1.2 * v.1.1) + (u.2.1 * v.2.2 - u.2.2 * v.2.1)

/-- Concrete Plucker coordinate vector (p12, p13, p14, p23, p24, p34) in Lambda^2(Z^4) = Z^6. -/
structure Plucker4 where
  p12 : Int
  p13 : Int
  p14 : Int
  p23 : Int
  p24 : Int
  p34 : Int

/-- Plucker coordinates (the six 2x2 minors) of the 2-plane span(u, v) in Z^4. -/
def pluckerOf (u v : (Int × Int) × (Int × Int)) : Plucker4 :=
  ⟨u.1.1 * v.1.2 - u.1.2 * v.1.1,
   u.1.1 * v.2.1 - u.2.1 * v.1.1,
   u.1.1 * v.2.2 - u.2.2 * v.1.1,
   u.1.2 * v.2.1 - u.2.1 * v.1.2,
   u.1.2 * v.2.2 - u.2.2 * v.1.2,
   u.2.1 * v.2.2 - u.2.2 * v.2.1⟩

/-- The Klein quadric equation defining G(2, 4) subset P^5:
    p12 * p34 - p13 * p24 + p14 * p23 = 0. -/
def OnKleinQuadric (p : Plucker4) : Prop :=
  p.p12 * p.p34 - p.p13 * p.p24 + p.p14 * p.p23 = 0

/-- Linearized Z_2 involution V |-> V^perp on Plucker coordinates of G(2, 4):
    (p12, p13, p14, p23, p24, p34) |-> (-p34, p13, p14, p23, p24, -p12). -/
def sympSigma (p : Plucker4) : Plucker4 :=
  ⟨-p.p34, p.p13, p.p14, p.p23, p.p24, -p.p12⟩

/-- The 5 invariant Plucker coordinates generating the invariant ring of G(2, 4) / Z_2 = P^4:
    (z0, z1, z2, z3, z4) = (p12 - p34, p13, p14, p23, p24). -/
def quotMap (p : Plucker4) : Int × Int × Int × Int × Int :=
  (p.p12 - p.p34, p.p13, p.p14, p.p23, p.p24)

/-- The anti-invariant Plucker coordinate w = p12 + p34 (equals omega_4(u, v) on span(u, v)). -/
def antiInv (p : Plucker4) : Int :=
  p.p12 + p.p34

/-- Branch quadric Q_3 = LG(2, 4) in P^4: z0^2 + 4 * (z1 * z4 - z2 * z3) = 0. -/
def branchQuad (z : Int × Int × Int × Int × Int) : Int :=
  z.1 * z.1 + 4 * (z.2.1 * z.2.2.2.2 - z.2.2.1 * z.2.2.2.1)

/-- Main theorem for mo-261528 (Quotient space G(k, 2k) / Z_2 under V |-> V^perp):
    1. General symplectic orthogonal complement on G(k, 2k):
       for any alternating form omega, V subset (V^perp)^perp, and the fixed points
       (V = V^perp) are precisely the Lagrangian (maximally isotropic) subspaces.
    2. Concrete k = 1 boundary case G(1, 2) = P^1:
       every line in Z^2 is isotropic (omega_2(v, v) = 0) and equals its own orthogonal
       complement, so the Z_2-action on G(1, 2) is trivial and G(1, 2) / Z_2 = P^1.
    3. Concrete k = 2 classification G(2, 4) / Z_2 = P^4 (double cover branched along LG(2, 4)):
       (a) every 2-plane span(u, v) in Z^4 satisfies the Klein quadric equation OnKleinQuadric;
       (b) sympSigma is an involution preserving OnKleinQuadric;
       (c) fixed locus = Lagrangian Grassmannian: sympSigma p = p <-> antiInv p = 0, and
           for p = pluckerOf u v, antiInv p = omega4 u v;
       (d) invariant ring identity on the Klein quadric: (antiInv p)^2 = branchQuad (quotMap p),
           so w^2 is already a polynomial in the 5 invariants (z0, z1, z2, z3, z4) and the
           branch locus antiInv p = 0 is the 3-fold quadric branchQuad (quotMap p) = 0;
       (e) exact orbit separation on G(2, 4): quotMap (sympSigma p) = quotMap p,
           antiInv (sympSigma p) = -antiInv p, and for p, q on the Klein quadric,
           quotMap p = quotMap q <-> (p = q or p = sympSigma q);
       (f) concrete non-degeneracy witnesses: non-Lagrangian 2-plane span((1,0,1,0), (0,1,0,2))
           and its orthogonal span((-2,0,1,0), (0,-1,0,1)) match sympSigma projectively
           (with a nontrivial Z_2-orbit), while span((1,0,0,0), (0,0,1,0)) is a Lagrangian fixed point. -/
theorem main :
    (∀ {W : Type} (omega : W → W → Int) (V : W → Prop),
      (∀ u v : W, omega u v = -omega v u) →
      (∀ v : W, V v → sympPerp omega (sympPerp omega V) v) ∧
      ((∀ w : W, sympPerp omega V w ↔ V w) ↔
        ((∀ u v : W, V u → V v → omega u v = 0) ∧
         (∀ w : W, sympPerp omega V w → V w)))) ∧
    ((∀ v : Int × Int, omega2 v v = 0) ∧
      (∀ v w : Int × Int, omega2 v w = 0 ↔ v.1 * w.2 = v.2 * w.1)) ∧
    ((∀ u v : (Int × Int) × (Int × Int), OnKleinQuadric (pluckerOf u v)) ∧
      (∀ p : Plucker4, sympSigma (sympSigma p) = p) ∧
      (∀ p : Plucker4, OnKleinQuadric p → OnKleinQuadric (sympSigma p)) ∧
      (∀ p : Plucker4, sympSigma p = p ↔ antiInv p = 0) ∧
      (∀ u v : (Int × Int) × (Int × Int), antiInv (pluckerOf u v) = omega4 u v) ∧
      (∀ p : Plucker4, OnKleinQuadric p →
        antiInv p * antiInv p = branchQuad (quotMap p)) ∧
      (∀ p : Plucker4, OnKleinQuadric p →
        (antiInv p = 0 ↔ branchQuad (quotMap p) = 0)) ∧
      (∀ p : Plucker4, quotMap (sympSigma p) = quotMap p) ∧
      (∀ p : Plucker4, antiInv (sympSigma p) = -antiInv p) ∧
      (∀ p q : Plucker4, OnKleinQuadric p → OnKleinQuadric q →
        (quotMap p = quotMap q ↔ (p = q ∨ p = sympSigma q))) ∧
      (let u : (Int × Int) × (Int × Int) := ((1, 0), (1, 0))
       let v : (Int × Int) × (Int × Int) := ((0, 1), (0, 2))
       let u' : (Int × Int) × (Int × Int) := ((-2, 0), (1, 0))
       let v' : (Int × Int) × (Int × Int) := ((0, -1), (0, 1))
       let q := pluckerOf u' v'
       let s := sympSigma (pluckerOf u v)
       omega4 u u' = 0 ∧ omega4 u v' = 0 ∧ omega4 v u' = 0 ∧ omega4 v v' = 0 ∧
       q = ⟨-s.p12, -s.p13, -s.p14, -s.p23, -s.p24, -s.p34⟩ ∧
       sympSigma (pluckerOf u v) ≠ pluckerOf u v ∧
       sympSigma (pluckerOf ((1, 0), (0, 0)) ((0, 0), (1, 0))) =
         pluckerOf ((1, 0), (0, 0)) ((0, 0), (1, 0)))) := by
  sorry

end OMA.S_mo_261528
