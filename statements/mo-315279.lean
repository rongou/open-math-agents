import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_315279

/-!
# Generalized Jacobians, Yamazaki-Yang divisors, and modular units (MO 315279)

Let X be a smooth proper curve over a field k, D = P_1 + ... + P_n a reduced effective
divisor of n distinct k-rational points, and Y = X \ {P_1, ..., P_n}.
Fixing a uniformizer t_i at each P_i identifies K_{P_i}^\times / U_{P_i} \cong k^\times \times \mathbb{Z},
sending a local function g with ord_{P_i}(g) = v_i and leading coefficient
c_i(g) = (g / t_i^{v_i})(P_i) \in k^\times to (c_i(g), v_i).

In the Yamazaki-Yang description \tilde{J}(k) \cong Div^0(X, D) / div_D(K^\times):
- Given m_1, ..., m_n \in \mathbb{Z} with \sum m_i = 0, consider M = (0, (t_i^{m_i})_i).
  If \sum m_i (P_i) has finite order m in J(k), there is a modular unit f \in K^\times
  with div_Y(f) = 0 and ord_{P_i}(f) = m * m_i, so in \tilde{J}(k),
      m * M \equiv (0, (c_i(f)^{-1}, 0)_i) \in T(k) = (k^\times)^n / \Delta(k^\times).
- For any modular unit u \in K^\times with ord_{P_i}(u) = b_i (\sum b_i = 0),
  the logarithmic differential \omega = d log(u) \in \Omega^1(log D) has residues
  Res_{P_i}(\omega) = b_i. The Abel-Jacobi / residue pairing on T(k) evaluates to
      exp(\varphi(d log u)) = \prod_{i=1}^n c_i(f)^{-b_i}.
- By Weil reciprocity \prod_{i=1}^n {f, u}_{P_i} = 1 for the tame symbol
      {f, u}_{P_i} = (-1)^{a_i b_i} c_i(u)^{a_i} c_i(f)^{-b_i}  (a_i = m * m_i),
  we obtain the exact relation answering MO 315279:
      \prod_{i=1}^n c_i(f)^{-b_i} = (-1)^{\sum m m_i b_i} \prod_{i=1}^n c_i(u)^{-m m_i},
  equivalently
      (\prod_{i=1}^n c_i(f)^{-b_i})^{-1} = (-1)^{\sum m m_i b_i} \prod_{i=1}^n c_i(u)^{m m_i}.
  We also formalize uniformizer-independence of the tame symbol, uniformizer-rescaling
  covariance of both sides, scaling invariance in f and u, and multiplicativity in u
  (so a basis of modular units determines the pairing on all modular units).
-/

/-- The unit -1 in any commutative ring R. -/
def negOneUnit (R : Type*) [CommRing R] : Rˣ :=
  ⟨-1, -1, by simp, by simp⟩

/-- Local data of a modular unit g at the n cusps P_1, ..., P_n relative to fixed
uniformizers t_1, ..., t_n: leading coefficients c_i \in R^\times and orders v_i \in \mathbb{Z}
with \sum v_i = 0. -/
structure CuspidalData (R : Type*) [CommRing R] (n : Nat) where
  coeff : Fin n -> Rˣ
  ord : Fin n -> Int
  sum_ord_zero : Finset.sum Finset.univ ord = 0

/-- Rescale the uniformizers t_i |-> \lambda_i * t_i (\lambda_i \in R^\times):
the leading coefficient c_i = (g / t_i^{v_i})(P_i) transforms to c_i * \lambda_i^{-v_i}. -/
def rescaleUniformizers {R : Type*} [CommRing R] {n : Nat}
    (lam : Fin n -> Rˣ) (g : CuspidalData R n) : CuspidalData R n where
  coeff := fun i => g.coeff i * (lam i) ^ (-g.ord i)
  ord := g.ord
  sum_ord_zero := g.sum_ord_zero

/-- Scale a modular unit g |-> \alpha * g by a nonzero constant \alpha \in R^\times. -/
def scaleUnit {R : Type*} [CommRing R] {n : Nat}
    (alpha : Rˣ) (g : CuspidalData R n) : CuspidalData R n where
  coeff := fun i => alpha * g.coeff i
  ord := g.ord
  sum_ord_zero := g.sum_ord_zero

/-- Product of two modular units u_1, u_2 in CuspidalData. -/
def mulCuspidal {R : Type*} [CommRing R] {n : Nat}
    (u1 u2 : CuspidalData R n) : CuspidalData R n where
  coeff := fun i => u1.coeff i * u2.coeff i
  ord := fun i => u1.ord i + u2.ord i
  sum_ord_zero := by
    rw [Finset.sum_add_distrib, u1.sum_ord_zero, u2.sum_ord_zero, add_zero]

/-- Residue / Abel-Jacobi torus pairing <z, b> = \prod_{i=1}^n z_i^{b_i} \in R^\times
between z \in (R^\times)^n and a degree-zero residue vector b : Fin n -> \mathbb{Z}. -/
def residuePairing {R : Type*} [CommRing R] {n : Nat}
    (z : Fin n -> Rˣ) (b : Fin n -> Int) : Rˣ :=
  Finset.prod Finset.univ (fun i => (z i) ^ (b i))

/-- Local tame symbol {f, u}_{P_i} = (-1)^{a_i b_i} * c_i(u)^{a_i} * c_i(f)^{-b_i}. -/
def tameSymbol {R : Type*} [CommRing R] {n : Nat}
    (f u : CuspidalData R n) (i : Fin n) : Rˣ :=
  (negOneUnit R) ^ (f.ord i * u.ord i) * (u.coeff i) ^ (f.ord i) * (f.coeff i) ^ (-u.ord i)

/-- Global product of tame symbols \prod_{i=1}^n {f, u}_{P_i} (equals 1 by Weil reciprocity). -/
def weilProduct {R : Type*} [CommRing R] {n : Nat}
    (f u : CuspidalData R n) : Rˣ :=
  Finset.prod Finset.univ (tameSymbol f u)

/-- Torus representative of m * M in T(R) = (R^\times)^n / \Delta(R^\times) obtained by
dividing m * M = (0, (t_i^{m * m_i})) by div_D(f) = (0, (c_i(f) * t_i^{m * m_i})):
the i-th torus coordinate is c_i(f)^{-1}. -/
def torusRep {R : Type*} [CommRing R] {n : Nat} (f : CuspidalData R n) : Fin n -> Rˣ :=
  fun i => (f.coeff i)⁻¹

/-- The modular-unit leading-coefficient product \prod_{i=1}^n c_i(u)^{m * m_i} from MO 315279. -/
def modularUnitProduct {R : Type*} [CommRing R] {n : Nat}
    (m : Int) (mVec : Fin n -> Int) (u : CuspidalData R n) : Rˣ :=
  Finset.prod Finset.univ (fun i => (u.coeff i) ^ (m * mVec i))

/-- Sign factor (-1)^{\sum_i a_i b_i} arising from Weil reciprocity. -/
def reciprocitySign (R : Type*) [CommRing R] {n : Nat}
    (a b : Fin n -> Int) : Rˣ :=
  (negOneUnit R) ^ (Finset.sum Finset.univ (fun i => a i * b i))

/-- Main theorem answering MO 315279:
1. Well-definedness on T(R) = (R^\times)^n / \Delta(R^\times): the residue pairing is
   multiplicative in both arguments and invariant under diagonal scaling z |-> \alpha z
   whenever \sum b_i = 0.
2. Uniformizer independence of the local tame symbol {f, u}_{P_i} and scaling invariance
   of the global Weil product \prod_i {f, u}_{P_i} under f |-> \alpha f and u |-> \beta u.
3. Exact Abel-Jacobi / Yamazaki-Yang relation: if f is a modular unit with ord_{P_i}(f) = m * m_i
   representing m * M in T(R) via torusRep f, and Weil reciprocity weilProduct f u = 1 holds, then
     (residuePairing (torusRep f) u.ord)⁻¹ =
       reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u,
   and squaring eliminates the sign:
     (residuePairing (torusRep f) u.ord)⁻¹ ^ 2 = (modularUnitProduct m mVec u) ^ 2.
4. Covariance under uniformizer rescaling t_i |-> \lambda_i t_i: both the torus pairing
   inverse and the signed modular unit product scale by \prod_i \lambda_i^{-m * m_i * ord_{P_i}(u)},
   and both are invariant under scaling f |-> \alpha f and u |-> \beta u.
5. Multiplicativity in modular units u: the pairing on mulCuspidal u1 u2 is the product
   of the pairings on u1 and u2, so values on a basis of modular units determine all values. -/
theorem main :
    (∀ (R : Type) [CommRing R] (n : Nat) (z1 z2 : Fin n -> Rˣ) (b1 b2 : Fin n -> Int),
      residuePairing (fun i => z1 i * z2 i) b1 = residuePairing z1 b1 * residuePairing z2 b1 ∧
      residuePairing z1 (fun i => b1 i + b2 i) = residuePairing z1 b1 * residuePairing z1 b2) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (alpha : Rˣ) (z : Fin n -> Rˣ) (b : Fin n -> Int),
      Finset.sum Finset.univ b = 0 ->
      residuePairing (fun i => alpha * z i) b = residuePairing z b) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (lam : Fin n -> Rˣ) (f u : CuspidalData R n) (i : Fin n),
      tameSymbol (rescaleUniformizers lam f) (rescaleUniformizers lam u) i = tameSymbol f u i) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (alpha beta : Rˣ) (f u : CuspidalData R n),
      weilProduct (scaleUnit alpha f) (scaleUnit beta u) = weilProduct f u) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (m : Int) (mVec : Fin n -> Int)
      (f u : CuspidalData R n),
      (∀ i : Fin n, f.ord i = m * mVec i) ->
      weilProduct f u = 1 ->
      (residuePairing (torusRep f) u.ord)⁻¹ =
        reciprocitySign R (fun i => m * mVec i) u.ord * modularUnitProduct m mVec u ∧
      ((residuePairing (torusRep f) u.ord)⁻¹) ^ (2 : Nat) =
        (modularUnitProduct m mVec u) ^ (2 : Nat)) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (m : Int) (mVec : Fin n -> Int)
      (lam : Fin n -> Rˣ) (f u : CuspidalData R n),
      (∀ i : Fin n, f.ord i = m * mVec i) ->
      (residuePairing (torusRep (rescaleUniformizers lam f)) (rescaleUniformizers lam u).ord)⁻¹ =
        (residuePairing (torusRep f) u.ord)⁻¹ *
          Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i))) ∧
      modularUnitProduct m mVec (rescaleUniformizers lam u) =
        modularUnitProduct m mVec u *
          Finset.prod Finset.univ (fun i => (lam i) ^ (-(m * mVec i * u.ord i)))) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (m : Int) (mVec : Fin n -> Int)
      (alpha beta : Rˣ) (f u : CuspidalData R n),
      Finset.sum Finset.univ mVec = 0 ->
      residuePairing (torusRep (scaleUnit alpha f)) u.ord = residuePairing (torusRep f) u.ord ∧
      modularUnitProduct m mVec (scaleUnit beta u) = modularUnitProduct m mVec u) ∧
    (∀ (R : Type) [CommRing R] (n : Nat) (f u1 u2 : CuspidalData R n),
      residuePairing (torusRep f) (mulCuspidal u1 u2).ord =
        residuePairing (torusRep f) u1.ord * residuePairing (torusRep f) u2.ord) := by
  sorry

end OMA.S_mo_315279
