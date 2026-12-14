import Mathlib.Logic.Equiv.Defs

/-!
# MO-370535: When Is an Algebra Derived Indecomposable?

Formalizes the Grothendieck-Euler Cartan lattice (rank, Cartan matrix C, inverse
Cartan matrix C^{-1}) of a finite-dimensional algebra of finite global dimension,
its Coxeter transformation Phi = -C^{-1} C^T and Coxeter trace, Kronecker tensor
products L_1 (x) L_2, and Grothendieck-Euler isometries (derived invariants):
1. Derived invariance under Euler isometry:
   - Invariance of simple count (rank L_1 = rank L_2),
   - Serre-Coxeter adjunction C * Phi = -C^T and conjugacy P^{-1} * Phi_1 * P = Phi_2,
   - Invariance of the Coxeter trace tr(Phi_1) = tr(Phi_2).
2. Tensor product laws (Happel-Lenzing):
   - (L_1 (x) L_2).rank = L_1.rank * L_2.rank,
   - Phi_{L_1 (x) L_2} = -(Phi_{L_1} (x) Phi_{L_2}),
   - tr(Phi_{L_1 (x) L_2}) = -tr(Phi_{L_1}) * tr(Phi_{L_2}).
3. Derived indecomposability criterion and concrete quiver witnesses:
   - Prime-rank criterion: any Cartan lattice of prime rank is derived indecomposable,
   - Coxeter-trace factorization necessary condition for tensor decomposability,
   - Explicit derived-indecomposable quiver witnesses A_2 (rank 2) and A_3 (rank 3),
   - Explicit derived-decomposable witness D_4 ~= A_2 (x) A_2 via an explicit GL_4(Z)
     tilting isometry matrix P with P^T C_{D_4} P = C_{A_2 (x) A_2}.
-/

namespace OMA.S_mo_370535

/-- Recursive finite sum of integer-valued functions on Fin n. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f =>
      finSum (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨k, Nat.lt_succ_self k⟩

/-- Kronecker delta on Fin n as an integer. -/
def kronDelta {n : Nat} (i j : Fin n) : Int :=
  if i.val = j.val then 1 else 0

/-- Matrix product over Int for rectangular Fin-indexed matrices. -/
def matMul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int)
    (i : Fin m) (j : Fin n) : Int :=
  finSum (fun t : Fin k => A i t * B t j)

/-- Matrix transpose. -/
def matTranspose {m n : Nat} (A : Fin m → Fin n → Int) (i : Fin n) (j : Fin m) : Int :=
  A j i

/-- Matrix trace. -/
def matTrace {n : Nat} (A : Fin n → Fin n → Int) : Int :=
  finSum (fun i : Fin n => A i i)

/-- Primality predicate on Nat (n >= 2 with no nontrivial factorization). -/
def IsPrimeNat (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ a b : Nat, a * b = n → a = 1 ∨ b = 1

/-- Grothendieck-Euler Cartan lattice of a finite-dimensional algebra of finite global
    dimension: rank n = number of simples, Cartan matrix C, and integer inverse C^{-1}. -/
structure CartanLattice where
  rank : Nat
  cartan : Fin rank → Fin rank → Int
  cartanInv : Fin rank → Fin rank → Int
  mul_inv : ∀ i j : Fin rank, matMul cartan cartanInv i j = kronDelta i j
  inv_mul : ∀ i j : Fin rank, matMul cartanInv cartan i j = kronDelta i j

/-- Coxeter matrix Phi_L = -C^{-1} * C^T. -/
def coxeterMat (L : CartanLattice) (i j : Fin L.rank) : Int :=
  -(matMul L.cartanInv (matTranspose L.cartan) i j)

/-- Coxeter trace tr(Phi_L). -/
def coxeterTrace (L : CartanLattice) : Int :=
  matTrace (coxeterMat L)

/-- Canonical first-factor index for Fin (m * n) when n > 0. -/
def prodFst {m n : Nat} (hn : 0 < n) (k : Fin (m * n)) : Fin m :=
  ⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩

/-- Canonical second-factor index for Fin (m * n) when n > 0. -/
def prodSnd {m n : Nat} (hn : 0 < n) (k : Fin (m * n)) : Fin n :=
  ⟨k.val % n, Nat.mod_lt k.val hn⟩

/-- Kronecker product of two integer matrices when the second factor has positive rank. -/
def kronMat {m n : Nat} (hn : 0 < n)
    (A : Fin m → Fin m → Int) (B : Fin n → Fin n → Int)
    (i j : Fin (m * n)) : Int :=
  A (prodFst hn i) (prodFst hn j) * B (prodSnd hn i) (prodSnd hn j)

/-- Grothendieck-Euler isometry between two Cartan lattices (the decategorified invariant
    of a derived equivalence D^b(A_1) ~= D^b(A_2)): an invertible integer matrix P with
    P^T * C_1 * P = C_2. -/
structure EulerIsometry (L1 L2 : CartanLattice) where
  mat : Fin L1.rank → Fin L2.rank → Int
  inv : Fin L2.rank → Fin L1.rank → Int
  mul_inv : ∀ i j : Fin L1.rank, matMul mat inv i j = kronDelta i j
  inv_mul : ∀ i j : Fin L2.rank, matMul inv mat i j = kronDelta i j
  preserves_cartan : ∀ i j : Fin L2.rank,
    matMul (matMul (matTranspose mat) L1.cartan) mat i j = L2.cartan i j

/-- Tensor product of Cartan lattices (with positive second factor rank). -/
def IsTensorProduct (L L1 L2 : CartanLattice) (h2 : 0 < L2.rank) : Prop :=
  ∃ eqRank : L.rank = L1.rank * L2.rank,
    ∀ i j : Fin (L1.rank * L2.rank),
      L.cartan ⟨i.val, eqRank.symm ▸ i.isLt⟩ ⟨j.val, eqRank.symm ▸ j.isLt⟩ =
      kronMat h2 L1.cartan L2.cartan i j

/-- A Cartan lattice L is derived tensor decomposable if it admits an Euler isometry to
    a nontrivial tensor product L1 (x) L2 (with L1.rank >= 2 and L2.rank >= 2). -/
def IsDerivedTensorDecomposable (L : CartanLattice) : Prop :=
  ∃ (L1 L2 T : CartanLattice) (h2 : 0 < L2.rank),
    2 ≤ L1.rank ∧ 2 ≤ L2.rank ∧
    IsTensorProduct T L1 L2 h2 ∧
    Nonempty (EulerIsometry L T)

/-- A Cartan lattice L is derived indecomposable if it is not derived tensor decomposable. -/
def IsDerivedIndecomposable (L : CartanLattice) : Prop :=
  ¬ IsDerivedTensorDecomposable L

/-- Cartan matrix of linear quiver A_2 (0 -> 1). -/
def cartanA2 (i j : Fin 2) : Int :=
  if i.val ≤ j.val then 1 else 0

/-- Cartan matrix of linear quiver A_3 (0 -> 1 -> 2). -/
def cartanA3 (i j : Fin 3) : Int :=
  if i.val ≤ j.val then 1 else 0

/-- Cartan matrix of star quiver D_4 (center 0 with arrows 0 -> 1, 0 -> 2, 0 -> 3). -/
def cartanD4 (i j : Fin 4) : Int :=
  if i.val = j.val ∨ i.val = 0 then 1 else 0

/-- Main theorem for MO-370535:
    1. Derived invariance: EulerIsometry preserves rank, satisfies the Serre-Coxeter
       adjunction C * Phi = -C^T, conjugates Coxeter matrices P^{-1} Phi_1 P = Phi_2,
       and preserves the Coxeter trace.
    2. Tensor product existence and Happel-Lenzing laws: for any L1, L2 with L2.rank > 0,
       there exists a canonical tensor CartanLattice T with rank = L1.rank * L2.rank,
       Phi_T = -(Phi_1 (x) Phi_2), and tr(Phi_T) = -tr(Phi_1) * tr(Phi_2).
    3. Prime-rank derived indecomposability criterion and Coxeter-trace factorization
       obstruction for derived tensor decomposability.
    4. Concrete quiver witnesses from MO-370535:
       - A_2 (rank 2) and A_3 (rank 3) are derived indecomposable with Coxeter trace -1;
       - D_4 (rank 4) is derived tensor decomposable via an explicit Euler isometry
         D_4 ~= A_2 (x) A_2 with Coxeter trace -1. -/
theorem main :
    (∀ (L1 L2 : CartanLattice) (e : EulerIsometry L1 L2),
      L1.rank = L2.rank ∧
      (∀ i j : Fin L1.rank,
        matMul L1.cartan (coxeterMat L1) i j = -(matTranspose L1.cartan i j)) ∧
      (∀ i j : Fin L2.rank,
        matMul (matMul e.inv (coxeterMat L1)) e.mat i j = coxeterMat L2 i j) ∧
      coxeterTrace L1 = coxeterTrace L2) ∧
    (∀ (L1 L2 : CartanLattice) (h2 : 0 < L2.rank),
      ∃ T : CartanLattice,
        IsTensorProduct T L1 L2 h2 ∧
        ∃ eqRank : T.rank = L1.rank * L2.rank,
          (∀ i j : Fin (L1.rank * L2.rank),
            coxeterMat T ⟨i.val, eqRank.symm ▸ i.isLt⟩ ⟨j.val, eqRank.symm ▸ j.isLt⟩ =
            -(kronMat h2 (coxeterMat L1) (coxeterMat L2) i j)) ∧
          coxeterTrace T = -(coxeterTrace L1 * coxeterTrace L2)) ∧
    (∀ L : CartanLattice, IsPrimeNat L.rank → IsDerivedIndecomposable L) ∧
    (∀ L : CartanLattice, IsDerivedTensorDecomposable L →
      ∃ L1 L2 : CartanLattice,
        2 ≤ L1.rank ∧ 2 ≤ L2.rank ∧
        L.rank = L1.rank * L2.rank ∧
        coxeterTrace L = -(coxeterTrace L1 * coxeterTrace L2)) ∧
    (∃ (LA2 LA3 LD4 : CartanLattice),
      (∃ h2 : LA2.rank = 2, ∀ i j : Fin 2,
        LA2.cartan ⟨i.val, h2.symm ▸ i.isLt⟩ ⟨j.val, h2.symm ▸ j.isLt⟩ = cartanA2 i j) ∧
      (∃ h3 : LA3.rank = 3, ∀ i j : Fin 3,
        LA3.cartan ⟨i.val, h3.symm ▸ i.isLt⟩ ⟨j.val, h3.symm ▸ j.isLt⟩ = cartanA3 i j) ∧
      (∃ h4 : LD4.rank = 4, ∀ i j : Fin 4,
        LD4.cartan ⟨i.val, h4.symm ▸ i.isLt⟩ ⟨j.val, h4.symm ▸ j.isLt⟩ = cartanD4 i j) ∧
      IsDerivedIndecomposable LA2 ∧
      IsDerivedIndecomposable LA3 ∧
      IsDerivedTensorDecomposable LD4 ∧
      coxeterTrace LA2 = -1 ∧
      coxeterTrace LA3 = -1 ∧
      coxeterTrace LD4 = -1) := by
  sorry

end OMA.S_mo_370535
