import Mathlib

/-!
# If you take a standard representation of a symmetric group, take an alternating tensor power of it, what groups appear as stabilizers of vectors?

Source: https://mathoverflow.net/questions/30109
Credit: @bufoproover

For each n, which groups occur, up to group isomorphism, as stabilizers of
vectors in Λ³ 𝔽₃ⁿ under permutation of the standard basis? Every coordinate
in the increasing wedge basis must be nonzero. The vector must be obtained
by wedging three vectors in ℝⁿ and replacing each real coordinate by 0, 1,
or −1 in 𝔽₃ according as it is zero, positive, or negative.

Indices run from 0 through n − 1. The three real vectors are the rows of a
matrix. A wedge coordinate is the determinant of the three selected
columns in increasing order. Using determinants on all ordered triples
accounts for the sign of reordering a wedge, so the stabilizer consists
of the permutations preserving all ordered triple signs. There is no
lower bound on n; when n < 3, the nonzero-coordinate condition is vacuous.

The source reports C₄, C₃, and Alt(4) for n = 4 and the trivial group, C₃,
and C₅ for n = 5. For individual vectors at n = 6 and n = 7 it reports
cyclic groups of orders 1, 2, 3, 5, 6 and 1, 3, respectively. These reports
are not hypotheses or restrictions on n.

The classification is given by an explicit finite search for each n.
Enumerate all 3 by n integer matrices with entries between −gridBound n
and gridBound n, inclusive. Discard a matrix if an increasing triple has
zero determinant. For each remaining matrix output the permutations that
preserve its signed determinants on all ordered triples, with composition
as the group operation. The statement says that these outputs give
exactly the requested groups up to isomorphism. The integer grid is a
recipe for computing the answer, not a restriction on the real inputs.
-/

namespace OMA.S_mo_30109

noncomputable def signedDet {R : Type*} [CommRing R] [LinearOrder R]
    {n : ℕ} (A : Matrix (Fin 3) (Fin n) R) (t : Fin 3 → Fin n) : ZMod 3 := by
  classical
  let d := (A.submatrix (id : Fin 3 → Fin 3) t).det
  exact if d = 0 then 0 else if 0 < d then 1 else -1

def noZeroCoordinates {R : Type*} [CommRing R] [LinearOrder R]
    {n : ℕ} (A : Matrix (Fin 3) (Fin n) R) : Prop :=
  ∀ t : Fin 3 → Fin n, t 0 < t 1 → t 1 < t 2 → signedDet A t ≠ 0

abbrev relabelingAction (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) ((Fin 3 → Fin n) → ZMod 3) where
  smul := fun σ χ t => χ (fun j => σ.symm (t j))
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

noncomputable def signStabilizer {n : ℕ} (χ : (Fin 3 → Fin n) → ZMod 3) :
    Subgroup (Equiv.Perm (Fin n)) :=
  letI := relabelingAction n
  MulAction.stabilizer (Equiv.Perm (Fin n)) χ

def gridBound (n : ℕ) : ℕ :=
  let numVars := 3 * n + n ^ 3 + 1
  let steps := 6 * numVars + 1
  let size : ℕ := 7 ^ numVars
  let radius := 1 + Nat.factorial size * (2 * (8 + 384 * n ^ 3) ^ steps) ^ size
  36 * (radius + 1) ^ 3

def gridMatrix {n : ℕ} (B : Fin 3 → Fin n → Fin (2 * gridBound n + 1)) :
    Matrix (Fin 3) (Fin n) ℤ :=
  fun i j => ((B i j).val : ℤ) - (gridBound n : ℤ)

noncomputable def gridStabilizers (n : ℕ) : Finset (Finset (Equiv.Perm (Fin n))) := by
  classical
  let grids : Finset (Fin 3 → Fin n → Fin (2 * gridBound n + 1)) := Finset.univ
  exact (grids.filter (fun B => noZeroCoordinates (gridMatrix B))).image
    (fun B => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ t : Fin 3 → Fin n,
        signedDet (gridMatrix B) (fun j => σ (t j)) = signedDet (gridMatrix B) t))

theorem main :
    ∀ (n : ℕ) (G : Type*) [Group G],
      (∃ A : Matrix (Fin 3) (Fin n) ℝ,
        noZeroCoordinates A ∧ Nonempty (G ≃* ↥(signStabilizer (signedDet A)))) ↔
      (∃ (H : Subgroup (Equiv.Perm (Fin n))) (S : Finset (Equiv.Perm (Fin n))),
        S ∈ gridStabilizers n ∧
          (∀ σ : Equiv.Perm (Fin n), σ ∈ H ↔ σ ∈ S) ∧
          Nonempty (G ≃* ↥H)) := by
  sorry

end OMA.S_mo_30109
