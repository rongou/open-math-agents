import Mathlib

/-!
# Bound on the fundamental region of a sublattice of a Niemeier Lattice

Source: https://mathoverflow.net/questions/269090
Credit: @bufoproover

For a given Niemeier lattice, what is the least covolume of a primitive
rank-18 sublattice W containing no roots?

The ambient lattice is fixed before minimizing. In an integral basis its
Gram matrix G is positive definite over ℝ, has determinant 1, and assigns
even squared norm to every integral vector. This convention includes the
Leech lattice. Ambient coordinates run from 0 to 23, and basis indices for
W run from 0 to 17. Primitivity means that the ambient quotient by W is
torsion-free. A root is a vector of squared norm 2; only W is required to
contain no roots. The size of a fundamental region is its volume in the real
span of W, so the requested covolume is the square root of the least
restricted Gram determinant.

The statement gives an exact finite formula for that determinant from G.
Let S be one plus the sum of the absolute diagonal entries of the adjugate
of G, and put R = 2S. Every root has coordinates in the inclusive interval
[-R, R]. For t = 2R + 1, the columns e_j - t^j e_0 for j from 1 to 18 give
a primitive sublattice in the kernel of the functional with coefficients
1, t, ..., t^23, which does not vanish on any root. Its Gram determinant U
is the initial upper bound.

The formula tests integer matrices with 24 rows and 18 columns and entries
in the inclusive interval [-U*S^18, U*S^18]. This box suffices because the
squared absolute value of each maximal minor of a basis matrix of Gram
determinant at most U is at most U*S^18, by Gram determinant comparison and
Cauchy–Binet. Multiplying the basis matrix by the adjugate of any nonsingular
maximal row submatrix gives a matrix of the same rational column span whose
entries are such minors up to sign. For each full-rank candidate, adjoining
each root as a column tests whether its rational span contains a root. The
Gram determinant of its saturation is the column Gram determinant divided
by the square of the gcd of the absolute maximal minors. The formula takes
the least of these values and U. The theorem asserts both attainment and
optimality among all admissible W in the given ambient lattice.
-/

namespace OMA.S_mo_269090

open scoped BigOperators Matrix

abbrev AmbientGram := Matrix (Fin 24) (Fin 24) ℤ

def IsNiemeierGram (G : AmbientGram) : Prop :=
  (G.map (fun z : ℤ => (z : ℝ))).PosDef ∧
    G.det = 1 ∧
    ∀ x : Fin 24 → ℤ, Even (Matrix.toBilin' G x x)

def admissibleDeterminants (G : AmbientGram) : Set ℤ :=
  {d |
    ∃ (W : Submodule ℤ (Fin 24 → ℤ)) (b : Module.Basis (Fin 18) ℤ W),
      Module.IsTorsionFree ℤ ((Fin 24 → ℤ) ⧸ W) ∧
      (∀ x : W, Matrix.toBilin' G (W.subtype x) (W.subtype x) ≠ 2) ∧
      (LinearMap.BilinForm.toMatrixAux (fun i : Fin 18 => W.subtype (b i))
        (Matrix.toBilin' G)).det = d}

noncomputable def inverseTraceBound (G : AmbientGram) : ℕ :=
  1 + (∑ i : Fin 24, (G.adjugate i i).natAbs)

noncomputable def rootBound (G : AmbientGram) : ℕ :=
  2 * inverseTraceBound G

noncomputable def initialColumns (G : AmbientGram) : Matrix (Fin 24) (Fin 18) ℤ :=
  let t : ℤ := ((2 * rootBound G + 1 : ℕ) : ℤ)
  Matrix.of fun i j =>
    if i.val = 0 then -(t ^ (j.val + 1))
    else if i.val = j.val + 1 then 1 else 0

noncomputable def columnGramDet {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : AmbientGram) (B : Matrix (Fin 24) ι ℤ) : ℤ :=
  (B.transpose * G * B).det

noncomputable def maximalMinorGcd (B : Matrix (Fin 24) (Fin 18) ℤ) : ℕ :=
  (Finset.univ : Finset (Fin 18 → Fin 24)).gcd
    (fun s => (B.submatrix s (id : Fin 18 → Fin 18)).det.natAbs)

noncomputable def candidateDet (G : AmbientGram) (U : ℕ)
    (B : Matrix (Fin 24) (Fin 18) ℤ) : ℕ :=
  let R := rootBound G
  let d := columnGramDet G B
  let bad := (Finset.univ : Finset (Fin 24 → Fin (2 * R + 1))).filter fun r =>
    let x : Fin 24 → ℤ := fun i => ((r i).val : ℤ) - (R : ℤ)
    let extended : Matrix (Fin 24) (Option (Fin 18)) ℤ :=
      Matrix.of fun i j =>
        match j with
        | none => x i
        | some k => B i k
    Matrix.toBilin' G x x = 2 ∧ columnGramDet G extended = 0
  if 0 < d ∧ bad.card = 0 then d.natAbs / (maximalMinorGcd B) ^ 2 else U

noncomputable def minimumGramDet (G : AmbientGram) : ℕ :=
  let U := (columnGramDet G (initialColumns G)).natAbs
  let C := U * (inverseTraceBound G) ^ 18
  let D := (Finset.univ : Finset (Fin 24 → Fin 18 → Fin (2 * C + 1))).image
    (fun a => candidateDet G U (Matrix.of fun i j => ((a i j).val : ℤ) - (C : ℤ)))
  (insert U D).min' ⟨U, Finset.mem_insert_self U D⟩

theorem main :
    ∀ G : AmbientGram,
      IsNiemeierGram G → IsLeast (admissibleDeterminants G) (minimumGramDet G : ℤ) := by
  sorry

end OMA.S_mo_269090
