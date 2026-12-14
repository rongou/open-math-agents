import Mathlib

/-!
# Lengths of edges of a triangulated surface

Source: https://mathoverflow.net/questions/330161

A closed connected orientable triangulated surface with genus `g` and `n + 3`
vertices has `3 * n + 3 + 6 * g` edges. Indeed, each face has three edges,
each edge is in two faces, and the Euler characteristic is `2 - 2 * g`.

The squared edge lengths are the graph's three-dimensional measurement map.
See Gortler and Thurston, "Measurement Isomorphism of Graphs",
https://arxiv.org/abs/1212.6551, and Gortler, Theran and Thurston,
"Generic Unlabeled Global Rigidity", https://doi.org/10.1017/fms.2019.16.
For each degree bound, use as columns the edge monomials whose individual
exponents are at most that bound. Substitute the squared-distance polynomials
and use all monomials occurring in the expansions as rows. Compute a
nullspace basis over the rationals. Each nonzero nullspace vector gives
an equation in ordinary lengths by doubling every edge exponent.

For a fixed triangulation, increase the degree bound and try sets of common
edges. For each edge outside a candidate set, use the matrix for that edge
together with the common edges. Look for a nullspace basis vector with a
nonzero coefficient on a monomial of positive degree in the outside edge.
The theorem guarantees that the search finds such equations for at least
`6 * g` different outside edges at some finite bound, with one common set.
-/

open scoped BigOperators

namespace OMA.S_mo_330161

abbrev Vertex (n : ℕ) := Fin 3 ⊕ Fin n
abbrev Parameter (n : ℕ) := Unit ⊕ (Fin 2 ⊕ (Fin n × Fin 3))

/-- Squared Euclidean distance in three coordinates over a commutative ring. -/
def squaredDistance {R : Type*} [CommRing R] (u v : Fin 3 → R) : R :=
  ∑ i, (u i - v i) ^ 2

/-- Place one vertex at the origin, one on the first axis, and one in the first two coordinate directions. -/
def placement {R : Type*} [CommRing R] {n : ℕ}
    (x : Parameter n → R) : Vertex n → Fin 3 → R
  | .inl i =>
    ![![0, 0, 0], ![x (.inl ()), 0, 0],
      ![x (.inr (.inl 0)), x (.inr (.inl 1)), 0]] i
  | .inr i => fun j => x (.inr (.inr (i, j)))

/-- The squared edge-length polynomials of the pinned placement. -/
noncomputable def edgePolynomial {R : Type*} [CommRing R] {n : ℕ} {E : Type*}
    (u v : E → Vertex n) (e : E) : MvPolynomial (Parameter n) R :=
  squaredDistance (placement MvPolynomial.X (u e)) (placement MvPolynomial.X (v e))

/-- The independent edges and one designated additional edge, indexed by `none`. -/
def withEdge {E R : Type*} {s : Finset E} (f : E → R) (e : E) : Option ↥s → R
  | none => f e
  | some i => f i.val

/-- The columns enumerate all edge exponents bounded componentwise by `D`. -/
def Columns (E : Type*) (D : ℕ) := E → Fin (D + 1)

noncomputable instance {E : Type*} [Fintype E] {D : ℕ} : Fintype (Columns E D) := by
  classical
  unfold Columns
  infer_instance

/-- The finitely supported exponent of a column. -/
noncomputable def columnExponent {E : Type*} [Fintype E] {D : ℕ}
    (a : Columns E D) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

/-- Rows are the monomials appearing in the expansions of the columns. -/
noncomputable def coefficientRows {E A : Type*} [Fintype E]
    (F : E → MvPolynomial A ℚ) (D : ℕ) : Finset (A →₀ ℕ) := by
  classical
  exact Finset.univ.biUnion fun a : Columns E D =>
    (MvPolynomial.aeval F (MvPolynomial.monomial (columnExponent a) (1 : ℚ))).support

/-- Entry `(r,a)` is the coefficient in row `r` after substituting column `a`. -/
noncomputable def coefficientMatrix {E A : Type*} [Fintype E]
    (F : E → MvPolynomial A ℚ) (D : ℕ) : Matrix ↥(coefficientRows F D) (Columns E D) ℚ :=
  fun r a => MvPolynomial.coeff r.val
    (MvPolynomial.aeval F (MvPolynomial.monomial (columnExponent a) (1 : ℚ)))

/-- Read a column vector as a polynomial with the given exponents. -/
noncomputable def polynomialFromColumns {E I : Type*} [Fintype I]
    (exponent : I → E →₀ ℕ) (c : I → ℚ) : MvPolynomial E ℚ :=
  ∑ a, MvPolynomial.monomial (exponent a) (c a)

/-- Read a column vector as a polynomial in squared lengths. -/
noncomputable def squaredEquation {E : Type*} [Fintype E] {D : ℕ}
    (c : Columns E D → ℚ) : MvPolynomial E ℚ :=
  polynomialFromColumns columnExponent c

/-- Read a column vector as a polynomial in ordinary lengths. -/
noncomputable def lengthEquation {E : Type*} [Fintype E] {D : ℕ}
    (c : Columns E D → ℚ) : MvPolynomial E ℚ :=
  polynomialFromColumns (fun a => columnExponent a + columnExponent a) c

/-- Ordinary Euclidean distance between placed endpoints. -/
noncomputable def edgeLength {n : ℕ} {E : Type*} (u v : E → Vertex n)
    (p : Vertex n → Fin 3 → ℝ) (e : E) : ℝ :=
  Real.sqrt (squaredDistance (p (u e)) (p (v e)))

/-- The finite coefficient matrix detects substitution identities. Its nonzero
nullspace vectors give nonzero equations in ordinary edge lengths. There is
one degree bound and one common set of edges for which the construction gives
an equation with a positive exponent of each outside edge, with at least
`6 * g` outside edges. The two incidence identities are those of a closed
connected orientable triangulated surface of genus `g`. -/
theorem main :
    ∀ (n g m t : ℕ) (u v : Fin m → Vertex n),
      3 * t = 2 * m →
      ((n : ℤ) + 3 - m + t = 2 - 2 * (g : ℤ)) →
      (∀ P : MvPolynomial (Fin m) ℝ,
        MvPolynomial.aeval (edgePolynomial (R := ℝ) u v) P = 0 ↔
          ∀ p : Vertex n → Fin 3 → ℝ,
            MvPolynomial.eval (fun e => squaredDistance (p (u e)) (p (v e))) P = 0) ∧
      (∀ (E : Type) [Fintype E] (a b : E → Vertex n) (D : ℕ) (c : Columns E D → ℚ),
        let F := edgePolynomial (R := ℚ) a b
        (Matrix.mulVec (coefficientMatrix F D) c = 0 ↔
          MvPolynomial.aeval F (squaredEquation c) = 0) ∧
        (Matrix.mulVec (coefficientMatrix F D) c = 0 → c ≠ 0 →
          lengthEquation c ≠ 0 ∧
          ∀ p : Vertex n → Fin 3 → ℝ,
            MvPolynomial.aeval (edgeLength a b p) (lengthEquation c) = 0)) ∧
      ∃ s : Finset (Fin m), 6 * g ≤ (Finset.univ \ s).card ∧
        AlgebraicIndependent ℚ (fun i : ↥s => edgePolynomial (R := ℚ) u v i.val) ∧
        ∃ D : ℕ, ∀ e ∉ s, ∃ c : Columns (Option ↥s) D → ℚ,
          Matrix.mulVec (coefficientMatrix (withEdge (edgePolynomial (R := ℚ) u v) e) D) c = 0 ∧
          lengthEquation c ≠ 0 ∧
          (∃ a : Option ↥s →₀ ℕ, a none ≠ 0 ∧
            MvPolynomial.coeff a (lengthEquation c) ≠ 0) ∧
          ∀ p : Vertex n → Fin 3 → ℝ,
            MvPolynomial.aeval (withEdge (edgeLength u v p) e) (lengthEquation c) = 0 := by
  sorry

end OMA.S_mo_330161
