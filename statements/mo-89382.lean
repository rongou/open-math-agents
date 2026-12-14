import Mathlib

/-!
# Spaces of projections

Source: https://mathoverflow.net/questions/89382
Asker: Ulrich Pennig
Credit: @evnsnclr

Does the inclusion of the identity-only groupoid into the groupoid of compact
projections and conjugating unitaries induce a homotopy equivalence on classifying spaces?

The opening sentence specifies a separable infinite-dimensional Hilbert space.
We use a complex Hilbert space, as indicated by the question's use of U(H) and BU(n).
A projection in the compact operators is a self-adjoint idempotent compact bounded
operator. Both projections and unitaries carry the subspace operator-norm topology,
in line with the question's compact-operator setting and the comment invoking
Kuiper's theorem. The zero projection is included.

The question says the classifying space of the identity-only groupoid reproduces
the projection space. We accordingly use ordinary geometric realization of the
topological nerve, with both face and degeneracy identifications. A nerve simplex
records the projections at its vertices and the composed conjugating unitary for
each forward pair of vertices. These data carry the subspace topology of the
finite product of projection and unitary spaces. The realization carries the
quotient topology, and the inclusion sends each projection to its zero-simplex.

Not stated here: the weak version mentioned parenthetically follows from the
homotopy-equivalence version. The preliminary descriptions in terms of BU(n)
and Morita equivalence are background for the question.

Controls: checked a rank-one example with exact 2 by 2 matrices and rational weights.
Verified both edge endpoints, the identity degeneracy, and the middle face
against the composite of a rotation and a reflection. At rank zero the simplices still retain all unitary arrows.
-/

namespace OMA.S_mo_89382

universe u

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Operator := H →L[ℂ] H

abbrev Projection :=
  {p : Operator H // IsCompactOperator p ∧ star p = p ∧ p * p = p}

abbrev UnitaryOperator := ↥(unitary (Operator H))

/-- The vertices and the composite arrows of a simplex of the topological nerve. -/
abbrev NerveSimplex (n : ℕ) :=
  {s : (Fin (n + 1) → Projection H) × (Fin (n + 1) → Fin (n + 1) → UnitaryOperator H) //
    (∀ i j, j ≤ i → s.2 i j = 1) ∧
    (∀ i j, i ≤ j →
      (s.2 i j : Operator H) * (s.1 i : Operator H) * star (s.2 i j : Operator H) =
        (s.1 j : Operator H)) ∧
    (∀ i j k, i ≤ j → j ≤ k → s.2 j k * s.2 i j = s.2 i k)}

def restrictSimplex {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
    (s : NerveSimplex H n) : NerveSimplex H m :=
  ⟨(fun i => s.val.1 (a i), fun i j => s.val.2 (a i) (a j)),
    fun i j h => s.property.1 (a i) (a j) (a.monotone h),
    fun i j h => s.property.2.1 (a i) (a j) (a.monotone h),
    fun i j k hij hjk => s.property.2.2 (a i) (a j) (a k) (a.monotone hij) (a.monotone hjk)⟩

abbrev RealizationPieces :=
  Σ n : ℕ, NerveSimplex H n × stdSimplex ℝ (Fin (n + 1))

inductive RealizationRel : RealizationPieces H → RealizationPieces H → Prop
  | glue {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1))
      (s : NerveSimplex H n) (t : stdSimplex ℝ (Fin (m + 1))) :
      RealizationRel ⟨m, restrictSimplex H a s, t⟩
        ⟨n, s, stdSimplex.map a t⟩

abbrev ClassifyingSpace := Quot (RealizationRel H)

noncomputable def vertexSimplex (p : Projection H) : NerveSimplex H 0 :=
  ⟨(fun _ => p, fun _ _ => 1), by simp⟩

noncomputable def inclusion : C(Projection H, ClassifyingSpace H) where
  toFun p := Quot.mk _ ⟨0, vertexSimplex H p, stdSimplex.vertex 0⟩
  continuous_toFun := by
    apply continuous_quot_mk.comp
    apply continuous_sigmaMk.comp
    refine Continuous.prodMk ?_ continuous_const
    apply Continuous.subtype_mk
    exact (continuous_pi fun _ => continuous_id).prodMk continuous_const

theorem main :
    ∀ [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
      ∃ e : ContinuousMap.HomotopyEquiv (Projection H) (ClassifyingSpace H),
        e.toFun = inclusion H := by
  sorry

end OMA.S_mo_89382
