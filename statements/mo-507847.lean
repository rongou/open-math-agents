import Mathlib

namespace OMA.S_mo_507847

open scoped TensorProduct

universe u v

abbrev Mat₂ (S : Type u) := Matrix (Fin 2) (Fin 2) S

abbrev GL₂ (S : Type u) [CommRing S] := Matrix.GeneralLinearGroup (Fin 2) S

def MatrixArrow {S : Type u} [CommRing S] (m n : Mat₂ S) :=
  {g : GL₂ S // (g : Mat₂ S) * m = n}

def BundleArrow {S : Type u} [CommRing S] (m n : Mat₂ S) :=
  {e : (Fin 2 → S) ≃ₗ[S] (Fin 2 → S) // ∀ j, e (m.col j) = n.col j}

def matrixToBundleArrow {S : Type u} [CommRing S] {m n : Mat₂ S}
    (g : MatrixArrow m n) : BundleArrow m n :=
  ⟨(Matrix.GeneralLinearGroup.toLin g.val).toLinearEquiv, by
    intro j
    change (Matrix.GeneralLinearGroup.toLin g.val).val (m.col j) = n.col j
    rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]
    rw [← Matrix.mulVec_single_one m j, Matrix.mulVec_mulVec, g.property,
      Matrix.mulVec_single_one]⟩

def LocallyFreeRankTwo (S : Type u) [CommRing S] (E : Type v)
    [AddCommGroup E] [Module S E] : Prop :=
  ∀ p : PrimeSpectrum S, ∃ s : S, s ∉ p.asIdeal ∧
    Nonempty ((Localization.Away s ⊗[S] E) ≃ₗ[Localization.Away s]
      (Fin 2 → Localization.Away s))

def IsLocallyRepresented {R : Type u} [CommRing R] (E : Type v)
    [AddCommGroup E] [Module (DualNumber R) E] (sections : Fin 2 → E) : Prop :=
  ∀ p : PrimeSpectrum R, ∃ r : R, r ∉ p.asIdeal ∧
    letI S := Localization.Away (algebraMap R (DualNumber R) r)
    ∃ (m : Mat₂ S) (e : (Fin 2 → S) ≃ₗ[S] (S ⊗[DualNumber R] E)),
      ∀ j, e (m.col j) = (1 : S) ⊗ₜ[DualNumber R] sections j

/--
Mike, https://mathoverflow.net/questions/507847

The mapping stack from the complex dual-number scheme to the stack of
rank-two bundles with two ordered sections is the quotient of the
dual-number matrix scheme by the dual-number general linear group.

The opening sentence fixing $k=\mathbb{C}$ gives the base. The displayed
definition of $X$ gives the test ring `DualNumber R` for each affine complex
test scheme Spec R. The identification of Mat₂ with affine four-space
and the displayed bracket quotient are read as schemes and a quotient stack:
their functors of points use matrices and invertible matrices over
`DualNumber R`. The left multiplication specified in the question sends
each column to its image under the corresponding linear automorphism.
Consequently the target quotient classifies rank-two bundles with two
ordered sections, with the trivial bundle and its two columns given by a
matrix.

The two clauses give the quotient presentation on the affine site: the
canonical map identifies the arrows between matrix representatives, and
every bundle with its sections comes locally from a matrix. Basic opens
of Spec R suffice here because the square-zero thickening has the same
underlying topological space, with every basic open upstairs the pullback
of a basic open downstairs. This is the usual quotient stack presentation
criterion (https://stacks.math.columbia.edu/tag/046R).

For the control calculation, the constant and ε coefficients obtained by
applying $A+B\epsilon$ to each column agreed with $Aa$ and $Ab+Ba$ for
$a+b\epsilon$ equal to zero, the identity, ε times the identity, and a
mixed matrix with both coefficients nonzero. The test used the rows
$(1,2),(0,1)$ for $A$ and $(2,-1),(3,0)$ for $B$. The mixed matrix used
rows $(0,1),(3,0)$ for $a$ and $(2,1),(0,-1)$ for $b$.

Not stated here: the follow-up asks for an unspecified presentation after
replacing $X$ by its μ₂ quotient.
-/
theorem main :
    ∀ (R : Type u) [CommRing R] [Algebra ℂ R],
      (∀ m n : Mat₂ (DualNumber R),
        Function.Bijective (matrixToBundleArrow (m := m) (n := n))) ∧
      (∀ (E : Type v) [AddCommGroup E] [Module (DualNumber R) E],
        LocallyFreeRankTwo (DualNumber R) E →
        ∀ sections : Fin 2 → E, IsLocallyRepresented (R := R) E sections) := by
  sorry

end OMA.S_mo_507847
