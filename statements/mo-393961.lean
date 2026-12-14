import Mathlib

/-!
# Strong contractibility of unitary group of properly infinite von Neumann algebras

Source: https://mathoverflow.net/questions/393961
Asked by Matthias Ludewig.
Credit: @evnsnclr
-/

namespace OMA.S_mo_393961

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The identity is nonzero and is equivalent to two orthogonal subprojections. -/
def IsProperlyInfinite (M : VonNeumannAlgebra H) : Prop :=
  (0 : M.toStarSubalgebra) ≠ 1 ∧
    ∃ v w : M.toStarSubalgebra, star v * v = 1 ∧ star w * w = 1 ∧ star v * w = 0

/-- The topology induced from pointwise norm convergence of bounded operators on the Hilbert space. -/
noncomputable abbrev strongUnitaryTopology (M : VonNeumannAlgebra H) :
    TopologicalSpace (unitary M.toStarSubalgebra) :=
  TopologicalSpace.induced
    (fun u : unitary M.toStarSubalgebra ↦
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        ((u.val : M.toStarSubalgebra) : H →L[ℂ] H))
    inferInstance

/--
Matthias Ludewig asks for the argument behind strong operator contractibility of the
unitary group of every properly infinite von Neumann algebra.
https://mathoverflow.net/questions/393961

The question places the von Neumann algebra on a Hilbert space. We use Mathlib's concrete
double commutant definition. The quotation says any properly infinite algebra, so the
Hilbert space is arbitrary. Separability in the next sentence pertains to the Dixmier example.
Proper infiniteness means the unit is equivalent to two orthogonal subprojections,
encoded by two isometries with orthogonal ranges. The sentence with a strict range
projection inequality supplies the nonzero unit convention. That sentence uses a single
proper isometry, which is a consequence of proper infiniteness.
The title and the sentence about strong continuity specify the strong operator topology,
meaning pointwise norm convergence on vectors.

Not stated here: the weak topology mentioned in the quotation and the auxiliary family
of partial isometries used in the proposed proof. The conclusion is the strong operator
contractibility named in the title.

Ozawa's comment gives the tensor product reduction to Dixmier's construction.
https://mathoverflow.net/questions/393961#comment1005805_393961

Controls: for d = 1, 2, 4, 8, checked the three adjoint equations for the even and odd
coordinate embeddings from dimension d to dimension 2d by exact matrix multiplication.
In dimension d + 1, checked that a sign flip on the last coordinate fixes the first d
coordinate vectors and has operator norm distance two from the identity. These checks
test the isometry equations and pointwise evaluations on finite sections.
-/
theorem main :
    ∀ M : VonNeumannAlgebra H, IsProperlyInfinite M →
      @ContractibleSpace (unitary M.toStarSubalgebra) (strongUnitaryTopology M) := by
  sorry

end OMA.S_mo_393961
