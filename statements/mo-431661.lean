import Mathlib

/-!
# The embedding of a Banach lattice in an ultrapower

Source: https://mathoverflow.net/questions/431661 (M.González, 2022-10-03; CC BY-SA).
Credit: @Toolbloxindex

For a Banach lattice, the question asks whether one can extend the constant-family embedding into a suitable ultrapower to an embedding of the bidual that preserves and reflects order. Is it possible to find $I_0$ and $\mathcal{U}_0$ so that the order in $E_{\mathcal{U}_0}$ induces through $E^{**}\to E_{\mathcal{U}_0}$ the order in $E^{**}$?

Conventions: Banach lattices are real complete normed vector lattices with solid norm, using Mathlib's NormedAddCommGroup, NormedSpace over ℝ, Lattice, IsOrderedAddMonoid, PosSMulMono, HasSolidNorm and CompleteSpace. The lattice and the existential index type range over the same arbitrary universe. A non-trivial Ultrafilter contains no singleton. The index type has the discrete topology, so BoundedContinuousFunction gives all norm-bounded families. Quot identifies families whose difference tends to zero in norm along the ultrafilter. The quotient norm is the ultrafilter limit of the coordinate norms. Ultrapower order is tested by the norm-nullness of the positive part of the coordinate difference. Both duals are Mathlib continuous duals (StrongDual), and the bidual order tests against positive continuous linear functionals. An embedding is a linear Banach-space embedding, expressed by positive lower and upper norm bounds. Its restriction along Mathlib's canonical bidual map agrees with the constant-family map.

Not stated here: the general Banach-space ultrapower extension theorem, the Banach lattice structure of ultrapowers, the order embedding of the original lattice into every ultrapower, or an order-sensitive principle of local reflexivity.
-/

open Filter Topology

universe u

namespace OMA.S_mo_431661

/-- Bounded families, as bounded continuous functions from the index type with its discrete topology. -/
abbrev BoundedFamily (I E : Type u) [PseudoMetricSpace E] :=
  @BoundedContinuousFunction I E ⊥ _

variable {I E : Type u} [NormedAddCommGroup E]

/-- The norms of this family's coordinates tend to zero along the ultrafilter. -/
def NormNull (U : Ultrafilter I) (f : BoundedFamily I E) : Prop :=
  Tendsto (fun i => ‖f i‖) (U : Filter I) (𝓝 0)

/-- The quotient of bounded families by differences that are norm-null along the ultrafilter. -/
def Ultrapower (U : Ultrafilter I) (E : Type u) [NormedAddCommGroup E] :=
  Quot (fun f g : BoundedFamily I E => NormNull U (f - g))

/-- The class of a bounded family in the ultrapower. -/
def classOf (U : Ultrafilter I) (f : BoundedFamily I E) : Ultrapower U E :=
  Quot.mk _ f

/-- The class of the constant family with value `x`. -/
def diagonal (U : Ultrafilter I) (x : E) : Ultrapower U E :=
  classOf U (@BoundedContinuousFunction.const I E ⊥ _ x)

/-- The quotient norm equals the ultrafilter limit of the norms of any representative. -/
def HasUltrapowerNorm (U : Ultrafilter I) (x : Ultrapower U E) (r : ℝ) : Prop :=
  ∃ f : BoundedFamily I E, x = classOf U f ∧
    Tendsto (fun i => ‖f i‖) (U : Filter I) (𝓝 r)

/-- Ultrapower order, using the norm-nullness of the positive part of the coordinate differences. -/
def UltrapowerLE [Lattice E] (U : Ultrafilter I) (x y : Ultrapower U E) : Prop :=
  ∃ f g : BoundedFamily I E, x = classOf U f ∧ y = classOf U g ∧
    Tendsto (fun i => ‖(f i - g i) ⊔ 0‖) (U : Filter I) (𝓝 0)

/-- The canonical order on the continuous bidual, obtained by testing on positive functionals. -/
def BidualLE [Preorder E] [NormedSpace ℝ E]
    (ξ η : StrongDual ℝ (StrongDual ℝ E)) : Prop :=
  ∀ φ : StrongDual ℝ E, ((∀ x : E, (0 ≤ x → 0 ≤ φ x)) → ξ φ ≤ η φ)

theorem main :
    ∀ (E : Type u) [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
        [NormedSpace ℝ E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E],
      ∃ (I : Type u) (U : Ultrafilter I),
        (∀ i : I, ({i} : Set I) ∉ (U : Filter I)) ∧
        ∃ j : StrongDual ℝ (StrongDual ℝ E) → Ultrapower U E,
          (∀ x : E, j (NormedSpace.inclusionInDoubleDual ℝ E x) = diagonal U x) ∧
          (∀ ξ η (f g : BoundedFamily I E),
            (j ξ = classOf U f ∧ j η = classOf U g → j (ξ + η) = classOf U (f + g))) ∧
          (∀ (a : ℝ) ξ (f : BoundedFamily I E),
            (j ξ = classOf U f → j (a • ξ) = classOf U (a • f))) ∧
          (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ξ,
            ∃ r : ℝ, HasUltrapowerNorm U (j ξ) r ∧ c * ‖ξ‖ ≤ r ∧ r ≤ C * ‖ξ‖) ∧
          (∀ ξ η, (UltrapowerLE U (j ξ) (j η) ↔ BidualLE ξ η)) := by sorry

end OMA.S_mo_431661
