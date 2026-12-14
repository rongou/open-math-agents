import Mathlib

namespace OMA.S_mo_74007

universe u

/-- The real Hilbert space of square-summable families indexed by `Γ`. -/
abbrev HilbertL2 (Γ : Type u) := lp (fun _ : Γ => ℝ) 2

/-- The closed operator subspace obtained by completing the span of the rank-one operators. -/
noncomputable def injectiveTensor (Γ : Type u) :
    Submodule ℝ (HilbertL2 Γ →L[ℝ] HilbertL2 Γ) :=
  (Submodule.span ℝ
    (Set.range fun xy : HilbertL2 Γ × HilbertL2 Γ =>
      InnerProductSpace.rankOne ℝ xy.2 xy.1)).topologicalClosure

/-- A space is WCG if some weakly compact set has norm-dense real linear span. -/
def WeaklyCompactlyGenerated (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ K : Set E, IsCompact (toWeakSpace ℝ E '' K) ∧
    Dense (↑(Submodule.span ℝ K) : Set E)

/--
In Celeban's follow-up to https://mathoverflow.net/questions/74007, is the completed
injective tensor product of ℓ²(Γ) with itself weakly compactly generated?
The correction specifies ℓ²(Γ) for an uncountable set Γ. Both factors use this
same Γ. The comments leave the scalar field implicit. Here ℓ²(Γ) is real.

The post's notation specifies the injective tensor product of Banach spaces.
The operator model sends x ⊗ y to z ↦ ⟪x, z⟫ • y. By Riesz representation,
the injective norm of a tensor with operator T is the supremum of |⟪Tz, w⟫|
over unit-ball vectors z and w, which is the operator norm of T. Taking the
norm closure of the span gives the completed product. Compactness in the WCG
definition uses the weak topology of that subspace, and density uses its norm.

Not stated here: the general comparison and the type and cotype discussion
leave the properties open-ended. The projective WCG assertion is context for
the question about the injective product.

Numerical controls compared the maxima of ‖Tz‖ and |⟪Tz, w⟫| over both
unit directions in dimension one and 128 evenly spaced unit directions in
dimension two. For [-3], the diagonal matrix with entries 2 and -1, and the
2×2 all-ones matrix, both computations gave 3, 2, and 2, respectively.

Ruess and Werner give the general WCG result in Theorem 2.1 of
Structural properties of operator spaces, https://dml.cz/handle/10338.dmlcz/701933.
-/
theorem main :
    ∀ (Γ : Type u) [Uncountable Γ], WeaklyCompactlyGenerated (injectiveTensor Γ) := by
  sorry

end OMA.S_mo_74007
