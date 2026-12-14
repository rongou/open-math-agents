import Mathlib.Analysis.Complex.Circle

/-!
# Compactness of the Pontryagin dual of a discrete abelian group

Source: https://mathoverflow.net/questions/335036 (comment on the question:
"the dual of a discrete abelian group (such as ℚ or ℚ/ℤ) is compact").

For any additive abelian group `G` (viewed as a discrete group), its Pontryagin
dual `Hom(G, S¹)` is realized as the subset
`charSet G := {f : G → Circle | f 0 = 1 ∧ ∀ x y : G, f (x + y) = f x * f y}`
of the product space `G → Circle` equipped with the product topology (topology
of pointwise convergence). We prove that `charSet G` is closed and compact in
`G → Circle`, hence `CompactSpace (charSet G)` and `T2Space (charSet G)`.

Credit: @yhay81

Not stated: `L²` Poisson summation formula on locally compact abelian groups,
connectedness of the dual of `ℚ`, or Pontryagin duality for `ℚ` and `ℚ/ℤ`.
-/

namespace OMA.S_mo_335036

/-- The set of characters `G → Circle` of an additive abelian group `G`. -/
def charSet (G : Type) [AddCommGroup G] : Set (G → Circle) :=
  {f | f 0 = 1 ∧ ∀ x y : G, f (x + y) = f x * f y}

/-- The Pontryagin dual `charSet G` of any discrete additive abelian group `G`
is a closed, compact, Hausdorff subspace of `G → Circle`. -/
theorem main :
    ∀ (G : Type) [AddCommGroup G],
      IsClosed (charSet G) ∧
      IsCompact (charSet G) ∧
      CompactSpace (charSet G) ∧
      T2Space (charSet G) := by
  sorry

end OMA.S_mo_335036
