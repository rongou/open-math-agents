import Mathlib

namespace OMA.S_mo_236233

open CategoryTheory AlgebraicTopology

abbrev UnitSphere (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

noncomputable def sphereChart (n : ℕ) :
    OpenPartialHomeomorph (UnitSphere n) (EuclideanSpace ℝ (Fin n)) :=
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  stereographic' n ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Two copies of a space with corresponding points of the boundary identified. -/
abbrev DoubleAlong {X : Type} (boundary : Set X) :=
  Quot (fun x y : X ⊕ X =>
    match x, y with
    | Sum.inl a, Sum.inr b => a = b ∧ a ∈ boundary
    | _, _ => False)

/-- Double the complement of the open unit ball in a chart containing the closed unit ball. -/
abbrev DoublePunctured {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
    (chart : OpenPartialHomeomorph X E) :=
  DoubleAlong (X := {x : X // x ∉ chart.symm '' Metric.ball 0 1})
    {x | x.val ∈ chart.symm '' Metric.sphere 0 1}

abbrev SigmaTwo :=
  DoublePunctured ((sphereChart 1).prod (sphereChart 1))

abbrev Target :=
  DoublePunctured ((sphereChart 2).prod (sphereChart 1))

noncomputable def integralHomologyThree : TopCat ⥤ ModuleCat ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) 3).obj (ModuleCat.of ℤ ℤ)

/--
MathOverflow question by thedonkey, https://mathoverflow.net/questions/236233.

There exists a continuous map of nonzero degree from the circle times the closed
orientable genus-two surface to the connected sum of two copies of the
two-sphere times the circle. The opening sentence fixes both manifolds, and
the final paragraph asks about a map between those two manifolds of non-trivial
degree. Degree is tested by the induced map on integral singular homology in
dimension three. The closed connected orientable source and target have infinite
cyclic top homology, so either choice of orientation gives the same nonvanishing test.

The notation Σ₂ in the opening sentence is modeled by the double of the torus
with an open disc removed. The opening sentence describes N as the connected sum
of two copies of S² × S¹, modeled by the double of that product with an open
three-ball removed. The circle and two-sphere are Euclidean unit spheres.
Both balls use product stereographic coordinates with the maximum norm.
The boundary is identified pointwise between the two copies, which carry
opposite orientations for the oriented double.

Not stated here: the exact degree and fundamental-group surjectivity of the
paper's witness, or the analysis of the proposed obstruction. The final
existence question asks only for nonzero degree.

Lean checks verified that the product charts have full coordinate targets and
that the open unit ball in the maximum norm is the product of the open unit
balls of the factors. The doubled punctured torus has Euler characteristic
2 · (0 − 1) − 0 = −2, as for genus two. The target glues two punctured
products along one two-sphere, as in the stated connected sum. Proposition 4
constructs a degree-two map for this pair of manifolds
(https://arxiv.org/pdf/1202.6302#page=7).
-/
theorem main :
    ∃ f : C(UnitSphere 1 × SigmaTwo, Target),
      integralHomologyThree.map (TopCat.ofHom f) ≠ 0 := by
  sorry

end OMA.S_mo_236233
