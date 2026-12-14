import Mathlib

/-!
# Ramified covering map between analytic sets

Source https://mathoverflow.net/questions/471245, asked by MATHQI.
Credit @evnsnclr.

Does projection onto the first factor map every irreducible complex analytic set of
dimension n in the product of the two open unit balls onto the first ball with finite
fibers, if its second coordinates all lie in the open ball of radius one half?

The first sentence specifies open balls in complex coordinate spaces. We use the
Euclidean norms on those spaces and natural numbers for their dimensions, with no
positivity restriction. The containment sentence gives a strict radius bound.
In the phrase ‘analytic variety (irreducible analytic set)’, analyticity means local
common zero loci of finitely many holomorphic functions around every point in the
ambient open product. Irreducibility means nonemptiness and indecomposability into
two proper analytic subsets in that product. The phrase ‘n-dimensional’ uses complex
dimension, expressed as the largest dimension of a local complex submanifold in
the set. Each such submanifold is represented by a holomorphic parametrization
with injective derivative at the center of a small parameter ball. The parenthetical
definition of ramified map requires surjectivity and finite fibers.

Controls for n = m = 1 used base points 0, 0.25, -0.64, 0.3 + 0.4i, and 0.99i.
The constant graph w = i/4 gave one point in each fiber. Computing the square roots
for w² = z/16 gave one point over zero and two distinct points over every other
sampled base point. The computed roots satisfied the defining equation to within
1e-14, and all second coordinates in both examples had modulus below one half.
-/

namespace OMA.S_mo_471245

abbrev ComplexSpace (d : ℕ) := EuclideanSpace ℂ (Fin d)

def openBall (d : ℕ) (r : ℝ) : Set (ComplexSpace d) :=
  Metric.ball 0 r

def unitProduct (n m : ℕ) : Set (ComplexSpace n × ComplexSpace m) :=
  (openBall n 1).prod (openBall m 1)

def IsAnalyticSetIn {n m : ℕ} (U V : Set (ComplexSpace n × ComplexSpace m)) : Prop :=
  V ⊆ U ∧
    ∀ p ∈ U, ∃ (W : Set (ComplexSpace n × ComplexSpace m)) (k : ℕ)
        (f : Fin k → ComplexSpace n × ComplexSpace m → ℂ),
      IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      (∀ i, AnalyticOnNhd ℂ (f i) W) ∧
      ∀ q ∈ W, q ∈ V ↔ ∀ i, f i q = 0

def IsIrreducibleAnalyticSetIn {n m : ℕ}
    (U V : Set (ComplexSpace n × ComplexSpace m)) : Prop :=
  IsAnalyticSetIn U V ∧ V.Nonempty ∧
    ∀ A B : Set (ComplexSpace n × ComplexSpace m),
      IsAnalyticSetIn U A → IsAnalyticSetIn U B → V = A ∪ B → V = A ∨ V = B

def HasComplexDimension {n m : ℕ} (V : Set (ComplexSpace n × ComplexSpace m))
    (d : ℕ) : Prop :=
  IsGreatest {k : ℕ | ∃ (r : ℝ) (f : ComplexSpace k → ComplexSpace n × ComplexSpace m),
    0 < r ∧ AnalyticOnNhd ℂ f (openBall k r) ∧ Set.MapsTo f (openBall k r) V ∧
    Function.Injective (fderiv ℂ f 0)} d

def firstProjection {n m : ℕ} {V : Set (ComplexSpace n × ComplexSpace m)}
    (hV : V ⊆ unitProduct n m) (p : V) : ↥(openBall n 1) :=
  ⟨p.val.1, (hV p.property).1⟩

theorem main :
    ∀ (n m : ℕ) (V : Set (ComplexSpace n × ComplexSpace m))
      (hV : IsIrreducibleAnalyticSetIn (unitProduct n m) V),
    HasComplexDimension V n →
    V ⊆ (openBall n 1).prod (openBall m (1 / 2)) →
    Function.Surjective (firstProjection hV.1.1) ∧
      ∀ x : ↥(openBall n 1), (firstProjection hV.1.1 ⁻¹' {x}).Finite := by
  sorry

end OMA.S_mo_471245
