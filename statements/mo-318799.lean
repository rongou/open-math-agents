import Mathlib

/-!
# Closed Kähler–Einstein surfaces are complex ball quotients

MathOverflow question by geometer, https://mathoverflow.net/questions/318799.

The claim is that every closed real four-dimensional Kähler manifold with an Einstein
metric of negative scalar curvature is Kähler-isomorphic to a complex ball quotient.
The asker specifies scalar curvature in the comment saying “say scalar curvature”.

In “closed Kaehler manifold of real dimension 4”, closed means compact without boundary.
The complex atlas has model ℂ². The usual connected surface convention is used, as in
the question about representing the surface by a single ball quotient.
The smooth Hermitian matrices represent the given metric in the chosen charts.
The Kähler equations are the coordinate equations for closedness of its Kähler form.
The Einstein equation uses the Ricci form from minus the complex Hessian of the log
determinant. The sign of its real proportionality constant is the scalar curvature sign.

In “isomorphic, as a Kaehler manifold, to a quotient of a complex ball”, the isomorphism
preserves both the complex structure and the metric. The quotient is represented by a
surjective holomorphic covering that pulls the given metric back to the complex
hyperbolic metric on the unit ball. The ball is simply connected, so the target is its
quotient by deck transformations. The ball metric is allowed every positive scale
because the question imposes no normalization on the given Einstein metric.

Not stated here: the asker's subsequent holomorphic sectional and real sectional
curvature questions, which ask about different hypotheses in a follow-up comment.

Control calculation in complex dimension two. In disk coordinates the product metric
has diagonal entries (1 − |zᵢ|²)⁻². The negative mixed complex Hessian of its log
determinant is −2 times that diagonal matrix. Its mixed sectional curvature vanishes
because its blocks depend on separate variables. The product has negative scalar
curvature by the negative Einstein constant. The complex hyperbolic ball metric
has strictly negative sectional curvature in every real two-plane at every positive
scale. This compares the product of two closed hyperbolic curves with the proposed
quotient in the dimensions of the question. At the origin, centered differences with
step 0.001 gave −2.000001 for the product Ricci coefficient and 0 and −1.000001 for
the product and unit-scale ball mixed bisectional curvature coefficients respectively.
-/

namespace OMA.S_mo_318799

open Set Manifold BigOperators

universe u

abbrev Model := Fin 2 → ℂ

abbrev Coefficients := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def hermitianForm (g : Coefficients) (v w : Model) : ℂ :=
  ∑ i, ∑ j, g i j * v i * star (w j)

noncomputable def holomorphicPartial (i : Fin 2) (f : Model → ℂ) (z : Model) : ℂ :=
  let e : Model := Pi.single i 1
  (fderiv ℝ f z e - Complex.I * fderiv ℝ f z (Complex.I • e)) / 2

noncomputable def antiholomorphicPartial (i : Fin 2) (f : Model → ℂ)
    (z : Model) : ℂ :=
  let e : Model := Pi.single i 1
  (fderiv ℝ f z e + Complex.I * fderiv ℝ f z (Complex.I • e)) / 2

structure KahlerMetric (X : Type u) [TopologicalSpace X] [ChartedSpace Model X] where
  coefficients : X → Model → Coefficients
  smooth : ∀ (x : X) (i j : Fin 2),
    ContDiffOn ℝ (↑⊤) (fun z => coefficients x z i j) (chartAt Model x).target
  hermitian : ∀ (x : X) (z : Model), z ∈ (chartAt Model x).target →
    (coefficients x z).IsHermitian
  positive : ∀ (x : X) (z : Model), z ∈ (chartAt Model x).target →
    ∀ v : Model, v ≠ 0 → 0 < (hermitianForm (coefficients x z) v v).re
  changeOfChart : ∀ (x y p : X),
    p ∈ (chartAt Model x).source → p ∈ (chartAt Model y).source →
    let z := chartAt Model x p
    let D := fderiv ℂ ((chartAt Model y) ∘ (chartAt Model x).symm) z
    ∀ v w : Model,
      hermitianForm (coefficients x z) v w =
        hermitianForm (coefficients y (chartAt Model y p)) (D v) (D w)
  kahler : ∀ (x : X) (z : Model), z ∈ (chartAt Model x).target →
    ∀ i j k : Fin 2,
      holomorphicPartial i (fun w => coefficients x w j k) z =
        holomorphicPartial j (fun w => coefficients x w i k) z

def HasNegativeEinsteinConstant {X : Type u} [TopologicalSpace X] [ChartedSpace Model X]
    (g : KahlerMetric X) : Prop :=
  ∃ c : ℝ, c < 0 ∧
    ∀ (x : X) (z : Model), z ∈ (chartAt Model x).target →
      ∀ i j : Fin 2,
        -holomorphicPartial i (antiholomorphicPartial j
          (fun w => (Real.log (g.coefficients x w).det.re : ℂ))) z =
            (c : ℂ) * g.coefficients x z i j

noncomputable def ballDenominator (z : Model) : ℝ :=
  1 - ∑ i, Complex.normSq (z i)

def unitBall : Set Model := {z | 0 < ballDenominator z}

noncomputable def ballCoefficients (scale : ℝ) (z : Model) : Coefficients :=
  fun i j =>
    let d : ℂ := ballDenominator z
    (scale : ℂ) * ((if i = j then 1 else 0) / d + star (z i) * z j / d ^ 2)

def IsBallQuotient {X : Type u} [TopologicalSpace X] [ChartedSpace Model X]
    (g : KahlerMetric X) : Prop :=
  ∃ (scale : ℝ) (f : Model → X), 0 < scale ∧
    Function.Surjective (fun z : unitBall => f z) ∧
    IsCoveringMap (fun z : unitBall => f z) ∧
    ∀ (z : Model), z ∈ unitBall →
      ∀ x : X, f z ∈ (chartAt Model x).source →
        let F := (chartAt Model x) ∘ f
        let D := fderiv ℂ F z
        DifferentiableAt ℂ F z ∧
          ∀ v w : Model, hermitianForm (g.coefficients x (F z)) (D v) (D w) =
            hermitianForm (ballCoefficients scale z) v w

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace Model X]
      [IsManifold (𝓘(ℂ, Model)) ⊤ X] [T2Space X] [SecondCountableTopology X]
      [CompactSpace X] [ConnectedSpace X] (g : KahlerMetric X),
      HasNegativeEinsteinConstant g → IsBallQuotient g := by
  sorry

end OMA.S_mo_318799
