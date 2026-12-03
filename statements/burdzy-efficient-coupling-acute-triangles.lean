import Mathlib

/-!
# Efficient reflected Brownian couplings in acute triangles

Source: https://sites.math.washington.edu/~burdzy/open_mathjax.php, Problem 4.
The Brownian driver is scaled by √2 so that the generator is Δ, consistent
with the Neumann eigenvalue in the proposed tail bound. Reflection is
expressed by one nondecreasing regulator per side.
-/

namespace OMA.S_burdzy_efficient_coupling_acute_triangles

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsAcute (v : Fin 3 → Plane) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪v j - v i, v k - v i⟫

def InwardNormals (v n : Fin 3 → Plane) : Prop :=
  ∀ i, ‖n i‖ = 1 ∧ ⟪n i, v i - v (i + 1)⟫ > 0 ∧
    ⟪n i, v (i + 2) - v (i + 1)⟫ = 0

noncomputable def neumannGap (D : Set Plane) : ℝ :=
  sInf {r | ∃ f : Plane → ℝ, ContDiff ℝ ⊤ f ∧
    (∫ x in D, f x) = 0 ∧ 0 < (∫ x in D, f x ^ 2) ∧
    r = (∫ x in D, ‖fderiv ℝ f x‖ ^ 2) / (∫ x in D, f x ^ 2)}

def Reflects (v n : Fin 3 → Plane) (x : Plane) (B X : ℝ≥0 → Plane)
    (L : Fin 3 → StieltjesFunction ℝ) : Prop :=
  Continuous X ∧
    (∀ t, X t ∈ convexHull ℝ (Set.range v)) ∧
    (∀ i, Continuous (L i) ∧ L i 0 = 0 ∧
      (L i).measure {s : ℝ | 0 ≤ s ∧
        ⟪n i, X s.toNNReal - v (i + 1)⟫ ≠ 0} = 0) ∧
    ∀ t, X t = x + Real.sqrt 2 • B t + ∑ i, (L i (t : ℝ)) • n i

def IsPlanarBrownian {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℝ≥0 → Ω → Plane) : Prop :=
  (∀ i : Fin 2, IsBrownianReal (fun t ω => B t ω i) μ) ∧
    IndepFun (fun ω t => B t ω 0) (fun ω t => B t ω 1) μ

theorem main :
    ∀ v : Fin 3 → Plane, IsAcute v →
      let K := convexHull ℝ (Set.range v)
      ∃ n : Fin 3 → Plane, InwardNormals v n ∧
        ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
          ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
            IsProbabilityMeasure μ ∧
            ∃ (B W X Y : ℝ≥0 → Ω → Plane) (Lx Ly : Ω → Fin 3 → StieltjesFunction ℝ),
              IsPlanarBrownian μ B ∧ IsPlanarBrownian μ W ∧
              (∀ t, Measurable (X t) ∧ Measurable (Y t)) ∧
              (∀ᵐ ω ∂μ,
                Reflects v n x (fun t => B t ω) (fun t => X t ω) (Lx ω) ∧
                Reflects v n y (fun t => W t ω) (fun t => Y t ω) (Ly ω) ∧
                ∃ t, X t ω = Y t ω) ∧
              ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
                μ {ω | ∀ s ≤ t, X s ω ≠ Y s ω} ≤
                  ENNReal.ofReal (Real.exp (-(neumannGap (interior K) - ε) * (t : ℝ))) := by
  sorry

end OMA.S_burdzy_efficient_coupling_acute_triangles
