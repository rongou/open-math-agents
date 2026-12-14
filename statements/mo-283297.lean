import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic

/-!
# Natural frequencies of a rotating cantilever

Source: https://mathoverflow.net/questions/283297

Write `b(x) = (1 - x^2)/2 + α(1-x)`. The beam equation is
`η u'''' = (b u')' + μ u`. The last entry of `field` expands this product,
using `b'(x) = -x - α`. Derivatives at the two endpoints are one-sided.

Integrate the first-order system with initial jets `(0,0,1,0)` and
`(0,0,0,1)`. The last two coordinates of their endpoint values are the
columns of the shooting matrix. Its determinant vanishes exactly at the
natural frequencies. Picard iteration computes both columns without a
finite element discretization.
-/

namespace OMA.S_mo_283297

open Set Filter Function
open scoped Topology

abbrev Span := Icc (0 : ℝ) 1
abbrev Jet := Fin 4 → ℝ

noncomputable def b (α x : ℝ) : ℝ := (1 - x^2) / 2 + α * (1 - x)

noncomputable def field (η α μ x : ℝ) (z : Jet) : Jet :=
  ![z 1, z 2, z 3, (b α x * z 2 - (x + α) * z 1 + μ * z 0) / η]

def zeroEnd : Span := ⟨0, by norm_num [Span]⟩
def oneEnd : Span := ⟨1, by norm_num [Span]⟩

def curvature : Jet := ![0, 0, 1, 0]
def shear : Jet := ![0, 0, 0, 1]

/-- Classical solutions, retaining the first three derivatives as coordinates.
The differentiated moment term is stated in divergence form. -/
def IsMode (η α μ : ℝ) : Prop :=
  ∃ u : ℝ → Jet,
    (∃ x ∈ Span, u x 0 ≠ 0) ∧
    u 0 0 = 0 ∧ u 0 1 = 0 ∧ u 1 2 = 0 ∧ u 1 3 = 0 ∧
    ∀ x ∈ Span,
      HasDerivWithinAt (fun t => u t 0) (u x 1) Span x ∧
      HasDerivWithinAt (fun t => u t 1) (u x 2) Span x ∧
      HasDerivWithinAt (fun t => u t 2) (u x 3) Span x ∧
      HasDerivWithinAt (fun t => u t 3)
        ((derivWithin (fun t => b α t * u t 1) Span x + μ * u x 0) / η) Span x

noncomputable def extend (z : C(Span, Jet)) (x : ℝ) : Jet :=
  z (Set.projIcc 0 1 (by norm_num) x)

noncomputable def fieldMap (η α μ : ℝ) : C(ℝ × Jet, Jet) where
  toFun := uncurry (field η α μ)
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [uncurry, field, b] <;> fun_prop

noncomputable def extendMap (z : C(Span, Jet)) : C(ℝ, Jet) where
  toFun := extend z
  continuous_toFun := z.continuous.comp continuous_projIcc

/-- One Picard step, using the constant extension beyond the endpoints. -/
noncomputable def step (η α μ : ℝ) (v : Jet) (z : C(Span, Jet)) : C(Span, Jet) where
  toFun x := ODE.picard (field η α μ) 0 v (extend z) x
  continuous_toFun := by
    change Continuous (Span.domRestrict (ODE.picard (field η α μ) 0 v (extend z)))
    rw [← continuousOn_iff_continuous_domRestrict]
    apply HasDerivWithinAt.continuousOn
    intro x hx
    exact ODE.hasDerivWithinAt_picard_Icc (f := field η α μ) (u := univ)
      (α := extend z) zeroEnd.property
      (fieldMap η α μ).continuous.continuousOn (extendMap z).continuous.continuousOn
      (fun _ _ => mem_univ _) v hx

noncomputable def shootingDet (p q : Jet) : ℝ := p 2 * q 3 - q 2 * p 3

theorem main : ∀ η α μ : ℝ, η ≠ 0 →
    ∃ (p q : C(Span, Jet)),
      Tendsto (fun n => (step η α μ curvature)^[n] (ContinuousMap.const _ curvature))
        atTop (𝓝 p) ∧
      Tendsto (fun n => (step η α μ shear)^[n] (ContinuousMap.const _ shear))
        atTop (𝓝 q) ∧
      (IsMode η α μ ↔ shootingDet (p oneEnd) (q oneEnd) = 0) := by sorry

end OMA.S_mo_283297
