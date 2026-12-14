import Mathlib

namespace OMA.S_arxiv_2511_23074
open MeasureTheory
open scoped BigOperators

abbrev Space (m : ℕ) := Fin m → ℝ

noncomputable def dot {m} (v w : Space m) : ℝ := ∑ i, v i * w i

noncomputable def lineDerivative {m} (g : Space m → ℝ) (x v : Space m) : ℝ :=
  deriv (fun h : ℝ => g (x + h • v)) 0

noncomputable def spaceGradient {m} (g : Space m → ℝ) (x : Space m) : Space m :=
  fun i => lineDerivative g x (Pi.single i 1)

noncomputable def secondOnLine {m} (g : Space m → ℝ) (x v : Space m) : ℝ :=
  lineDerivative (fun z => lineDerivative g z v) x v

noncomputable def spaceLaplacian {m} (g : Space m → ℝ) (x : Space m) : ℝ :=
  ∑ i, secondOnLine g x (Pi.single i 1)

structure Flow (m : ℕ) where
  level : ℝ → Space m → ℝ
  f : ℝ → Space m → ℝ
  move : ℝ → Space m → Space m

noncomputable def domain {m} (w : Flow m) (t : ℝ) := {x | w.level t x < 0}

noncomputable def Admissible {m} (T a : ℝ) (w : Flow m) : Prop :=
  0 < T ∧ T < a ∧
  (∀ x ∈ domain w 0, w.move 0 x = x) ∧
  ∀ t ∈ Set.Icc 0 T,
    (domain w t).Nonempty ∧
    (∃ B : ℝ, ∀ x ∈ domain w t, ∀ i, |x i| ≤ B) ∧
    IsOpen (domain w t) ∧ IsClosed {x | w.level t x ≤ 0} ∧
    (∀ x, w.level t x ≤ 0 →
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry w.level) (t,x) ∧
      ContDiffAt ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry w.f) (t,x)) ∧
    (∀ x, w.level t x = 0 →
      let v := spaceGradient (w.level t) x
      0 < dot v v ∧
      dot v (spaceGradient (w.f t) x) =
        spaceLaplacian (w.level t) x - secondOnLine (w.level t) x v / dot v v) ∧
    (∀ x ∈ domain w t,
      deriv (fun r => w.f r x) t + spaceLaplacian (w.f t) x =
        dot (spaceGradient (w.f t) x) (spaceGradient (w.f t) x) + m / (2 * (a-t))) ∧
    Set.BijOn (w.move t) (domain w 0) (domain w t) ∧
    (∀ y, w.level 0 y ≤ 0 → ∀ i, HasDerivAt (fun r => w.move r y i)
      (-(spaceGradient (w.f t) (w.move t y) i)) t)

/- Integrate in material coordinates. The backward heat density travels
with velocity minus the gradient of f. Its initial normalizing factor is
positive and constant in time. The divergence theorem changes the
boundary term 2τ∫Hu into 2τ∫(Δf−|∇f|²)u by the Neumann condition. -/
noncomputable def weightedEntropy {m} (a : ℝ) (w : Flow m) (t : ℝ) : ℝ :=
  ∫ y in domain w 0,
    (let x := w.move t y
     let g := spaceGradient (w.f t) x
     2 * (a-t) * spaceLaplacian (w.f t) x - (a-t) * dot g g + w.f t x - m) *
      Real.exp (-w.f 0 y)

/- Normalize the transported density to mass one. The additive term is the
constant shift of the potential required by that normalization. -/
noncomputable def entropy {m} (a : ℝ) (w : Flow m) (t : ℝ) : ℝ :=
  let mass := ∫ y in domain w 0, Real.exp (-w.f 0 y)
  weightedEntropy a w t / mass +
    Real.log (mass / (4 * Real.pi * a) ^ ((m : ℝ) / 2))

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (T a : ℝ) (w : Flow (n+1)),
    Admissible T a w → MonotoneOn (entropy a w) (Set.Icc 0 T) := by sorry

end OMA.S_arxiv_2511_23074
