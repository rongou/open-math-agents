import Mathlib

/-!
# Day convolution and continuous convolution

https://mathoverflow.net/questions/248765

Use the discrete monoidal category of real grades, with addition as tensor, and
the cartesian monoidal category of types. The Day convolution of two graded
families is their external product left Kan extended along addition.

For the constant singleton families, the Day object at grade `x` contains all
pairs with sum `x`. Its measure is Lebesgue measure transported by its second
coordinate. A real-valued weight on each input grade gives a product weight on
this fiber. Integrability of that weight is precisely the usual pointwise
convolvability condition, and integrating it gives the classical formula. For
two integrable inputs the condition holds at almost every output grade.

There is also a measure-level link. Put two nonnegative densities on the input
grades, put their product measure on the total space of the Day family, and
push it forward to the output grades. The resulting measure has the fiber
integrals as its Lebesgue density. The nonnegative version allows infinite
values, while the real-valued result explicitly requires pointwise integrability.
-/

open CategoryTheory CategoryTheory.MonoidalCategory MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_248765

local instance : MonoidalCategory (Discrete ℝ) := Discrete.addMonoidal ℝ

/-- A family of types regarded as a functor on the discrete category of grades. -/
def graded (F : ℝ → Type) : Discrete ℝ ⥤ Type := Discrete.functor F

/-- The proposed Day object at grade `x`. -/
def dayFamily (F G : ℝ → Type) (x : ℝ) : Type :=
  Σ a : ℝ, Σ b : ℝ, {_z : F a × G b // a + b = x}

/-- The Day fiber of the two constant singleton families. -/
abbrev Fiber (x : ℝ) := dayFamily (fun _ => Unit) (fun _ => Unit) x

/-- The two input grades attached to a point of a fiber. -/
def inputGrades {x : ℝ} (z : Fiber x) : ℝ × ℝ := (z.1, z.2.1)

/-- The measurable structure inherited from the space of pairs of grades. -/
instance (x : ℝ) : MeasurableSpace (Fiber x) :=
  MeasurableSpace.comap inputGrades inferInstance

/-- Parametrize the sum fiber by the second input grade. -/
def chart (x : ℝ) (y : ℝ) : Fiber x :=
  ⟨x - y, y, ((), ()), sub_add_cancel x y⟩

/-- The translation-compatible measure on each Day fiber. -/
noncomputable def fiberMeasure (x : ℝ) : Measure (Fiber x) :=
  Measure.map (chart x) volume

/-- The real-valued product weight on a Day fiber. -/
def weight (f g : ℝ → ℝ) {x : ℝ} (z : Fiber x) : ℝ :=
  f (inputGrades z).1 * g (inputGrades z).2

/-- The nonnegative extended-real product weight on a Day fiber. -/
noncomputable def positiveWeight (f g : ℝ → ℝ≥0∞) {x : ℝ} (z : Fiber x) : ℝ≥0∞ :=
  f (inputGrades z).1 * g (inputGrades z).2

/-- The total space obtained by collecting the Day fibers over the output grades. -/
abbrev Total := Σ x : ℝ, Fiber x

/-- Forget the output grade, retaining the two input grades. -/
def unpack (z : Total) : ℝ × ℝ := inputGrades z.2

instance : MeasurableSpace Total := MeasurableSpace.comap unpack inferInstance

/-- Insert a pair of input grades into its Day fiber. -/
def pack (p : ℝ × ℝ) : Total :=
  ⟨p.1 + p.2, p.1, p.2, ((), ()), rfl⟩

/-- The two input measures give a measure on the total space by external product. -/
noncomputable def dayMeasure (μ ν : Measure ℝ) : Measure Total :=
  Measure.map pack (μ.prod ν)

theorem main :
    (∀ F G : ℝ → Type,
      Nonempty {D : DayConvolution (graded F) (graded G) //
        D.convolution = graded (dayFamily F G)}) ∧
    (∀ (f g : ℝ → ℝ) (x : ℝ),
      (Integrable (weight f g (x := x)) (fiberMeasure x) ↔
        ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) volume) ∧
      (Integrable (weight f g (x := x)) (fiberMeasure x) →
        (∫ z, weight f g z ∂fiberMeasure x) = ∫ y, f (x - y) * g y)) ∧
    (∀ (f g : ℝ → ℝ), Integrable f → Integrable g →
      ∀ᵐ x ∂(volume : Measure ℝ), Integrable (weight f g (x := x)) (fiberMeasure x)) ∧
    (∀ (f g : ℝ → ℝ≥0∞), AEMeasurable f volume → AEMeasurable g volume →
      Measure.map (fun z : Total => z.1)
          (dayMeasure (volume.withDensity f) (volume.withDensity g)) =
        volume.withDensity (fun x => ∫⁻ z, positiveWeight f g z ∂fiberMeasure x)) := by sorry

end OMA.S_mo_248765
