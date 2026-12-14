import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Baire.Lemmas

/-!
# Freiling's axioms A-null and A-meagre imply the Axiom of Symmetry

Source: https://mathoverflow.net/questions/441396 (question body).
The question states Freiling's axioms `A-null` and `A-meagre` as analogues of Freiling's
Axiom of Symmetry (`AX`) for countable subsets of `ℝ`:
* `A-null`: for any `f : ℝ → Set ℝ` with every `f x` Lebesgue null, there exist `x, y : ℝ`
  with `x ∉ f y` and `y ∉ f x`.
* `A-meagre`: for any `f : ℝ → Set ℝ` with every `f x` meagre, there exist `x, y : ℝ`
  with `x ∉ f y` and `y ∉ f x`.
* `AX`: the same conclusion whenever every `f x` is countable.

Conventions:
* Lebesgue null is `MeasureTheory.volume S = 0` (`Mathlib.MeasureTheory.Measure.Lebesgue.Basic`).
* Meagreness is `IsMeagre S` (`Mathlib.Topology.Baire.Lemmas`).
* We prove that every countable subset of `ℝ` is both Lebesgue null and meagre, and therefore
  both `A-null` and `A-meagre` imply `AX`.

Credit: @yhay81

Not stated here: equivalence of `AX` with `¬ CH`, the consistency/inconsistency of `A-null`
and `A-meagre` jointly in ZFC (the main open question), or Cichoń's diagram cardinal invariants.
-/

namespace OMA.S_mo_441396

/-- Freiling's Axiom of Symmetry (`AX`) for countable subsets of `ℝ`. -/
def AxiomAX : Prop :=
  ∀ f : ℝ → Set ℝ, (∀ x : ℝ, (f x).Countable) → ∃ x y : ℝ, x ∉ f y ∧ y ∉ f x

/-- Freiling's axiom `A-null` for Lebesgue null subsets of `ℝ`. -/
def AxiomANull : Prop :=
  ∀ f : ℝ → Set ℝ, (∀ x : ℝ, MeasureTheory.volume (f x) = 0) → ∃ x y : ℝ, x ∉ f y ∧ y ∉ f x

/-- Freiling's axiom `A-meagre` for meagre subsets of `ℝ`. -/
def AxiomAMeagre : Prop :=
  ∀ f : ℝ → Set ℝ, (∀ x : ℝ, IsMeagre (f x)) → ∃ x y : ℝ, x ∉ f y ∧ y ∉ f x

theorem main :
    (∀ S : Set ℝ, S.Countable → MeasureTheory.volume S = 0 ∧ IsMeagre S) ∧
    (AxiomANull → AxiomAX) ∧
    (AxiomAMeagre → AxiomAX) := by
  sorry

end OMA.S_mo_441396
