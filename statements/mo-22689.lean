import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MeasureTheory Filter Set

/-!
# Measurable continuation and a stopping-time dynamic programming principle

Source: https://mathoverflow.net/questions/22689

For countably many bounded measurable continuation costs, the infimum
interchanges with integration when measurable state-dependent choices are
admissible. Two counterexamples isolate the roles of pasting and of retaining
the information required by the terminal rule.
-/

namespace OMA.S_mo_22689

noncomputable def envelope {X : Type*} (g : ℕ → X → ℝ) (x : X) : ℝ :=
  sInf (Set.range fun n => g n x)

def mismatch (a observation : Bool) : ℝ := if a = observation then 0 else 1

noncomputable def observed (bit : Bool) (t : ℝ) : ℝ × ℝ :=
  ((if bit then 1 else 0) * max (1 - t) 0, t)

def stopTime (bit : Bool) : ℝ := if bit then 3 else 2

theorem main :
    (∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (g : ℕ → X → ℝ) (B : ℝ), (∀ n, Measurable (g n)) →
      (∀ n x, g n x ∈ Set.Icc (-B) B) →
      (∫ x, envelope g x ∂μ) =
        sInf {z | ∃ s : X → ℕ, Measurable s ∧ z = ∫ x, g (s x) x ∂μ}) ∧
    ((∀ a : Bool, (mismatch a false + mismatch a true) / 2 = 1 / 2) ∧
      (mismatch false false + mismatch true true) / 2 = 0) ∧
    (observed false 1 = observed true 1 ∧
      ¬ ∃ continuation : ℝ × ℝ → ℝ, ∀ bit : Bool,
        continuation (observed bit 1) = (observed bit (stopTime bit)).2) := by
  sorry

end OMA.S_mo_22689
