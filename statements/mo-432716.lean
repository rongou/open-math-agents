import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Random disjoint intervals and point traps

Source: https://mathoverflow.net/questions/432716
The question asks for a maximum. This statement expresses existence of that
maximum for every choice of the parameters; a disproof identifies when a
supremum must replace it. We use the initial joint uniform placement law.
Scaling positions and lengths by the container length reduces the interval
to [0,1]; physicalValues restores the original units. Positive slack is
required for the conditioning event to have positive Lebesgue volume.
-/

namespace OMA.S_mo_432716
open Set MeasureTheory
noncomputable section

abbrev Starts (k : ℕ) := Fin k → ℝ

def placements {k : ℕ} (L : Fin k → ℝ) : Set (Starts k) :=
  {x | (∀ i, 0 ≤ x i ∧ x i + L i ≤ 1) ∧
       ∀ i j, i ≠ j → x i+L i < x j ∨ x j+L j < x i}

def rodLaw {k : ℕ} (L : Fin k → ℝ) : Measure (Starts k) :=
  ProbabilityTheory.cond volume (placements L)

def miss {k n : ℕ} (L : Fin k → ℝ) (P : Fin n → ℝ) (i : Fin k) : Set (Starts k) :=
  {x | ∀ j, P j ∉ Icc (x i) (x i + L i)}

def score {k n : ℕ} (μ : Measure (Starts k)) (L : Fin k → ℝ) (P : Fin n → ℝ) : ℝ :=
  ∑ i, L i * μ.real (miss L P i)

def allowed {n : ℕ} (P : Fin n → ℝ) : Prop := (∀ j, P j ∈ Icc (0:ℝ) 1) ∧ Function.Injective P

def admissible {k : ℕ} (L : Fin k → ℝ) : Prop := (∀ i, 0 < L i) ∧ ∑ i, L i < 1

def game {k : ℕ} (n : ℕ) (L : Fin k → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ P : Fin n → ℝ, allowed P ∧ v = score (rodLaw L) L P}


def values (k n : ℕ) : Set ℝ := {v | ∃ L : Fin k → ℝ, admissible L ∧ v = game n L}
def physicalValues (k n : ℕ) (s : ℝ) : Set ℝ := (fun v : ℝ => s*v) '' values k n

def maximumExists : Prop := ∀ k n : ℕ, 0<k → 0<n → ∀ s : ℝ, 0<s →
    ∃ v : ℝ, IsGreatest (physicalValues k n s) v

theorem main : maximumExists := by
  sorry

end
end OMA.S_mo_432716
