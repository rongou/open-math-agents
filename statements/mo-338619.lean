import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear programming for optimizing Metropolis–Hastings mixture weights

Source: https://mathoverflow.net/questions/338619

After expanding the source's accepted flow, a directed channel pair
contributes a nonnegative coefficient times the minimum of two linear
functions of the mixture weights. The finite problem has an exact linear
program and a split-coefficient dual bound. A uniform perturbation estimate
controls the effect of approximating the coefficients. The weight constraints retain
normalization only at the states that require it. With identical channels,
uniform weights maximize the overlap for any given row totals.
-/

namespace OMA.S_mo_338619

open Finset
open scoped BigOperators

def feasibleWeights {X I : Type} [Fintype I] (active : X → Prop) (eligible : X → I → Prop)
    (w : X → I → ℝ) : Prop :=
  (∀ x i, 0 ≤ w x i ∧ w x i ≤ 1) ∧
  (∀ x i, ¬ eligible x i → w x i = 0) ∧
  (∀ x, active x → (∑ i, w x i) = 1)

def overlap {X I E : Type} (left right : E → X × I) (a b : E → ℝ)
    (w : X → I → ℝ) (e : E) : ℝ :=
  min (a e*w (left e).1 (left e).2) (b e*w (right e).1 (right e).2)

def energy {X I E : Type} [Fintype E] (left right : E → X × I) (a b c : E → ℝ)
    (w : X → I → ℝ) : ℝ :=
  ∑ e, c e*overlap left right a b w e

def feasibleLift {X I E : Type} (left right : E → X × I) (a b : E → ℝ)
    (w : X → I → ℝ) (z : E → ℝ) : Prop :=
  ∀ e, 0 ≤ z e ∧ z e ≤ a e*w (left e).1 (left e).2 ∧ z e ≤ b e*w (right e).1 (right e).2

def linearObjective {E : Type} [Fintype E] (c z : E → ℝ) : ℝ :=
  ∑ e, c e*z e

def score {X I E : Type} [DecidableEq X] [DecidableEq I] [Fintype E]
    (left right : E → X × I) (a b c θ : E → ℝ) (x : X) (i : I) : ℝ :=
  ∑ e, ((if left e=(x,i) then c e*θ e*a e else 0) +
    (if right e=(x,i) then c e*(1-θ e)*b e else 0))

def budgetBound {X I E : Type} [Fintype X] [Fintype I] [Fintype E]
    [DecidableEq X] [DecidableEq I] (left right : E → X × I) (a b c θ : E → ℝ)
    (active : X → Prop) (eligible : X → I → Prop)
    [DecidablePred active] [∀ x, DecidablePred (eligible x)] (M : X → ℝ) : ℝ :=
  ∑ x, if active x then M x else
    ∑ i, if eligible x i then score left right a b c θ x i else 0

def pairOverlap (I : Type) [Fintype I] (a b : ℝ) (u v : I → ℝ) : ℝ :=
  ∑ i, ∑ j, min (a*u i) (b*v j)

theorem main :
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (if 0 < p then min 1 (q/p) else 1)*p = min p q) ∧
    (∀ (X I E : Type) [Fintype E] (left right : E → X × I) (a b c : E → ℝ) (w : X → I → ℝ),
      (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ c e) → (∀ x i, 0 ≤ w x i) →
      (∃ z, feasibleLift left right a b w z ∧ linearObjective c z=energy left right a b c w) ∧
      (∀ z, feasibleLift left right a b w z →
        linearObjective c z ≤ energy left right a b c w)) ∧
    (∀ (X I E : Type) [Fintype X] [Fintype I] [Fintype E] [DecidableEq X] [DecidableEq I]
      (left right : E → X × I) (a b c θ : E → ℝ)
      (active : X → Prop) (eligible : X → I → Prop)
      [DecidablePred active] [∀ x, DecidablePred (eligible x)] (w : X → I → ℝ) (M : X → ℝ),
      (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ 0 ≤ c e) → (∀ e, 0 ≤ θ e ∧ θ e ≤ 1) →
      feasibleWeights active eligible w →
      (∀ x i, active x → eligible x i → score left right a b c θ x i ≤ M x) →
      energy left right a b c w ≤ budgetBound left right a b c θ active eligible M ∧
      (((∀ e, 0 < θ e →
          a e*w (left e).1 (left e).2 = overlap left right a b w e) ∧
        (∀ e, θ e < 1 →
          b e*w (right e).1 (right e).2 = overlap left right a b w e) ∧
        (∀ x i, active x → 0 < w x i → score left right a b c θ x i = M x) ∧
        (∀ x i, ¬ active x → eligible x i →
          score left right a b c θ x i*w x i = score left right a b c θ x i)) →
        energy left right a b c w = budgetBound left right a b c θ active eligible M)) ∧
    (∀ (I : Type) [Fintype I] [Nonempty I] (a b : ℝ) (u v : I → ℝ),
      let n := (Fintype.card I:ℝ)
      let uniformU : I → ℝ := fun _ => (∑ i, u i)/n
      let uniformV : I → ℝ := fun _ => (∑ i, v i)/n
      (∑ i, uniformU i) = (∑ i, u i) ∧ (∑ i, uniformV i) = (∑ i, v i) ∧
      pairOverlap I a b u v ≤ pairOverlap I a b uniformU uniformV ∧
      pairOverlap I a b uniformU uniformV = n*min (a*(∑ i, u i)) (b*(∑ i, v i))) ∧
    (∀ (X I E : Type) [Fintype E] (left right : E → X × I) (a b a' b' : E → ℝ)
      (w : X → I → ℝ), (∀ x i, 0 ≤ w x i ∧ w x i ≤ 1) →
      |energy left right a b (fun _ => 1) w-energy left right a' b' (fun _ => 1) w| ≤
        ∑ e, max |a e-a' e| |b e-b' e|) := by
  sorry

end OMA.S_mo_338619
