import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Affine quotes in the mean–variance inventory feedback model

Source: https://mathoverflow.net/questions/57284

With independent centered innovations of fixed variance, an affine next
quote has an explicit conditional mean and variance. This yields a
one-step backward recursion and a scalar equation for time-independent
affine pricing rules. The current inventory is the sum of orders through
the current period. The risk coefficient below includes the factor
rho * delta^2 / 2 from the source.

The original risk-compensation equation is imposed at all fundamental
values and inventories. At zero inventory it holds identically. Within
the affine class the equation at nonzero inventory determines the same
coefficients as the divided equation imposed at all inventories.
-/

namespace OMA.S_mo_57284

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

structure Quote where
  intercept : ℝ
  fundamental : ℝ
  inventory : ℝ

def value (q : Quote) (v x : ℝ) : ℝ :=
  q.intercept + q.fundamental*v + q.inventory*x

def meanNext (μ : ℝ) (q : Quote) (v x p : ℝ) : ℝ :=
  value q v (x + μ*(v-p))

def varianceNext (vv vx : ℝ) (q : Quote) : ℝ :=
  q.fundamental^2*vv + q.inventory^2*vx

def reduced (δ μ risk interest vv vx : ℝ) (next : Quote) (v x p : ℝ) : Prop :=
  p = δ*(interest+meanNext μ next v x p) + risk*x*varianceNext vv vx next

def original (δ μ risk interest vv vx : ℝ) (next : Quote) (v x p : ℝ) : Prop :=
  x*(p-δ*(interest+meanNext μ next v x p)) - risk*x^2*varianceNext vv vx next = 0

def equilibrium (δ μ risk interest vv vx : ℝ) (q : Quote) : Prop :=
  ∀ v x, original δ μ risk interest vv vx q v x (value q v x)

noncomputable def backward (δ μ risk interest vv vx : ℝ) (next : Quote) : Quote :=
  let D := 1 + δ*μ*next.inventory
  ⟨δ*(interest+next.intercept)/D,
    δ*(next.fundamental+μ*next.inventory)/D,
    (δ*next.inventory+risk*varianceNext vv vx next)/D⟩

def denominator (δ μ : ℝ) (q : Quote) : ℝ :=
  1-δ + δ*μ*q.inventory

def affineFixed (δ μ risk interest vv vx : ℝ) (q : Quote) : Prop :=
  denominator δ μ q * q.intercept = δ*interest ∧
  denominator δ μ q * q.fundamental = δ*μ*q.inventory ∧
  denominator δ μ q * q.inventory = risk*varianceNext vv vx q

noncomputable def scaledQuote (δ μ interest y : ℝ) : Quote :=
  ⟨δ*interest/((1-δ)*(1+y)), y/(1+y), (1-δ)*y/(δ*μ)⟩

noncomputable def α (δ μ risk vx : ℝ) : ℝ :=
  1 - risk*vx/(δ*μ)

noncomputable def β (δ μ risk vv : ℝ) : ℝ :=
  risk*vv*(δ*μ)/(1-δ)^2

def cubic (a b y : ℝ) : Prop :=
  (1+a*y)*(1+y)^2 = b*y

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (η ξ : Ω → ℝ) (q : Quote) (μ v x p : ℝ),
      MemLp η 2 P → MemLp ξ 2 P → η ⟂ᵢ[P] ξ →
      (∫ ω, η ω ∂P) = 0 → (∫ ω, ξ ω ∂P) = 0 →
      let Y := fun ω => value q (v+η ω) (x+μ*(v-p)+ξ ω)
      (∫ ω, Y ω ∂P) = meanNext μ q v x p ∧
      Var[Y; P] = varianceNext (Var[η; P]) (Var[ξ; P]) q) ∧
    (∀ (δ μ risk interest vv vx : ℝ) (next : Quote),
      0 ≤ δ → 0 ≤ μ → 0 ≤ risk → 0 ≤ vv → 0 ≤ vx → 0 ≤ next.inventory →
      0 ≤ (backward δ μ risk interest vv vx next).inventory ∧
      ∀ v x p,
        (reduced δ μ risk interest vv vx next v x p ↔
          p = value (backward δ μ risk interest vv vx next) v x) ∧
        (x ≠ 0 →
          (original δ μ risk interest vv vx next v x p ↔
            p = value (backward δ μ risk interest vv vx next) v x))) ∧
    (∀ (δ μ risk interest vv vx : ℝ) (q : Quote),
      equilibrium δ μ risk interest vv vx q ↔ affineFixed δ μ risk interest vv vx q) ∧
    (∀ (δ μ risk interest vv vx : ℝ), δ < 1 →
      equilibrium δ μ risk interest vv vx ⟨δ*interest/(1-δ),0,0⟩ ∧
      ∀ q, equilibrium δ μ risk interest vv vx q → q.fundamental ≠ 1) ∧
    (∀ (δ μ risk interest vv vx : ℝ), 0 < δ → δ < 1 → 0 < μ →
      ∀ q, 0 < q.inventory →
        (equilibrium δ μ risk interest vv vx q ↔
          ∃ y, 0 < y ∧ q = scaledQuote δ μ interest y ∧
            cubic (α δ μ risk vx) (β δ μ risk vv) y)) ∧
    (∀ b : ℝ, (∃ y, 0 < y ∧ cubic 1 b y) ↔ 27/4 ≤ b) ∧
    (∀ y : ℝ, 0 < y → (cubic 1 (27/4) y ↔ y = 1/2)) ∧
    (∀ b : ℝ, 27/4 < b →
      (∃ y, 0 < y ∧ y < 1/2 ∧ cubic 1 b y) ∧
      (∃ y, 1/2 < y ∧ cubic 1 b y)) ∧
    (∀ (b u v w : ℝ), 0 < u → u < v → v < w →
      cubic 1 b u → cubic 1 b v → ¬ cubic 1 b w) ∧
    (∀ interest : ℝ,
      equilibrium (1/2) 1 1 interest (18/7) (5/14) (scaledQuote (1/2) 1 interest (1/2)) ∧
      equilibrium (1/2) 1 1 interest (18/7) (5/14) (scaledQuote (1/2) 1 interest 1) ∧
      (scaledQuote (1/2) 1 interest (1/2)).inventory ≠
        (scaledQuote (1/2) 1 interest 1).inventory ∧
      |1-(scaledQuote (1/2) 1 interest (1/2)).inventory| < 1 ∧
      |1-(scaledQuote (1/2) 1 interest 1).inventory| < 1) := by
  sorry

end OMA.S_mo_57284
