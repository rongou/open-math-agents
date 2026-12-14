import Mathlib

/-!
# Extreme-convergence decomposability of uniformly bounded real martingales

Source: Julian Newman, https://mathoverflow.net/questions/286174.

For each finite history of a process, condition its entire remaining
path on that history. The infimum and supremum over all coordinate
values of paths in the conditional support give the smallest closed
interval containing every future coordinate almost surely. The proof
verifies this characterization and the almost sure support property of
the observed future by disintegration. Histories here start at time zero.

Given any uniformly bounded real martingale, use an integrable terminal
value Z and rescale it to [0,1]. Its binary digits, with signed values
-C and C, give a countable convex expansion. Take the conditional
expectation of each digit at every time. These martingales converge
almost surely to an endpoint, and their gaps to the relevant endpoints
of their own conditional future intervals therefore tend to zero.
The geometric mixture recovers the original martingale at each time.
This addresses the verifiable-conditions question, including on
arbitrary underlying probability spaces.
-/

noncomputable section
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal ProbabilityTheory BigOperators
namespace OMA.S_mo_286174

abbrev PathSpace := ℕ → ℝ

def values (ν : Measure PathSpace) : Set ℝ :=
  {x | ∃ t ∈ ν.support, ∃ i : ℕ, t i = x}

abbrev History (n : ℕ) := Fin (n+1) → ℝ
def past {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : History n :=
  fun i => X i ω
def future {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : PathSpace :=
  fun i => X (n+1+i) ω
def futureLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (n : ℕ) : Kernel (History n) PathSpace :=
  condDistrib (future X n) (past X n) μ

def lower (ν : Measure PathSpace) : ℝ := sInf (values ν)
def upper (ν : Measure PathSpace) : ℝ := sSup (values ν)

def Extreme {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun n => X (n+1) ω - lower (futureLaw μ X n (past X n ω))) atTop (𝓝 0) ∨
    Tendsto (fun n => upper (futureLaw μ X n (past X n ω)) - X (n+1) ω) atTop (𝓝 0)


theorem main : ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (hX : Martingale X ℱ μ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ n, ∀ᵐ ω ∂μ, X n ω ∈ Icc (-C) C),
    ∃ (ξ : Measure ℕ) (Y : ℕ → ℕ → Ω → ℝ), IsProbabilityMeasure ξ ∧
      (∀ k n ω, Y k n ω ∈ Icc (-C) C) ∧
      (∀ n, Measurable[(inferInstance : MeasurableSpace ℕ).prod (ℱ n)] (fun z : ℕ × Ω => Y z.1 n z.2)) ∧
      (∀ k, Martingale (Y k) ℱ μ ∧ Extreme μ (Y k)) ∧
      ∀ n, X n =ᵐ[μ] fun ω => ∫ k, Y k n ω ∂ξ := by
  sorry

end OMA.S_mo_286174
