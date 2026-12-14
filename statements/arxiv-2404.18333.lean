import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary H² regularity for stationary Bingham–Stokes flow with constant yield stress

Fukao and Kashiwabara, the open case of constant yield stress in the introduction
of https://arxiv.org/html/2404.18333, using the stationary variational inequality
(2.1) and the domain regularity of Corollary 3.1. Viscosity is normalized to
one as in Section 2. The constitutive law uses the full velocity gradient
and its Frobenius norm.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2404_18333

open MeasureTheory Set
open scoped ContDiff NNReal Topology

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field (d : ℕ) := Space d → Fin d → ℝ
abbrev Gradient (d : ℕ) := Space d → Fin d → Fin d → ℝ

/-- A bounded domain with a regular C³ defining function whose third
derivative is locally Lipschitz near the boundary. -/
def IsC31Domain {d : ℕ} (Ω : Set (Space d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∃ ρ : Space d → ℝ, ContDiff ℝ 3 ρ ∧ Ω = {x | ρ x < 0} ∧
    ∀ x ∈ frontier Ω, ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∃ (r : ℝ) (K : ℝ≥0), 0 < r ∧
        LipschitzOnWith K (iteratedFDeriv ℝ 3 ρ) (Metric.ball x r)

def coordinateDerivative {d : ℕ} (j : Fin d) (φ : Space d → ℝ) (x : Space d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

def IsWeakPartial {d : ℕ} (Ω : Set (Space d)) (j : Fin d)
    (v w : Space d → ℝ) : Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, v x * coordinateDerivative j φ x) = -(∫ x in Ω, w x * φ x)

def IsH1WithGradient {d : ℕ} (Ω : Set (Space d)) (v : Field d)
    (D : Gradient d) : Prop :=
  (∀ i, MemLp (fun x => v x i) 2 (volume.restrict Ω)) ∧
    ∀ i j, MemLp (fun x => D x i j) 2 (volume.restrict Ω) ∧
      IsWeakPartial Ω j (fun x => v x i) (fun x => D x i j)

/-- The zero extension is distributionally divergence-free. For H¹ fields
on this domain this means zero divergence in Ω and zero normal trace. -/
def HasZeroDivergenceAndNormalTrace {d : ℕ} (Ω : Set (Space d)) (v : Field d) : Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x in Ω, ∑ i : Fin d, v x i * coordinateDerivative i φ x) = 0

def frobeniusNorm {d : ℕ} (A : Fin d → Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

def SolvesStationaryInequality {d : ℕ} (Ω : Set (Space d)) (g : ℝ)
    (f u : Field d) (D : Gradient d) : Prop :=
  IsH1WithGradient Ω u D ∧ HasZeroDivergenceAndNormalTrace Ω u ∧
  ∀ (v : Field d) (Dv : Gradient d),
    IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
    (∫ x in Ω, ∑ i : Fin d, f x i * (v x i - u x i)) ≤
      (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, D x i j * (Dv x i j - D x i j)) +
      (∫ x in Ω, g * (frobeniusNorm (Dv x) - frobeniusNorm (D x)))

/-- The weak velocity lies in H² on all of Ω, including its boundary region. -/
theorem main :
    ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∀ i j k : Fin d, ∃ w : Space d → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w := by
  sorry

end

end OMA.S_arxiv_2404_18333
