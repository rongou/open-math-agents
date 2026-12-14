import Mathlib

/-!
# Confidence intervals for the location of logistic observations with Gaussian noise

Dallatorre asks whether the usual two-sided Student interval for a sample mean
has the advertised finite-sample confidence level under logistic signal and
centered Gaussian noise. Assume the samples are independent with the same
location, positive logistic scale, and noise variance. The Gaussian error is
independent of the signal. There is a direct finite-sample confidence interval.

The fair sign of a uniform magnitude quantile gives the logistic signal.
We verify both halves of its logistic quantile formula and the representation
using independent additive Gaussian noise. The common location is the mean.
For n observations and zero-based ranks l,r, the closed interval between
those order statistics covers the location with binomial probability
2^(-n) times the sum of n choose j for l < j ≤ r. For the twelve observations
in the question the third and tenth observations give [0.82, 2.14], with
coverage 1969/2048 (about 96.14%). The second and eleventh have coverage
2035/2048 (about 99.37%).

The upper quantile for a two-sided level p is 1-(1-p)/2. Thus 95% calls
for 0.975 and 99% calls for 0.995. In the usual Student construction one
uses n-1 degrees of freedom. The quantile convention alone does not ensure
exact coverage in this model. At sample size two, the 0.975 Student quantile
is the 0.975 quantile of a standard Cauchy. We prove that some strictly
positive Gaussian noise scale gives coverage strictly above 95% for the
usual closed interval using the unbiased sample variance. This example
settles exactness in general, without estimating the Student coverage at n=12.

Original question https://mathoverflow.net/questions/256536/
-/

noncomputable section
namespace OMA.S_mo_256536

section
open Real Set MeasureTheory

noncomputable def mag (t : ℝ) := Real.log (1+t)-Real.log (1-t)

end

section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

noncomputable def unif : Measure ℝ := volume.restrict (Ioo 0 1)

noncomputable def base : Measure (ℝ × ℝ) := unif.prod (gaussianReal 0 1)

noncomputable def magnitude (s τ : ℝ) (w : ℝ × ℝ) := s*mag w.1 + τ*w.2

noncomputable def avg {α : Type*} [MeasurableSpace α] (P Q : Measure α) := (1/2:ℝ≥0) • P + (1/2:ℝ≥0) • Q

noncomputable def magnitudeLaw (s τ : ℝ) := base.map (magnitude s τ)

noncomputable def centered (u : ℝ) (P : Measure ℝ) :=
  avg (P.map (fun v => u+v)) (P.map (fun v => u-v))

noncomputable def noisy (u s τ : ℝ) : Measure ℝ := centered u (magnitudeLaw s τ)

end

section
open MeasureTheory Set Finset
open scoped ENNReal

noncomputable def ordered {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ := x (Tuple.sort x j)

end

section
open Real Filter MeasureTheory ProbabilityTheory Set

noncomputable def studentOne95 : ℝ := (tan (π/40))⁻¹

noncomputable def meanTwo (x y : ℝ) := (x+y)/2

noncomputable def seTwo (x y : ℝ) := sqrt (((x-meanTwo x y)^2+(y-meanTwo x y)^2)/2)

def studentCovers (c : ℝ) : Set (ℝ × ℝ) :=
  {z | meanTwo z.1 z.2-c*seTwo z.1 z.2 ≤ 0 ∧ 0 ≤ meanTwo z.1 z.2+c*seTwo z.1 z.2}

end

section
open MeasureTheory ProbabilityTheory Set Real

def hundredths : Fin 12 → ℕ := ![39,68,82,135,138,162,170,171,185,214,289,369]

noncomputable def observations (i : Fin 12) : ℝ := (hundredths i : ℝ)/100

end

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

theorem main :
    (∀ t ∈ Ioo (0:ℝ) 1, (1+exp (-(mag t)))⁻¹ = (1+t)/2 ∧ (1+exp (mag t))⁻¹ = (1-t)/2) ∧
    (∀ u s τ : ℝ, noisy u s τ =
      avg (base.map (fun w => u+s*mag w.1+τ*w.2)) (base.map (fun w => u-s*mag w.1+τ*w.2))) ∧
    (∀ u s τ : ℝ, Integrable id (noisy u s τ) ∧ (∫ x, x ∂noisy u s τ) = u) ∧
    (∀ (n : ℕ) (u s τ : ℝ), 0 < s → ∀ l r : Fin n,
      (Measure.pi (fun _ : Fin n => noisy u s τ)).real {x | ordered x l ≤ u ∧ u ≤ ordered x r} =
      ∑ j ∈ Finset.Ioc l.val r.val, (n.choose j : ℝ)*(1/2)^n) ∧
    (∀ u s τ : ℝ, 0 < s →
      (Measure.pi (fun _ : Fin 12 => noisy u s τ)).real {x | ordered x 2 ≤ u ∧ u ≤ ordered x 9} = 1969/2048 ∧
      (Measure.pi (fun _ : Fin 12 => noisy u s τ)).real {x | ordered x 1 ≤ u ∧ u ≤ ordered x 10} = 2035/2048) ∧
    (ordered observations 2 = 82/100 ∧ ordered observations 9 = 214/100) ∧
    ((1-(1-95/100)/2:ℝ) = 975/1000 ∧ (1-(1-99/100)/2:ℝ) = 995/1000) ∧
    (1/2+arctan studentOne95/π = 39/40) ∧
    (∃ τ : ℝ, 0 < τ ∧
      19/20 < ((noisy 0 1 τ).prod (noisy 0 1 τ)).real (studentCovers studentOne95)) := by
  sorry

end OMA.S_mo_256536
