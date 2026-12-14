import Mathlib

/-!
# Convergence rates for expansions in orthogonal polynomials

MathOverflow 297770 asks if a smooth response to absolutely continuous
random inputs has an exponentially convergent generalized polynomial chaos
expansion. A single input with the arcsine law on [-1,1] gives a
counterexample. Its degree-ordered normalized Chebyshev polynomials form
a complete orthonormal system. The root mean square error of the first N
Fourier terms tends to zero for our globally smooth real function. For
every C and every 0 < q < 1, it exceeds C q^N at every sufficiently large N.

For any real Hilbert basis, the squared truncation error equals the sum of
the squared omitted coefficients. In particular a geometric coefficient
bound gives a geometric truncation bound with an explicit constant.

Source: jum, https://mathoverflow.net/questions/297770/
Lean formalization by @jh005479-sudo using Mathlib.
-/

noncomputable section
namespace OMA.S_mo_297770

section
open Real Filter Set Polynomial Polynomial.Chebyshev
open scoped Topology

def cheb (n : ℕ) (x : ℝ) := (T ℝ n).eval x

end

section
open Real Set MeasureTheory Polynomial Polynomial.Chebyshev
open scoped ENNReal NNReal

def law : Measure ℝ := ENNReal.ofReal π⁻¹ • measureT

def basis (n : ℕ) (x : ℝ) : ℝ := (if n=0 then 1 else √2) * cheb n x

end

section
open Real Filter Set Polynomial Polynomial.Chebyshev MeasureTheory
open scoped Topology

def coordinate (g : ℝ → ℝ) (k : ℕ) : ℝ := ∫ x, g x * basis k x ∂law

def projection (g : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range N, coordinate g k * basis k x

def rms (g : ℝ → ℝ) : ℝ := √(∫ x, (g x)^2 ∂law)

end

section
open Filter
open scoped InnerProductSpace Topology

def truncate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (v : H) (N : ℕ) : H :=
  ∑ k ∈ Finset.range N, (b.repr v k) • b k

end

open Real Filter Set Polynomial Polynomial.Chebyshev MeasureTheory Submodule
open scoped Topology ContDiff ENNReal

theorem main :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
       (b : HilbertBasis ℕ ℝ H) (v : H) (N : ℕ),
       ‖v-truncate b v N‖^2 = ∑' k, if k<N then 0 else (b.repr v k)^2) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
       (b : HilbertBasis ℕ ℝ H) (v : H) (q C : ℝ), 0 ≤ q → q<1 → 0 ≤ C →
       (∀ k, |b.repr v k| ≤ C*q^k) → ∀ N, ‖v-truncate b v N‖^2 ≤ C^2*(q^2)^N/(1-q^2)) ∧
    IsProbabilityMeasure law ∧ law ≪ volume ∧
    (∀ n : ℕ, ∃ p : ℝ[X], p.natDegree=n ∧ ∀ x, p.eval x=basis n x) ∧
    (∀ m n : ℕ, (∫ x, basis m x*basis n x ∂law) = if m=n then 1 else 0) ∧
    (∀ (f : ℝ → ℝ), MemLp f 2 law → ∀ ε : ℝ, 0<ε →
       ∃ v ∈ span ℝ (range basis), rms (fun x => f x-v x)<ε) ∧
    (∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ MemLp g 2 law ∧
       Tendsto (fun N => rms (fun x => g x-projection g N x)) atTop (𝓝 0) ∧
       ∀ q : ℝ, 0<q → q<1 → ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
         C*q^N < rms (fun x => g x-projection g N x)) := by
  sorry

end OMA.S_mo_297770
