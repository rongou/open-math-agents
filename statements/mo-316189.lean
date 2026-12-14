import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Poissonizing the generator of a discrete-time Markov chain

MathOverflow question https://mathoverflow.net/questions/316189/how-can-we-treat-the-generator-of-a-discrete-time-markov-chain-as-the-generator

Let P be the one-step transition operator of the full chain and let f be bounded.
Writing a_k = P^k f(x), the Poisson-clock expectation at time t ≥ 0 is

    exp(-rt) sum_k a_k (rt)^k/k! .

The chain at the independent Poisson clock of rate r is time-homogeneous Markov.
Given the clock and chain history up to t, the future count increment is Poisson
of mean rs over a further time s, independent of the history. Given the chain
state at its current index, the future skeleton follows the same kernel P.
Conditioning on the count increment gives the semigroup above. Its derivative
at zero is r(a_1 - a_0) = r(P-I)f(x). The generator is therefore the scaled
discrete one-step difference. Taking r=n matches the time spacing 1/n.
The code checks the derivative for any bounded sequence, by bounding the sum
of terms of order two and higher. It also checks the concrete finite Markov
kernel corollary and its iterated boundedness.

Use the same skeleton for the Poisson and deterministic clocks. For independent
rate-one exponential interarrival times with partial sums S_k and S_0=0, the
rate-n clock jumps at S_k/n. The strictly increasing piecewise-linear clock
lambda_n sends k/n to S_k/n. It is an increasing homeomorphism of the nonnegative
half-line. On each half-open cell [k/n,(k+1)/n) it lands in
[S_k/n,S_(k+1)/n), so evaluating the Poissonized process at lambda_n(t) gives
exactly the deterministically sped-up chain at t. The strong law gives S_k/k→1.
For k of order at most n, split into finitely many early k and the tail where
|S_k-k| ≤ epsilon*k. The clock discrepancy between knots is bounded by the
larger endpoint discrepancy. Thus lambda_n approaches the identity uniformly
on each compact time interval almost surely. The code checks the homeomorphism,
exact path identity, strong-law-to-uniform estimate, and deterministic
composition estimate at any continuous limiting path.

This transfers weak convergence when the process limit is continuous. Joint
convergence of the Poissonized path and the clocks follows because the latter
converge in probability to the deterministic identity. Skorokhod J1 convergence
to a continuous path implies local uniform convergence, and the composition map
is continuous there by uniform continuity on a slightly larger time interval.
The continuous mapping theorem therefore gives the same limit for the
deterministically sped-up chain. The probabilistic strong law and Skorokhod
continuous mapping theorem supply the standard probabilistic inputs.

In the application on pages 113–114 of Roberts, Gelman and Gilks (1997),
let Z_n be the full Poissonized chain and U_n its first coordinate. For a
one-coordinate test f, let F(x)=f(x_1). The finite-n martingale is
f(U_n(t)) - f(U_n(0)) - integral_0^t G_n F(Z_n(s)) ds, with respect to the
full chain filtration. The projected coordinate need not itself be Markov.
The generator comparison in the paper lets the time integral be replaced
in the limit by integral_0^t G f(U_n(s)) ds on typical trajectories, with
G the one-dimensional Langevin generator. The martingale-problem convergence
criterion applies to these tests using the full finite-n filtration, and
uniqueness identifies the continuous limiting diffusion. This explains the
role of Ethier and Kurtz, Chapter 4, Corollary 8.7. The paper proves the
model-specific generator estimates. The generator and clock identities here
are the classical Poissonization argument.
https://sites.stat.columbia.edu/gelman/research/published/theory7.pdf
-/

namespace OMA.S_mo_316189

noncomputable section

open Filter Set
open scoped Topology BigOperators

def momentSeries (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, a k * (u ^ k / (k.factorial : ℝ))

def poissonized (rate : ℝ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-rate * t) * momentSeries a (rate * t)

def kernelExpectation {A : Type*} [Fintype A] (P : A → A → ℝ)
    (f : A → ℝ) (x : A) : ℝ :=
  ∑ y : A, P x y * f y

def iteratedExpectation {A : Type*} [Fintype A] (P : A → A → ℝ)
    (f : A → ℝ) : ℕ → A → ℝ
  | 0 => f
  | k + 1 => kernelExpectation P (iteratedExpectation P f k)

def gridIndex (n : ℕ) (t : ℝ) : ℕ := ⌊(n : ℝ) * t⌋₊

def fraction (n : ℕ) (t : ℝ) : ℝ := (n : ℝ) * t - (gridIndex n t : ℝ)

def interpolatedClock (n : ℕ) (S : ℕ → ℝ) (t : ℝ) : ℝ :=
  (1 - fraction n t) * (S (gridIndex n t) / n) +
    fraction n t * (S (gridIndex n t + 1) / n)

theorem main :
    (∀ (rate : ℝ) (a : ℕ → ℝ) (M : ℝ), 0 ≤ M → (∀ k, |a k| ≤ M) →
      HasDerivAt (poissonized rate a) (rate * (a 1 - a 0)) 0) ∧
    (∀ (A : Type*) [Fintype A] (P : A → A → ℝ), (∀ x y, 0 ≤ P x y) →
      (∀ x, ∑ y : A, P x y = 1) → ∀ (f : A → ℝ) (M : ℝ), 0 ≤ M →
      (∀ x, |f x| ≤ M) → ∀ (x : A) (rate : ℝ),
      HasDerivAt (poissonized rate (fun k => iteratedExpectation P f k x))
        (rate * (kernelExpectation P f x - f x)) 0) ∧
    (∀ (n : ℕ), 0 < n → ∀ (S : ℕ → ℝ) (k : ℕ),
      interpolatedClock n S ((k : ℝ) / n) = S k / n) ∧
    (∀ (n : ℕ), 0 < n → ∀ (S : ℕ → ℝ), StrictMono S →
      S 0 = 0 → Tendsto S atTop atTop →
      ∃ e : Ici (0 : ℝ) ≃ₜ Ici (0 : ℝ),
        ∀ t : Ici (0 : ℝ), (e t : ℝ) = interpolatedClock n S t) ∧
    (∀ (A : Type*) (n : ℕ), 0 < n → ∀ (S : ℕ → ℝ), StrictMono S →
      ∀ (path : ℕ → A) (count : ℝ → ℕ),
      (∀ u k, S k / n ≤ u → u < S (k + 1) / n → count u = k) →
      ∀ t : ℝ, 0 ≤ t →
        path (count (interpolatedClock n S t)) = path (gridIndex n t)) ∧
    (∀ S : ℕ → ℝ, Tendsto (fun k : ℕ => S k / (k : ℝ)) atTop (𝓝 1) →
      ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
        |interpolatedClock n S t - t| ≤ ε) ∧
    (∀ (A : Type*) [PseudoMetricSpace A] (S : ℕ → ℝ), StrictMono S → S 0 = 0 →
      Tendsto (fun k : ℕ => S k / (k : ℝ)) atTop (𝓝 1) →
      ∀ (Y : ℕ → ℝ → A) (X : ℝ → A) (T : ℝ), 0 ≤ T →
      ContinuousOn X (Icc (0 : ℝ) (T + 1)) →
      (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) (T + 1),
        dist (Y n t) (X t) ≤ ε) →
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T,
        dist (Y n (interpolatedClock n S t)) (X t) ≤ ε) := by
  sorry

end

end OMA.S_mo_316189
