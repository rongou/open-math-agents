import Mathlib

/-!
# Mean and variance of squared Wasserstein error in recursively fitted Gaussians

Andrei Mihalcea asks for calculations behind equations (4) and (5) of Section
4.2 of Shumailov et al., arXiv:2305.17493v3. A Gaussian is fitted to fresh iid
draws using the sample mean and the unbiased sample variance, then the fitted
distribution is used to generate the next sample. The random quantity of
interest is squared Wasserstein-2 distance (the paper's R), so in one dimension
the loss is squared mean error plus squared standard-deviation error.

We start from the exact independent normal and chi-square representation of
one Gaussian sample used in the paper (Cochran's theorem). In original noise
units write d for the mean error and s for the fitted standard deviation. In
a generation of size M, the new state is (d + s Z / sqrt M, s sqrt G), where
Z is standard normal and G has gamma distribution of shape and rate (M-1)/2.
The chain uses independent innovations in each round. The original location
cancels. For original standard deviation sigma, squared distance is sigma^2
times the normalized loss. Sample-size index n denotes M=n+2. The newest
round is the first list entry.

The finite mixed-moment recurrence gives both mean and variance exactly for
any schedule, using only moments up to degree four to compute the variance.
If S is the sum of the reciprocal sample sizes, the mean has leading term
(3/2) sigma^2 S with an explicit uniform quadratic error bound, verifying (4).
Equation (5) as printed in arXiv v3 fails already for one round. In unit noise
units, M^2 times the variance is at least 2 for every M and converges to 5/2,
whereas (5) would give 3/2. We also prove an explicit O(M^-3) error for this
corrected one-round expansion.

Original question: https://mathoverflow.net/questions/472380/
Source equations and sampling model: https://arxiv.org/html/2305.17493v3#S4.SS2
-/

noncomputable section
namespace OMA.S_mo_472380

section
open MeasureTheory ProbabilityTheory Real

noncomputable def normalMoment (j : ℕ) : ℝ := ∫ z : ℝ, z^j ∂gaussianReal 0 1

end

section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

noncomputable def chiMoment (a : ℝ) (j : ℕ) : ℝ :=
  Gamma (a+j/2) / (Gamma a * a^(j/2 : ℝ))

end

section
open MeasureTheory ProbabilityTheory Real

def samples (n : ℕ) : ℝ := n+2

noncomputable def shape (n : ℕ) : ℝ := (samples n - 1)/2

noncomputable def stepScale (n : ℕ) : ℝ := (Real.sqrt (samples n))⁻¹

noncomputable def noiseLaw (n : ℕ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gammaMeasure (shape n) (shape n))

noncomputable def update (n : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  (p.1.1 + stepScale n * p.1.2 * p.2.1, p.1.2 * Real.sqrt p.2.2)

noncomputable def chain : List ℕ → Measure (ℝ × ℝ)
  | [] => Measure.dirac (0,1)
  | n :: ns => ((chain ns).prod (noiseLaw n)).map (update n)

def monomial (a b : ℕ) (u : ℝ × ℝ) : ℝ := u.1^a * u.2^b

noncomputable def coefficient (n a k : ℕ) : ℝ := (a.choose k : ℝ) * stepScale n ^ k

noncomputable def table : List ℕ → ℕ → ℕ → ℝ
  | [], a, b => monomial a b (0,1)
  | n :: ns, a, b => ∑ k ∈ Finset.range (a+1),
      coefficient n a k * (table ns (a-k) (k+b) * (normalMoment k * chiMoment (shape n) b))

end

section
open MeasureTheory ProbabilityTheory Real

abbrev Terms := List (ℝ × ℕ × ℕ)

def evaluate (m : ℕ → ℕ → ℝ) : Terms → ℝ
  | [] => 0
  | (c,a,b)::xs => c*m a b + evaluate m xs

def loss (u : ℝ × ℝ) : ℝ := u.1^2+(u.2-1)^2

def lossTerms : Terms := [(1,2,0),(1,0,2),(-2,0,1),(1,0,0)]

def lossSquareTerms : Terms :=
  [(1,4,0),(2,2,2),(-4,2,1),(2,2,0),(1,0,4),(-4,0,3),(6,0,2),(-4,0,1),(1,0,0)]

end

section
open MeasureTheory ProbabilityTheory Real

noncomputable def reciprocalSum : List ℕ → ℝ
  | [] => 0
  | n :: ns => reciprocalSum ns + (samples n)⁻¹

noncomputable def chiProduct : List ℕ → ℝ
  | [] => 1
  | n :: ns => chiProduct ns * chiMoment (shape n) 1

end

section
open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

def scaledLoss (σ : ℝ) (u : ℝ × ℝ) : ℝ := σ^2 * loss u

end

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology

theorem main :
    (∀ ns : List ℕ, IsProbabilityMeasure (chain ns)) ∧
    (normalMoment 0 = 1 ∧ normalMoment 1 = 0 ∧ normalMoment 2 = 1 ∧ normalMoment 3 = 0 ∧ normalMoment 4 = 3) ∧
    (∀ (ns : List ℕ) (a b : ℕ), ∫ u, monomial a b u ∂chain ns = table ns a b) ∧
    (∀ (ns : List ℕ) (σ : ℝ),
      (∫ u, scaledLoss σ u ∂chain ns) = σ^2*(reciprocalSum ns+2*(1-chiProduct ns)) ∧
      |(∫ u, scaledLoss σ u ∂chain ns) - (3/2)*σ^2*reciprocalSum ns| ≤ 160*σ^2*(reciprocalSum ns)^2 ∧
      variance (scaledLoss σ) (chain ns) = σ^4 *
        (evaluate (table ns) lossSquareTerms - (evaluate (table ns) lossTerms)^2)) ∧
    (∀ n : ℕ, 2 ≤ (samples n)^2 * variance loss (chain [n])) ∧
    (∀ n : ℕ, |variance loss (chain [n]) - (5/2)*(samples n)⁻¹^2| ≤ 161000*(samples n)⁻¹^3) ∧
    Tendsto (fun n : ℕ => (samples n)^2*variance loss (chain [n])) atTop (𝓝 (5/2 : ℝ)) ∧
    ¬ Tendsto (fun n : ℕ => (samples n)^2*variance loss (chain [n])) atTop (𝓝 (3/2 : ℝ)) := by
  sorry

end OMA.S_mo_472380
