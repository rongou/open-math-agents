import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Probability of a radius-two bound on Gaussian polynomial roots

Source: AgnostMystic, https://mathoverflow.net/questions/439380 (26 January 2023).
Credit: @DanielSiwecki (AI-assisted).

We assume the nonleading coefficients are independent standard real
Gaussians. The source asks for the probability that all complex roots
of the monic degree-n polynomial have modulus at most two, and its
asymptotic behavior. This formulation supplies finite-degree bounds
and existence and nontrivial bounds of the limiting probability.
It does not claim to determine the exact limiting constant.

Write the reversed polynomial as 1 + sum_{j=1}^n A_j w^j, with iid
standard normal coefficients (reversal does not change their law).
The event in question is absence of zeros in |w| < 1/2. If the sum
of |A_j|*2^(-j) is less than one, the reversed polynomial cannot vanish
on the closed disk. Markov's inequality gives the lower bound, using
E|A_j| = sqrt(2/pi). Conversely if the reversed polynomial at 1/2 is
negative, continuity along the real interval from 0 gives a root in
(0,1/2). Its value there is normal with mean 1 and variance
(1-4^(-n))/3, giving the upper bound.

For convergence, couple the reversed polynomials by a single iid
sequence. The infinite series converges almost surely uniformly on
every compact subdisk of |w|<1: for each r<1 the expectation of
sum_j |A_j| r^j is finite. Almost surely the limit has no zero on
|w|=1/2. To see this, condition on coefficients from j=3 onward.
At any nonreal boundary point the first two real coefficients are
uniquely determined by the complex zero equation, since w and w^2
are linearly independent over the reals there. As the boundary angle
varies away from the two real points, these solutions form a smooth
curve of planar Lebesgue measure zero (use countably many compact
arcs). The first two Gaussian coefficients have a joint density.
At the two real boundary points the limit value is a nondegenerate
normal random variable. Uniform convergence and Rouche's theorem now
imply eventual equality of the zero counts in the disk, hence bounded
convergence of the probabilities. Taking limits gives the two bounds.
The reciprocal-series interpretation was also suggested by fedja in
the source discussion. The Lean theorem is a statement, not a checked
proof; the proof rationale above records the intended argument.
-/

namespace OMA.S_mo_439380

open MeasureTheory ProbabilityTheory Filter

noncomputable def coeffLaw (n : Nat) : Measure (Fin n -> Real) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

noncomputable def monicPoly (n : Nat) (a : Fin n -> Real) (z : Complex) : Complex :=
  z ^ n + Finset.univ.sum (fun k : Fin n => Complex.ofReal (a k) * z ^ k.val)

def rootBound (n : Nat) (a : Fin n -> Real) : Prop :=
  forall z : Complex, monicPoly n a z = 0 -> norm z <= 2

noncomputable def probBound (n : Nat) : Real :=
  (coeffLaw n (fun a => rootBound n a)).toReal

noncomputable def normalCDF (x : Real) : Real :=
  (gaussianReal 0 1 (Set.Iic x)).toReal

theorem main :
    (forall n : Nat, 0 < n ->
      1 - Real.sqrt (2 / Real.pi) * (1 - 1 / (2 : Real)^n) <= probBound n /\
      probBound n <= normalCDF (Real.sqrt (3 / (1 - 1 / (4 : Real)^n)))) /\
    (exists L : Real, Tendsto probBound atTop (nhds L) /\
      1 - Real.sqrt (2 / Real.pi) <= L /\ L <= normalCDF (Real.sqrt 3)) := by
  sorry

end OMA.S_mo_439380