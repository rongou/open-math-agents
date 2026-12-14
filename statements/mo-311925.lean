import Mathlib

/-!
# Volume of critical points decreases under symmetric decreasing rearrangement

MathOverflow question by big_huong
https://mathoverflow.net/questions/311925

The question asks for the comparison stated in Burchard's lecture notes. The
Lebesgue measure of the positive critical set of the symmetric decreasing
rearrangement is at most that of the original function.
https://www.math.utoronto.ca/almut/rearrange.pdf

Section 1.1 defines the rearrangement for a nonnegative measurable function
on Euclidean space whose positive superlevel sets have finite volume. The
definition below uses the supremum of the heights whose rearranged superlevel
ball contains the point, equivalently the integral of the indicators of those
nested balls. We take dimension at least one, as usual for these centered
balls. If the supremum is infinite at the origin, its Lean real value there
has no effect on the volume comparison.

The cited assertion occurs in the proof of Theorem 4.7, which takes
(f in W^{1,p}) for (1 le p le infty). We use the characterization
by a representative absolutely continuous on compact intervals of almost
every coordinate line, with the function and its partial derivatives in
(L^p). The partial derivatives give the weak gradient almost everywhere.
For the rearrangement the ordinary differential represents its weak gradient
almost everywhere, since its monotone radial profile is differentiable
almost everywhere. The comparison in the notes is used in (1.8) on
positive level windows. We count critical points at all positive heights,
including any plateau at the top.

Midpoint grid checks compared the positive critical volumes before and
after rearranging a translated trapezoid (2 and 2), two separated tents
of unequal heights (0 and 0), and a translated radial ramp with a disk
plateau in dimension two (3.141824 on each side, versus π). The first two
checks also compared superlevel volumes at six positive levels.
-/

namespace OMA.S_mo_311925

open MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def coordinateLine {n : ℕ} (f : Space n → ℝ)
    (i : Fin n) (x : Space n) (t : ℝ) : ℝ :=
  f (x + t • EuclideanSpace.single i 1)

noncomputable def partialDerivative {n : ℕ} (f : Space n → ℝ)
    (i : Fin n) (x : Space n) : ℝ :=
  deriv (coordinateLine f i x) 0

def SobolevRepresentative {n : ℕ} (p : ENNReal) (f : Space n → ℝ) : Prop :=
  MemLp f p volume ∧
    ∀ i : Fin n,
      (∀ᵐ x ∂volume, ∀ a b : ℝ, AbsolutelyContinuousOnInterval (coordinateLine f i x) a b) ∧
      MemLp (partialDerivative f i) p volume

noncomputable def rearranged {n : ℕ} (f : Space n → ℝ) (x : Space n) : ℝ :=
  sSup (insert 0 {t : ℝ | 0 < t ∧
    volume (Metric.ball (0 : Space n) ‖x‖) < volume {y : Space n | t < f y}})

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (p : ENNReal), 1 ≤ p →
    ∀ (f : Space n → ℝ), SobolevRepresentative p f →
    (∀ x, 0 ≤ f x) →
    (∀ t : ℝ, 0 < t → volume {x | t < f x} < ⊤) →
    volume {x | 0 < rearranged f x ∧
      HasFDerivAt (rearranged f) (0 : Space n →L[ℝ] ℝ) x} ≤
      volume {x | 0 < f x ∧ ∀ i : Fin n, partialDerivative f i x = 0} := by
  sorry

end OMA.S_mo_311925
