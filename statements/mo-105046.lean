import Mathlib

/-!
# Confusion about rational maps and Fatou components

Source: https://mathoverflow.net/questions/105046
Asker: idiot_1337

Let U be a connected, non-simply-connected open subset of the Fatou set of
a rational map f. If f(U) is simply connected and bounded away from infinity,
each connected component of the sphere minus U that meets the Julia set
contains a pole of f. Alexandre Eremenko confirms the claim at
https://mathoverflow.net/questions/105046#comment270347_105046.

The opening hypothesis uses a rational map and the complement is taken in
the Riemann sphere. We use the one-point compactification of ℂ and evaluate
a rational function there by extending its reduced polynomial quotient,
using the two degrees and leading coefficients at infinity. We impose no
degree bound, as the opening hypothesis specifies none. A pole is a
preimage of infinity on the sphere, including a pole at infinity itself.
Fatou membership is local normality of the iterates, meaning that each
sequence of iterates has a subsequence converging locally uniformly in the
sphere uniformity on an open neighborhood. The Julia set is the complement.
Here U is an open subset as in the opening hypothesis, with simple
connectedness taken in the subspace topology. Bounded away from infinity
means that infinity is outside the closure of f(U), as in the sentence
describing the points eligible to replace infinity.

Not stated here: The Möbius-conjugation observation concerns replacement
of infinity and is separate from the pole claim stated above.

Numerical controls: For f(z) = 1/z², take U to be the exterior of the closed
unit disk on the sphere with the closed disk of radius 1/4 centered at 2
removed. Compared sampled f(U) with the open unit disk by evaluating
exterior points and testing both inverse images of 320 target points.
Checked f(∞) = 0 and f(0) = ∞ separately. Compared sampled iterates on the
unit circle and on both sides with the expected Julia circle. The closed
unit disk meets that circle and contains the pole 0. The disk centered at
2 lies strictly outside the Julia circle.
-/

namespace OMA.S_mo_105046

open Set Filter
open scoped OnePoint

abbrev Sphere := OnePoint ℂ

/-- Evaluation of a rational function on the Riemann sphere. -/
noncomputable def sphereMap (f : RatFunc ℂ) : Sphere → Sphere := by
  classical
  exact fun
    | OnePoint.some z =>
        if f.denom.eval z = 0 then ∞ else OnePoint.some (f.num.eval z / f.denom.eval z)
    | ∞ =>
        if f.denom.natDegree < f.num.natDegree then ∞
        else if f.num.natDegree = f.denom.natDegree then
          OnePoint.some (f.num.leadingCoeff / f.denom.leadingCoeff)
        else OnePoint.some 0

/-- The open locus on which the family of iterates is normal. -/
def fatouSet (f : Sphere → Sphere) : Set Sphere :=
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  {z | ∃ V : Set Sphere, IsOpen V ∧ z ∈ V ∧
    ∀ n : ℕ → ℕ, ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ g : Sphere → Sphere,
        TendstoLocallyUniformlyOn (fun j => f^[n (k j)]) g atTop V}

def juliaSet (f : Sphere → Sphere) : Set Sphere :=
  (fatouSet f)ᶜ

theorem main :
    ∀ (f : RatFunc ℂ) (U : Set Sphere),
      IsOpen U → IsConnected U → ¬ IsSimplyConnected U →
      U ⊆ fatouSet (sphereMap f) → IsSimplyConnected (sphereMap f '' U) →
      ∞ ∉ closure (sphereMap f '' U) →
      ∀ z ∈ Uᶜ, (connectedComponentIn Uᶜ z ∩ juliaSet (sphereMap f)).Nonempty →
      ∃ p ∈ connectedComponentIn Uᶜ z, sphereMap f p = ∞ := by
  sorry

end OMA.S_mo_105046
