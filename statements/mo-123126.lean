import Mathlib

/-!
# Do isogenies with rational kernels tend to be surjective?

Source: https://mathoverflow.net/questions/123126 (Stefan Keil)
Credit: @Eloitor

Keil asks about both 50% and 100%. We formulate the 100% possibility as
a conjecture. The reported 91.2% is an observation at height 100.

We count all nonzero rational parameters as in the question. Database 2
of Keil and Kloosterman (Table 2 and p. 433) counts positive representatives.
These give exactly the same proportion at every height bound. Indeed,
d ↦ -1/d pairs the two signs at equal height, and the rational isomorphism
E_{-1/d} → E_d given by (x,y) ↦ (d²x - d, d² - d³(x + y)) identifies
their rational 5-torsion subgroups and thus their quotient maps.
See https://msp.org/obs/2013/1-1/obs-v1-n1-p21-s.pdf.
-/

namespace OMA.S_mo_123126

open WeierstrassCurve
open scoped Classical

/-- The family with the point (0,0) of order five for nonzero d. -/
def E (d : ℚ) : WeierstrassCurve ℚ :=
  ⟨d + 1, d, d, 0, 0⟩

/-- The rank condition is on the Mordell-Weil group. The bounds use the
reduced numerator and denominator of the parameter. -/
def rankOneFamily (B : ℕ) : Set ℚ :=
  {d | d ≠ 0 ∧ d.num.natAbs ≤ B ∧ d.den ≤ B ∧
    (E d).IsElliptic ∧ Module.finrank ℤ ((E d).toAffine.baseChange ℚ).Point = 1}

/-- Write H for the rational points killed by five, the kernel of η.
Over the algebraic closure, η identifies E' with E/H on points. Hence Q
represents a rational point of E' exactly when every σQ - Q belongs to H.
This allows rational cosets even when they have no rational representative.

Surjectivity modulo torsion means that each such Q differs from a rational
point by a torsion point. Indeed, η(Q - P) is torsion iff Q - P is torsion
since H is finite. The same fact gives injectivity on the free parts. -/
def surjectiveModTorsion (d : ℚ) : Prop :=
  let ι := Affine.Point.baseChange (W' := (E d).toAffine) ℚ (AlgebraicClosure ℚ)
  ∀ Q : ((E d).toAffine.baseChange (AlgebraicClosure ℚ)).Point,
    (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      ∃ T : ((E d).toAffine.baseChange ℚ).Point, (5 : ℕ) • T = 0 ∧
        Affine.Point.map (W' := (E d).toAffine) σ.toAlgHom Q - Q = ι T) →
    ∃ P : ((E d).toAffine.baseChange ℚ).Point, IsOfFinAddOrder (Q - ι P)

/-- Does the proportion of rank-one curves for which η induces an
isomorphism on the free parts tend to one as the height bound grows? -/
theorem main :
    Filter.Tendsto (fun B : ℕ =>
      ({d ∈ rankOneFamily B | surjectiveModTorsion d}.ncard : ℝ) /
        (rankOneFamily B).ncard) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mo_123126
