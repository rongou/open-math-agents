import Mathlib

namespace OMA.S_mo_401286

open scoped ContDiff

def toricBoundary (a : ℝ) (f : ℝ → ℝ) : Set (ℂ × ℂ) :=
  {z | Real.pi * Complex.normSq z.1 ∈ Set.Icc 0 a ∧
    Real.pi * Complex.normSq z.2 = f (Real.pi * Complex.normSq z.1)}

def SmoothContactBoundary (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ z ∈ toricBoundary a f,
    ∃ (U : Set (ℂ × ℂ)) (ρ : ℂ × ℂ → ℝ),
      IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧
      (∀ w ∈ U, w ∈ toricBoundary a f ↔ ρ w = 0) ∧
      0 < fderiv ℝ ρ z z

noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

noncomputable def orbit (f : ℝ → ℝ) (x : ℝ) (v : ℤ × ℤ) (α : ℝ × ℝ)
    (t : ℝ) : ℂ × ℂ :=
  ((Real.sqrt (x / Real.pi) : ℂ) * phase (α.1 - (v.2 : ℝ) * t),
   (Real.sqrt (f x / Real.pi) : ℂ) * phase (α.2 + (v.1 : ℝ) * t))

def IsReebLabel (f : ℝ → ℝ) (x : ℝ) (v : ℤ × ℤ) : Prop :=
  0 < v.1 ∧ v.2 < 0 ∧ Nat.Coprime v.1.natAbs v.2.natAbs ∧
    HasDerivAt f ((v.2 : ℝ) / (v.1 : ℝ)) x

noncomputable def meridianMap (f : ℝ → ℝ) (y : ℝ) (w : ℤ × ℤ)
    (β : ℝ × ℝ) (z : ℂ × ℂ) : ℂ :=
  (z.1 / ((Real.sqrt (y / Real.pi) : ℂ) * phase β.1)) ^ w.1.toNat -
    (z.2 / ((Real.sqrt (f y / Real.pi) : ℂ) * phase β.2)) ^ (-w.2).toNat

noncomputable def winding (g : ℝ → ℂ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (deriv g t / g t).im) / (2 * Real.pi)

noncomputable def linking (f : ℝ → ℝ) (x y : ℝ) (v w : ℤ × ℤ)
    (α β : ℝ × ℝ) : ℝ :=
  winding (meridianMap f y w β ∘ orbit f x v α)

/--
MathOverflow https://mathoverflow.net/questions/401286, asked by kvicente.

The signed linking number of any two disjoint embedded Reeb orbits on
interior moment fibers is the minimum of the two products in the question.

The question specifies the moment map with coordinates π times squared
complex moduli and says to take any orbit in the indicated fiber. We use
those moduli, arbitrary starting phases in turns, and a period of one
after positive rescaling. Disjointness allows distinct orbits in the
same fiber and excludes linking an orbit with itself.

The asker's follow-up at https://math.stackexchange.com/a/4220601,
linked from the MathOverflow comment, explicitly uses a concave toric
domain and increasing profile slopes.
Accordingly the profile is convex. The question's isotopy through the
family of tori to the axial circles uses a continuous profile up to the
endpoints. Its interval, endpoint values and positivity are as stated.

The title calls the boundary S³ diffeomorphic, and the question describes
Reeb orbits on both the interior tori and the axial circles. We require
the moment graph preimage to be a smooth hypersurface transverse to
the radial Liouville field at every point, including the axial circles.
The local defining function has positive derivative in the outward radial
direction. This is the smooth contact boundary for the standard form in
§3.1 of the cited paper. The convex decreasing profile meets each ray
from the origin once, so radial projection identifies this boundary
smoothly with S³.
For example, f(x) = max(3 − 2x, 2 − x) on [0,2] fails this
condition at the whole fiber over the corner (1,1).

The question locates its formula on page 24 of https://arxiv.org/pdf/1310.6647.
Section 3.3, Step 1 there takes v₁ positive and primitive with v₂ = f′(x)v₁.
For the standard contact form from that section, in complex angle turns
the restriction is x dθ₁ + f(x) dθ₂. Its Reeb direction satisfies
θ₁′ + f′(x) θ₂′ = 0. Thus the complex windings are (−v₂,v₁),
and the contact form on this vector is the positive constant
f(x)v₁ − xv₂. Dividing the tangent by this constant gives the
Reeb vector field, so the period-one loop follows the forward Reeb flow.
Convexity and the positive interior profile ending at zero give f′(x) < 0.

Linking is computed as the winding of a positive meridian map of the
second knot, with the boundary orientation from the complex coordinates
and the positive Hopf sign in the question. In the two normalized complex
coordinates centered at the starting phases of that knot, the map is
the first coordinate to power w₁ minus the second to power −w₂.
Its zero locus on the toric boundary is that knot. Equality of the
moduli of the two terms forces the moment coordinate y, since the
first modulus increases and the second decreases with x. On that fiber
the phase equality gives the primitive circle. Along increasing x the
real part increases at a zero, and the transverse angular differential
of the imaginary part is a positive multiple of w₁ dθ₁ + w₂ dθ₂.
Together with the positive tangent (−w₂,w₁) this gives local meridian
degree +1 in the boundary orientation dx ∧ dθ₁ ∧ dθ₂.
Thus winding along the first knot computes the signed linking number.

Numerical controls used f(x) = (2 − x)(3 − x) on [0,2]. We checked
the angular Reeb equation and compared the winding integral with the
Gauss linking integral after radial and oriented stereographic
projection and with the proposed minimum. At x = 3/4 and y = 5/4
the labels (2,−7) and (2,−5) with phases (0,0) and (0.03,0.07)
gave 10, also with the two orbits exchanged. At x = y = 1 the
label (1,−3) with phases (0,0) and (0,1/4) gave 3. The two
integrals agreed with the minimum within 10⁻¹⁰ in all three runs
using 384 midpoint samples per parameter.
With the same checks and resolution, f(x) = (2 − x)(5/2 − x)
on [0,2] gave 1 for x = 5/4 and y = 7/4, with the labels
(1,−2) and (1,−1) and phases (0,0) and (0.03,0.07).

Not stated here: the three formulas involving at least one axial orbit.
The question identifies the two-interior-orbit formula as the one
puzzling the asker.
-/
theorem main :
    ∀ (a b : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hcontinuous : ContinuousOn f (Set.Icc 0 a))
    (hconvex : ConvexOn ℝ (Set.Icc 0 a) f)
    (h0 : f 0 = b) (ha0 : f a = 0)
    (hrange : Set.MapsTo f (Set.Icc 0 a) (Set.Icc 0 b))
    (hpositive : ∀ x ∈ Set.Ico 0 a, 0 < f x)
    (hsmooth : SmoothContactBoundary a f)
    (x y : ℝ) (hx : x ∈ Set.Ioo 0 a) (hy : y ∈ Set.Ioo 0 a)
    (v w : ℤ × ℤ) (hv : IsReebLabel f x v) (hw : IsReebLabel f y w)
    (α β : ℝ × ℝ)
    (hdisjoint : Disjoint (Set.range (orbit f x v α)) (Set.range (orbit f y w β))),
    linking f x y v w α β = (min (-v.1 * w.2) (-v.2 * w.1) : ℤ) := by
  sorry

end OMA.S_mo_401286
