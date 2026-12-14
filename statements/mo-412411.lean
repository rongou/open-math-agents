import Mathlib

/-!
# The potential on a two-by-one rectangle with linearly varying left flux

The MathOverflow question by bobuhito specifies zero tangential derivative on the bottom.
As the author confirms in the comments, normalize the constant bottom value to zero.
The left outward normal derivative is y, so the derivative in the direction of increasing x is −y.
The right and top normal derivatives vanish. The one-sided boundary conditions include the
endpoints of each edge. The Laplace equation in the interior is expressed by the two pure
second derivatives being opposite.

The solution is an absolutely convergent series. It is the real part of a holomorphic function
in the interior and is unique among the classical solutions described below. Its maximum is
attained at (0,1). The final inequality gives an explicit error bound for computing that value.
The equivalent hyperbolic form of a mode is
2 cos(k(1−y)) cosh(k(2−x)) / (k³ sinh(2k)), where k = π(n+1/2).

Original question: https://mathoverflow.net/questions/412411
-/
noncomputable section
open Set Real Filter Topology
namespace OMA.S_mo_412411

def freq (n : ℕ) := π*(2*n+1)/2

def amp (n : ℕ) := 2/(1-exp (-4*freq n))
def lobeL (n : ℕ) (x : ℝ) := exp (-freq n*x)
def lobeR (n : ℕ) (x : ℝ) := exp (-freq n*(4-x))
def phase (n : ℕ) (y : ℝ) := freq n*(1-y)
def mode (n : ℕ) (x y : ℝ) :=
  amp n/(freq n)^3 * (lobeL n x+lobeR n x) * cos (phase n y)

def potential (x y : ℝ) := ∑' n, mode n x y

def box : Set (ℝ × ℝ) := Icc 0 2 ×ˢ Icc 0 1
/-- The first derivative exists locally, and its derivative at the point is the indicated number. -/
def SecondAt (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ D : ℝ → ℝ, (∀ᶠ t in 𝓝 a, HasDerivAt f (D t) t) ∧ HasDerivAt D b a

/-- Classical mixed boundary data on the 2-by-1 rectangle. The left derivative is in
the direction of increasing x. Indicated derivatives at the boundary are one-sided. -/
structure Mixed (u : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  continuous : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) box
  equation : ∀ x ∈ Ioo 0 2, ∀ y ∈ Ioo 0 1, ∃ b : ℝ,
    SecondAt (fun t ↦ u t y) x b ∧ SecondAt (u x) y (-b)
  bottom : ∀ x ∈ Icc 0 2, u x 0 = 0
  left : ∀ y ∈ Icc 0 1, HasDerivWithinAt (fun t ↦ u t y) (g y) (Icc 0 2) 0
  right : ∀ y ∈ Icc 0 1, HasDerivWithinAt (fun t ↦ u t y) 0 (Icc 0 2) 2
  top : ∀ x ∈ Icc 0 2, HasDerivWithinAt (u x) 0 (Icc 0 1) 1

theorem main :
    Mixed potential (fun y ↦ -y) ∧
    (∀ u : ℝ → ℝ → ℝ, Mixed u (fun y ↦ -y) →
      ∀ x ∈ Icc 0 2, ∀ y ∈ Icc 0 1, u x y = potential x y) ∧
    (∀ x ∈ Icc 0 2, ∀ y ∈ Icc 0 1, Summable (fun n ↦ mode n x y)) ∧
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | z.re ∈ Ioo 0 4} ∧
      ∀ z : ℂ, z.re ∈ Icc 0 4 → (F z).re = potential z.re z.im) ∧
    IsMaxOn (fun p : ℝ × ℝ ↦ potential p.1 p.2) box (0,1) ∧
    potential 0 1 = ∑' n, 2/(freq n)^3 *
      ((1+exp (-4*freq n))/(1-exp (-4*freq n))) ∧
    ∀ N : ℕ, let S := ∑ n ∈ Finset.range N, mode n 0 1
      S ≤ potential 0 1 ∧ potential 0 1 ≤ S + 16/((N:ℝ)+1)^2 := by
  sorry

end OMA.S_mo_412411
