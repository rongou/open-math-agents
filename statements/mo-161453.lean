import Mathlib

/-!
MathOverflow 161453, https://mathoverflow.net/questions/161453
The displayed four coordinates are those of the tangent bundle of the Euclidean
plane (a base of dimension four would give eight coordinates). We check the
corrected blocks, the fundamental form, and integrability in explicit coordinates.
-/

noncomputable section
namespace OMA.S_mo_161453

abbrev V := ℝ × ℝ
abbrev W := V × V

def dot (x y : V) := x.1*y.1 + x.2*y.2
def energy (y : V) := dot y y / 2
def radial (y : V) (u v : ℝ) := u + 2 * energy y * v
def detG (y : V) (u v : ℝ) := u^2 + u*v*dot y y

def G (y : V) (u v : ℝ) (a : V) : V :=
  (u*a.1 + v*dot y a*y.1, u*a.2 + v*dot y a*y.2)

/-- The last diagonal entry uses the square of the first coordinate. -/
def H (y : V) (u v : ℝ) (a : V) : V :=
  (((u+v*y.2^2)*a.1 - v*y.1*y.2*a.2) / detG y u v,
   ((u+v*y.1^2)*a.2 - v*y.1*y.2*a.1) / detG y u v)

def metric (y : V) (u v : ℝ) (a b : W) :=
  dot (G y u v a.1) b.1 + dot (H y u v a.2) b.2
def J (y : V) (u v : ℝ) (a : W) : W := (-H y u v a.2, G y u v a.1)
def standard (a : W) : W := (-a.2, a.1)
def prescription (t u d : ℝ) := -u*d / (2*t*d-u)

/-- Imaginary coordinate of the chart (x,y) ↦ x + i y/u(t). -/
def imag (f : ℝ → ℝ) (y : V) : V := (y.1 / f (energy y), y.2 / f (energy y))
def tangent (y : V) (u v : ℝ) (a : W) : W := (a.1, H y u v a.2)

/-- The horizontal component of the Nijenhuis test vanishes automatically.
The vertical component on the two horizontal generators is the bracket
of the two columns of G. -/
def column (f g : ℝ → ℝ) (e y : V) := G y (f (energy y)) (g (energy y)) e
def along (F : V → V) (y a : V) := deriv (fun s : ℝ => F (y + s • a)) 0
def bracket (f g : ℝ → ℝ) (y : V) :=
  along (column f g (0,1)) y (column f g (1,0) y) -
  along (column f g (1,0)) y (column f g (0,1) y)

/-- The constant fundamental form is dx1 ∧ dy1 + dx2 ∧ dy2.
The bracket test is exact away from the zero section. For the prescribed
coefficient the chart differential is invertible and intertwines J with i.
The final clauses diagnose the proposed profile and give a global replacement. -/
theorem main :
    (∀ (y : V) (u v : ℝ), 0 < u → 0 < radial y u v →
      0 < detG y u v ∧
      (∀ a, G y u v (H y u v a) = a ∧ H y u v (G y u v a) = a) ∧
      (∀ a, a ≠ 0 → 0 < metric y u v a a) ∧
      (∀ a b, metric y u v a b = metric y u v b a ∧
        J y u v (J y u v a) = -a ∧
        metric y u v (J y u v a) (J y u v b) = metric y u v a b ∧
        metric y u v (J y u v a) b = dot a.1 b.2 - dot a.2 b.1)) ∧
    (∀ (f g : ℝ → ℝ) (y : V) (d e : ℝ),
      HasDerivAt f d (energy y) → HasDerivAt g e (energy y) →
      0 < f (energy y) →
      (bracket f g y = 0 ↔ y = 0 ∨
        (2 * energy y * d - f (energy y) ≠ 0 ∧
          g (energy y) = prescription (energy y) (f (energy y)) d))) ∧
    (∀ (f : ℝ → ℝ) (y : V) (d v : ℝ), HasDerivAt f d (energy y) →
      0 < f (energy y) → 2 * energy y * d - f (energy y) ≠ 0 →
      v = prescription (energy y) (f (energy y)) d →
      (0 < radial y (f (energy y)) v ↔ 2 * energy y * d < f (energy y)) ∧
      (∀ a : V, HasDerivAt (fun s : ℝ => imag f (y + s • a))
        (H y (f (energy y)) v a) 0) ∧
      Function.Bijective (tangent y (f (energy y)) v) ∧
      (∀ a, tangent y (f (energy y)) v (J y (f (energy y)) v a) =
        standard (tangent y (f (energy y)) v a))) ∧
    (∀ y : V, HasDerivAt (fun t : ℝ => 2*t) 2 (energy y) ∧
      2 * energy y = y.1^2 + y.2^2 ∧
      (y = 0 → 2 * energy y = 0) ∧
      (y ≠ 0 → 2 * energy y * 2 - 2 * energy y ≠ 0 ∧
        prescription (energy y) (2 * energy y) 2 = -2 ∧
        radial y (2 * energy y) (-2) < 0 ∧ radial y (2 * energy y) (-1) = 0)) ∧
    (∀ y : V, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 (energy y) ∧
      prescription (energy y) 1 0 = 0 ∧ 0 < radial y 1 0 ∧
      J y 1 0 = standard ∧ ∀ a b, metric y 1 0 a b = dot a.1 b.1 + dot a.2 b.2) := by sorry

end OMA.S_mo_161453
