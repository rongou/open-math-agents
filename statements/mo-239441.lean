import Mathlib

namespace OMA.S_mo_239441

universe u

abbrev CubicPolynomial (k : Type u) [Field k] := MvPolynomial (Fin 3) k

abbrev ChartPolynomial (k : Type u) [Field k] := MvPolynomial (Fin 2) k

abbrev PencilChart (k : Type u) [Field k] := ChartPolynomial k × ChartPolynomial k

variable {k : Type u} [Field k]

def SmoothCubic (f : CubicPolynomial k) : Prop :=
  f.IsHomogeneous 3 ∧ Irreducible f ∧
    ∀ p : Fin 3 → k, p ≠ 0 → MvPolynomial.eval p f = 0 →
      ∃ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) ≠ 0

/-- Set the i-th homogeneous coordinate to one on the corresponding affine chart. -/
noncomputable def dehomogenize (i : Fin 3) (f : CubicPolynomial k) : ChartPolynomial k :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun j => if j = i then 1 else if j = i + 1 then MvPolynomial.X 0
      else MvPolynomial.X 1) f

def IsBasePoint (chart : PencilChart k) (p : Fin 2 → k) : Prop :=
  MvPolynomial.eval p chart.1 = 0 ∧ MvPolynomial.eval p chart.2 = 0

/-- Both generators are pulled back and divided by the common exceptional factor. -/
def IsBlowupChartPair (chart first second : PencilChart k) : Prop :=
  let x : ChartPolynomial k := MvPolynomial.X 0
  let y : ChartPolynomial k := MvPolynomial.X 1
  let pullback (a b : ChartPolynomial k) (f : ChartPolynomial k) :=
    MvPolynomial.eval₂ MvPolynomial.C ![a, b] f
  x * first.1 = pullback x (x * y) chart.1 ∧
    x * first.2 = pullback x (x * y) chart.2 ∧
    y * second.1 = pullback (x * y) y chart.1 ∧
    y * second.2 = pullback (x * y) y chart.2

inductive ResolvesAtFixedPoints : ℕ → List (PencilChart k) → Prop
  | done {charts : List (PencilChart k)}
      (basePointFree : ∀ chart ∈ charts, ∀ p, ¬ IsBasePoint chart p) :
      ResolvesAtFixedPoints 0 charts
  | blowup {n : ℕ} {before after : List (PencilChart k)}
      {chart first second : PencilChart k}
      (basePoint : IsBasePoint chart 0)
      (newCharts : IsBlowupChartPair chart first second)
      (remaining : ResolvesAtFixedPoints n (before ++ first :: second :: after)) :
      ResolvesAtFixedPoints (n + 1) (before ++ chart :: after)

def HasToricEllipticPencil (k : Type u) [Field k] : Prop :=
  ∃ f g : CubicPolynomial k,
    SmoothCubic f ∧ g.IsHomogeneous 3 ∧ (¬ ∃ c : k, g = c • f) ∧
      ResolvesAtFixedPoints 9 (List.ofFn fun i => (dehomogenize i f, dehomogenize i g))

/--
Fan, https://mathoverflow.net/questions/239441

Does a pencil of plane cubics giving a rational elliptic surface have a toric
surface as the blow-up of its base points?

The sentence describing a pencil of cubics in the projective plane specifies
the cubic-pencil construction. The question leaves the ground field implicit.
The existential statement allows any algebraically closed field. A smooth
cubic can be chosen as the first generator because the general cubic in an
elliptic pencil is smooth. The second generator is independent of the first.
The smooth cubic is irreducible, so there is no fixed component.

The sentence about blowing up the plane at nine points is interpreted as
successive blow-ups of the base points, including infinitely near points,
as in Miranda and Persson, On extremal rational elliptic surfaces, section 6.
The final pencil has no base point on any chart. The first generator stays
smooth under strict transform, so at each base point the common exceptional
factor has order one.
https://www.math.colostate.edu/~miranda/preprints/Miranda-Persson1986_Article_OnExtremalRationalEllipticSurf.pdf#page=14

The fixed-points parenthetical is implemented by blowing up the origin of a
torus chart. When undoing the blow-ups in reverse order, each exceptional curve
being contracted has self-intersection minus one. A connected torus preserves
each such rigid curve and its action descends under the contraction. Thus a
toric final surface makes the whole sequence equivariant. Diagonal coordinates
on the plane put the descended action in the standard form. Conversely every
blow-up in the chart description is at a fixed point and preserves the toric
structure. Each fixed point lies on just one chart of this cover, which the
blow-up replaces with its two affine charts.
https://mathoverflow.net/questions/72917/number-of-1-curves-on-toric-surfaces/72920

Using exact integer arithmetic, I evaluated the two generators at the chart
origins and tracked their common zeros through the substitutions. For the Hesse
pencil spanned by X³ + Y³ + Z³ and XYZ there was no fixed base point, while
the generators both vanished at [1 : -1 : 0]. For the pencil spanned by
XZ² + Y³ + X³ and X³ the original base support was [0 : 0 : 1]. After
three successive fixed-point blow-ups, the residual generators shared a
zero at (-1, 0) on the last chart, away from its fixed point.
-/
theorem main :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K), HasToricEllipticPencil K := by
  sorry

end OMA.S_mo_239441
