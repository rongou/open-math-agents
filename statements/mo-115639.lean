import Mathlib

/-!
# Fibers of the secant map

Source: https://mathoverflow.net/questions/115639
Asker: JM Landsberg

Can the projection from an abstract secant variety of a complex triple
Segre product be generically finite and have a fiber with both an
isolated point and a positive-dimensional irreducible component?

The final sentence of the question singles out the triple Segre product.
Its three projective dimensions and the positive secant order are
existentially quantified by the question asking whether this is possible.
The Segre embedding uses all products of one coordinate from each factor.

The parenthetical description of the incidence in a product of copies of
X and complex projective space gives ordered tuples. We use the usual
closed abstract secant variety, taking the Zariski closure of tuples
with the last point in the span of the first r points, as in Landsberg's
Geometry and Complexity Theory, chapter 4. The actual secant variety
is its image under projection onto the last factor. The Zariski topology
on a product of projective spaces is the quotient of the affine Zariski
topology on tuples of nonzero representatives. Accordingly, generically
finite means finite fibers on a dense Zariski open subset of the image.
Components are irreducible components, with dimension measured in the
Zariski topology of the component.

Controls. For three vector factor dimensions 5, 5, and 11 and secant
order 11, I checked a matrix flattening example over the rationals.
In coordinates x₀ through x₄ let the first linear forms be x₂, x₃, x₄ and
x₂ + x₃ + x₄, and let their paired forms have coefficient rows
(-4, -6, 0, -5, 7), (6, 7, 4, -2, -5), (7, -8, 4, 5, -8),
and (6, 0, -1, -5, 2). Choosing one form from each pair gives
16 linear systems. Exact elimination gave eleven distinct isolated
projective points off the common line of the first forms, and the
eleven symmetric squares had rank eleven. The other four point
solutions lay on the common line, which is itself the solution
when all four first forms are chosen. For a finite-intersection
comparison, the sixteen sign vectors with first coordinate 1 give
symmetric squares spanning the eleven-dimensional space of symmetric
matrices with equal diagonal entries.

Not stated here: the more general case of homogeneous or smooth
subvarieties, since the asker singles out the triple Segre case.
-/

namespace OMA.S_mo_115639

abbrev Projective (ι : Type) := Projectivization ℂ (ι → ℂ)

abbrev affineZariski (ι : Type) : TopologicalSpace (ι → ℂ) :=
  TopologicalSpace.generateFrom
    {U | ∃ f : MvPolynomial ι ℂ, U = {v | MvPolynomial.eval v f ≠ 0}}

noncomputable abbrev projectiveProductZariski (J ι : Type) :
    TopologicalSpace (J → Projective ι) :=
  TopologicalSpace.coinduced
    (fun v : J → {w : ι → ℂ // w ≠ 0} => fun j => Projectivization.mk ℂ (v j).1 (v j).2)
    (TopologicalSpace.induced
      (fun (v : J → {w : ι → ℂ // w ≠ 0}) (ji : J × ι) => (v ji.1).1 ji.2)
      (affineZariski (J × ι)))

noncomputable abbrev projectiveZariski (ι : Type) : TopologicalSpace (Projective ι) :=
  TopologicalSpace.induced
    (fun (p : Projective ι) (_ : Unit) => p)
    (projectiveProductZariski Unit ι)

abbrev TensorIndex (a b c : ℕ) := Fin (a + 1) × Fin (b + 1) × Fin (c + 1)

def segre (a b c : ℕ) : Set (Projective (TensorIndex a b c)) :=
  {p | ∃ (u : Fin (a + 1) → ℂ) (v : Fin (b + 1) → ℂ) (w : Fin (c + 1) → ℂ),
    p.rep = fun ijk => u ijk.1 * v ijk.2.1 * w ijk.2.2}

abbrev IncidencePoint (ι : Type) (r : ℕ) :=
  (Fin r → Projective ι) × Projective ι

noncomputable abbrev incidenceZariski (ι : Type) (r : ℕ) :
    TopologicalSpace (IncidencePoint ι r) :=
  TopologicalSpace.induced
    (fun (z : IncidencePoint ι r) (i : Option (Fin r)) => i.elim z.2 z.1)
    (projectiveProductZariski (Option (Fin r)) ι)

def abstractSecant {ι : Type} (X : Set (Projective ι)) (r : ℕ) :
    Set (IncidencePoint ι r) :=
  @closure _ (incidenceZariski ι r)
    {z | (∀ i, z.1 i ∈ X) ∧
      z.2.submodule ≤ ⨆ i, (z.1 i).submodule}

def actualSecant {ι : Type} (X : Set (Projective ι)) (r : ℕ) : Set (Projective ι) :=
  Prod.snd '' abstractSecant X r

def secantFiber {ι : Type} (X : Set (Projective ι)) (r : ℕ) (p : Projective ι) :
    Set (Fin r → Projective ι) :=
  {t | (t, p) ∈ abstractSecant X r}

def genericallyFinite {ι : Type} (X : Set (Projective ι)) (r : ℕ) : Prop :=
  letI := projectiveZariski ι
  ∃ U : Set (actualSecant X r), IsOpen U ∧ Dense U ∧
    ∀ p ∈ U, (secantFiber X r p.val).Finite

noncomputable def hasMixedFiberComponents {ι : Type} (X : Set (Projective ι)) (r : ℕ)
    (p : Projective ι) : Prop :=
  letI : TopologicalSpace (secantFiber X r p) :=
    TopologicalSpace.induced (fun t => (t.val, p)) (incidenceZariski ι r)
  ∃ (t : secantFiber X r p) (C : Set (secantFiber X r p)),
    {t} ∈ irreducibleComponents (secantFiber X r p) ∧
    IsOpen ({t} : Set (secantFiber X r p)) ∧
    C ∈ irreducibleComponents (secantFiber X r p) ∧
    0 < topologicalKrullDim C

theorem main :
    ∃ a b c r : ℕ, 0 < r ∧ genericallyFinite (segre a b c) r ∧
      ∃ p ∈ actualSecant (segre a b c) r, hasMixedFiberComponents (segre a b c) r p := by
  sorry

end OMA.S_mo_115639
