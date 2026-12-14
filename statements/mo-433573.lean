import Mathlib

namespace OMA.S_mo_433573

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {B T V X : Scheme.{u}}

/-- Coefficients at points of the fiber of X over each field-valued point of T. -/
abbrev FiberValues (t : T ⟶ B) (s : X ⟶ B) :=
  ∀ (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ B)
    (x : Spec (CommRingCat.of K) ⟶ T), x ≫ t = a → ↥(pullback a s) → ℤ

noncomputable def FiberValues.restrict {t : T ⟶ B} {s : X ⟶ B}
    (c : FiberValues t s) (f : V ⟶ T) : FiberValues (f ≫ t) s :=
  fun K _ a x hx q => c K a (x ≫ f) (by simpa only [Category.assoc] using hx) q

/-- An integer linear combination of closed subschemes of T ×_B X finite over T. -/
structure FiniteCycles (t : T ⟶ B) (s : X ⟶ B) where
  count : ℕ
  carrier : Fin count → Scheme.{u}
  incl : (i : Fin count) → carrier i ⟶ pullback t s
  closed : ∀ i, IsClosedImmersion (incl i)
  finite : ∀ i, IsFinite (incl i ≫ pullback.fst t s)
  coeff : Fin count → ℤ

/-- The scheme-theoretic fiber of a term of the cycle, mapped to the target fiber. -/
noncomputable def FiniteCycles.fiberMap {t : T ⟶ B} {s : X ⟶ B} (A : FiniteCycles t s)
    (i : Fin A.count) {D : Scheme.{u}} (a : D ⟶ B) (x : D ⟶ T) (hx : x ≫ t = a) :
    pullback (A.incl i ≫ pullback.fst t s) x ⟶ pullback a s :=
  pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ A.incl i ≫ pullback.snd t s) (by
    calc
      pullback.snd _ _ ≫ a = (pullback.snd _ _ ≫ x) ≫ t := by
        rw [Category.assoc, hx]
      _ = (pullback.fst _ _ ≫ (A.incl i ≫ pullback.fst t s)) ≫ t := by
        rw [pullback.condition]
      _ = _ := by
        simp only [Category.assoc]
        rw [show pullback.fst t s ≫ t = pullback.snd t s ≫ s from pullback.condition])

/-- The fundamental zero-cycle of each finite fiber uses local Artin ring lengths. -/
noncomputable def FiniteCycles.values {t : T ⟶ B} {s : X ⟶ B}
    (A : FiniteCycles t s) : FiberValues t s :=
  fun _ _ a x hx q => by
    classical
    exact ∑ i : Fin A.count,
      if h : ∃ z : (pullback (A.incl i ≫ pullback.fst t s) x : Scheme.{u}),
          A.fiberMap i a x hx z = q then
        let R := (pullback (A.incl i ≫ pullback.fst t s) x).presheaf.stalk h.choose
        A.coeff i * ((Module.length R R).toNat : ℤ)
      else 0

/-- Finite relative zero-cycles described by their pullbacks to fields. -/
def IsFiniteCorrespondence {t : T ⟶ B} {s : X ⟶ B} (c : FiberValues t s) : Prop :=
  (∃ (U : T.Opens) (_ : Dense (U : Set T)) (A : FiniteCycles t s),
      c.restrict U.ι = A.values.restrict U.ι) ∧
  (∀ x : T, ∃ A : FiniteCycles (T.fromSpecResidueField x ≫ t) s,
      c.restrict (T.fromSpecResidueField x) = A.values) ∧
  (∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      (f : Spec (CommRingCat.of R) ⟶ T),
      ∃ A : FiniteCycles (f ≫ t) s,
        (∀ i, Flat (A.incl i ≫ pullback.fst (f ≫ t) s)) ∧ c.restrict f = A.values)

def IsSeparatedFiniteType (t : T ⟶ B) : Prop :=
  IsSeparated t ∧ QuasiCompact t ∧ LocallyOfFiniteType t

/-- Finite Nisnevich families and finite completely decomposed proper families generate cdh. -/
def IsGeneratingCdhCover {n : ℕ} {Y : Fin n → Scheme.{u}}
    (f : (i : Fin n) → Y i ⟶ T) : Prop :=
  ((∀ i, Etale (f i)) ∨ (∀ i, IsProper (f i))) ∧
    ∀ q : T, ∃ (i : Fin n) (p : Y i), f i p = q ∧ IsIso ((f i).residueFieldMap p)

/-- Agreement after restriction to the overlaps, evaluated at every field-valued point. -/
def Compatible {n : ℕ} {Y : Fin n → Scheme.{u}} {t : T ⟶ B} {s : X ⟶ B}
    (f : (i : Fin n) → Y i ⟶ T) (c : (i : Fin n) → FiberValues (f i ≫ t) s) : Prop :=
  ∀ (i j : Fin n) (K : Type u) [Field K] (a : Spec (CommRingCat.of K) ⟶ B)
    (x : Spec (CommRingCat.of K) ⟶ Y i) (y : Spec (CommRingCat.of K) ⟶ Y j)
    (hx : x ≫ (f i ≫ t) = a) (hy : y ≫ (f j ≫ t) = a),
    x ≫ f i = y ≫ f j → c i K a x hx = c j K a y hy

def IsCdhSheafOfFiniteCorrespondences (s : X ⟶ B) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ B), IsSeparatedFiniteType t →
    ∀ (n : ℕ) (Y : Fin n → Scheme.{u}) (f : (i : Fin n) → Y i ⟶ T),
      (∀ i, IsSeparatedFiniteType (f i ≫ t)) → IsGeneratingCdhCover f →
      ∀ c : (i : Fin n) → FiberValues (f i ≫ t) s,
        (∀ i, IsFiniteCorrespondence (c i)) → Compatible f c →
        ∃! d : FiberValues t s, IsFiniteCorrespondence d ∧ ∀ i, d.restrict (f i) = c i

/--
MathOverflow 433573, asked by Nanjun Yang. https://mathoverflow.net/questions/433573

For every field k and every smooth separated finite-type k-scheme X, is the
underlying presheaf of the representable presheaf with transfers of X a cdh sheaf?

The phrase `Suppose X ∈ Sm/k` uses the motivic convention that Sm/k consists of
smooth separated finite-type k-schemes. The question gives no restriction on k.
We use the cdh site of separated finite-type k-schemes, with the usual extension
of finite correspondences to this site. The sentence `Its sections are finite
correspondences` specifies the presheaf with values in finite relative zero-cycles
with integer coefficients. Cisinski's comment uses this convention when discussing
finite flat cycles cdh-locally.
https://mathoverflow.net/questions/433573#comment1116460_433573

A section is encoded by its fiber cycles at all field-valued points. Its generic
cycles have finite closures, its field-valued fibers are obtained by base change
from integer zero-cycles over residue fields, and its fibers along a discrete
valuation ring come from finite flat cycles. These conditions express the
fat-point and integrality tests of Suslin and Voevodsky, Sections 3.1 and 3.3,
and Kelly, Sections 2.4 and 2.5. Along a discrete
valuation ring the finite closures of the generic cycle are flat. Their
specialization depends only on the generic cycle. Restriction precomposes the
field-valued points with the map of test schemes.
https://www.math.ias.edu/Voevodsky/files/files-original/Dropbox/Published_papers/Motives/Collection/s2.pdf
https://arxiv.org/abs/1305.5349

The sheaf condition is unique gluing on the generating Nisnevich and completely
decomposed proper families. Compatibility is evaluated on field-valued points of
the pairwise fiber products.

For the control I used Suslin and Voevodsky, Example 3.1.9. On the blow-up of
the origin in the affine plane, compare the graphs to the projective line of
[x:y] and [x+y²:y].
In both blow-up charts I enumerated the points over F₂, F₃ and F₅. The two maps
agree on the exceptional divisor, the formulas agree across the chart overlap
for each map, and the two maps differ at some points away from the divisor.
The generic graph closures over the affine plane have positive-dimensional
fibers at the origin, so the candidate obstruction concerns finiteness.
-/
theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of k)),
      IsSeparatedFiniteType s → Smooth s → IsCdhSheafOfFiniteCorrespondences s := by
  sorry

end OMA.S_mo_433573
