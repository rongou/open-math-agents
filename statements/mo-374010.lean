import Mathlib

/-!
# Reducible finite order mappings classes and their action on the Thurston boundary

Source: https://mathoverflow.net/questions/374010
Asked by Shiv Parsad.
Credit: @evnsnclr

On a closed oriented surface of genus at least two, must every reducible
finite-order mapping class fix only finitely many projective measured foliations?

The first sentence specifies the surface. We use one oriented polygon model
for each genus, with edge word given by the product of the genus-many
commutators. Preserving orientation on this closed connected oriented surface
is equivalent to acting identically on integral second homology.
The sentence beginning with Let f defines the representative condition:
some orientation-preserving representative has kth power equal to the identity
for an integer k greater than one and preserves a multicurve. Here a multicurve
is a nonempty finite family of disjoint essential, pairwise nonisotopic simple
closed curves, taken without orientations. The order need only divide k.
Mark Bell explicitly includes the identity case at
https://mathoverflow.net/a/379133 and also gives a general negative argument.

The question identifies the Thurston boundary with projective measured
foliations. We use its standard intersection-coordinate model: take the
closure of the nonnegative weighted simple closed curve profiles, remove zero,
and identify positive multiples. See §2.2.3 of
https://aif.centre-mersenne.org/item/10.5802/aif.3716.pdf.
Coordinates are indexed by unoriented free homotopy classes of essential
embedded circles, equivalent here to unoriented isotopy classes. Each geometric intersection
number is the minimum finite cardinality of the intersection over all
embedded representatives of the two classes.
The cyclic action in the question is the action of the subgroup generated
by f. The mapping class acts on coordinates by precomposition with the
inverse representative on curve classes.

For genera two and three, enumerating the boundary identifications gave one
vertex and four or six edges, respectively. With one face the Euler
characteristics are −2 and −4, agreeing with 2 − 2g.
-/

namespace OMA.S_mo_374010

open CategoryTheory Topology
open scoped NNReal

noncomputable section

abbrev Disk := Metric.closedBall (0 : ℂ) 1

def edgePoint (g edge : ℕ) (t : unitInterval) : Disk :=
  ⟨(Circle.exp (2 * Real.pi * ((edge : ℝ) + t.val) / (4 * g : ℝ)) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

def edgeGluing (g : ℕ) (x y : Disk) : Prop :=
  ∃ (i : Fin g) (j : Fin 2) (t u : unitInterval),
    t.val + u.val = 1 ∧
    x = edgePoint g (4 * i.val + j.val) t ∧
    y = edgePoint g (4 * i.val + j.val + 2) u

def Surface (g : ℕ) := Quot (edgeGluing g)

instance (g : ℕ) : TopologicalSpace (Surface g) :=
  instTopologicalSpaceQuot

abbrev Homeo (g : ℕ) := Surface g ≃ₜ Surface g

def continuousMapOfHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : C(X, Y) :=
  ⟨h, h.continuous⟩

def PreservesOrientation {g : ℕ} (h : Homeo g) : Prop :=
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)
  H.map (TopCat.ofHom (continuousMapOfHomeo h)) = 𝟙 (H.obj (TopCat.of (Surface g)))

abbrev OrientedHomeo (g : ℕ) := {h : Homeo g // PreservesOrientation h}

def Isotopic {g : ℕ} (h k : OrientedHomeo g) : Prop :=
  ∃ H : (continuousMapOfHomeo h.val).Homotopy (continuousMapOfHomeo k.val),
    ∀ t : unitInterval, Function.Bijective (fun x => H (t, x))

def MappingClass (g : ℕ) := Quot (@Isotopic g)

def mappingClass {g : ℕ} (h : OrientedHomeo g) : MappingClass g := Quot.mk _ h

def Essential {g : ℕ} (c : C(Circle, Surface g)) : Prop :=
  ¬ ∃ x : Surface g, c.Homotopic (ContinuousMap.const Circle x)

abbrev SimpleCurve (g : ℕ) :=
  {c : C(Circle, Surface g) // IsEmbedding c ∧ Essential c}

def SameCurve {g : ℕ} (a b : SimpleCurve g) : Prop :=
  ∃ r : Circle ≃ₜ Circle, a.val.Homotopic (b.val.comp (continuousMapOfHomeo r))

def CurveClass (g : ℕ) := Quot (@SameCurve g)

def curveClass {g : ℕ} (c : SimpleCurve g) : CurveClass g := Quot.mk _ c

def curveImage {g : ℕ} (c : SimpleCurve g) : Set (Surface g) :=
  Set.range c.val

def PreservesMulticurve {g : ℕ} (h : Homeo g) : Prop :=
  ∃ (n : ℕ) (c : Fin n → SimpleCurve g),
    0 < n ∧ Function.Injective (fun i => curveClass (c i)) ∧
    (∀ i j, i ≠ j → Disjoint (curveImage (c i)) (curveImage (c j))) ∧
    ∀ i, ∃ j, h '' curveImage (c i) = curveImage (c j)

def geometricIntersection {g : ℕ} (a b : CurveClass g) : ℕ :=
  sInf {n : ℕ | ∃ c d : SimpleCurve g,
    curveClass c = a ∧ curveClass d = b ∧
    (curveImage c ∩ curveImage d).Finite ∧
    (curveImage c ∩ curveImage d).ncard = n}

abbrev Profile (g : ℕ) := CurveClass g → ℝ≥0

def measuredFoliations (g : ℕ) : Set (Profile g) :=
  closure {p | ∃ (a : CurveClass g) (w : ℝ≥0),
    p = fun b => w * (geometricIntersection a b : ℝ≥0)}

def ray {g : ℕ} (p : Profile g) : Set (Profile g) :=
  {q | ∃ w : ℝ≥0, 0 < w ∧ q = fun a => w * p a}

abbrev PMF (g : ℕ) :=
  {r : Set (Profile g) // ∃ p ∈ measuredFoliations g, p ≠ 0 ∧ r = ray p}

def pushCurve {g : ℕ} (h : Homeo g) (c : SimpleCurve g) : SimpleCurve g :=
  ⟨(continuousMapOfHomeo h).comp c.val, h.isEmbedding.comp c.property.1, by
    intro ⟨x, F⟩
    apply c.property.2
    refine ⟨h.symm x, ?_⟩
    have G := (ContinuousMap.Homotopic.refl (continuousMapOfHomeo h.symm)).comp F
    convert G using 1 <;> ext z <;> simp [continuousMapOfHomeo]⟩

def Fixed {g : ℕ} (f : MappingClass g) (r : PMF g) : Prop :=
  ∃ h : OrientedHomeo g, mappingClass h = f ∧
    ∃ p ∈ r.val, ∃ q ∈ r.val,
      ∀ c : SimpleCurve g, q (curveClass c) = p (curveClass (pushCurve h.val.symm c))

theorem main :
    ∀ (g : ℕ), 2 ≤ g → ∀ f : MappingClass g,
      (∃ (h : OrientedHomeo g) (k : ℕ),
        mappingClass h = f ∧ 1 < k ∧ h.val ^ k = 1 ∧ PreservesMulticurve h.val) →
      {r : PMF g | Fixed f r}.Finite := by
  sorry

end

end OMA.S_mo_374010
