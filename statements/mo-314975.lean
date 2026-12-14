import Mathlib

namespace OMA.S_mo_314975

universe u

/-- Identify the vertical edges of the square by reflection and the horizontal edges directly. -/
def KleinEdge (x y : unitInterval × unitInterval) : Prop :=
  (x.1.val = 0 ∧ y.1.val = 1 ∧ y.2.val = 1 - x.2.val) ∨
  (x.2.val = 0 ∧ y.2.val = 1 ∧ x.1 = y.1)

def KleinBottle : Type := Quot KleinEdge

instance : TopologicalSpace KleinBottle :=
  TopologicalSpace.coinduced (Quot.mk KleinEdge) inferInstance

variable {X : Type u} [TopologicalSpace X]

def IsIntervalBundle (p : C(X, KleinBottle)) : Prop :=
  ∀ b : KleinBottle, ∃ U : Set KleinBottle, IsOpen U ∧ b ∈ U ∧
    ∃ e : (↥(p ⁻¹' U)) ≃ₜ (↥U × unitInterval),
      ∀ x, ((e x).1 : KleinBottle) = p x.val

def AreHomotopyInverses {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) : Prop :=
  (g.comp f).Homotopic (ContinuousMap.id X) ∧
    (f.comp g).Homotopic (ContinuousMap.id Y)

structure FiniteComplex (n : ℕ) where
  faces : Finset (Finset (Fin n))
  closedUnderFaces : ∀ {s t}, s ∈ faces → t ⊆ s → t.Nonempty → t ∈ faces

def Realization {n : ℕ} (K : FiniteComplex n) : Type :=
  {x : Fin n → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∃ s ∈ K.faces, ∀ i ∉ s, x i = 0}

instance {n : ℕ} (K : FiniteComplex n) : TopologicalSpace (Realization K) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

def inclusion {n : ℕ} {L K : FiniteComplex n} (h : L.faces ⊆ K.faces) :
    C(Realization L, Realization K) where
  toFun x := ⟨x.val, x.property.1, x.property.2.1, by
    obtain ⟨s, hs, hx⟩ := x.property.2.2
    exact ⟨s, h hs, hx⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def ElementaryCollapse {n : ℕ} (K L : FiniteComplex n) : Prop :=
  ∃ s ∈ K.faces, ∃ t ∈ K.faces,
    t.Nonempty ∧ t ⊂ s ∧ t.card + 1 = s.card ∧
    (∀ v ∈ K.faces, t ⊂ v → v = s) ∧
    L.faces = (K.faces.erase s).erase t

inductive SimpleSimplicialMap {n : ℕ} :
    {K L : FiniteComplex n} → C(Realization K, Realization L) → Prop
  | identity (K : FiniteComplex n) :
      SimpleSimplicialMap (ContinuousMap.id (Realization K))
  | expansion {K L : FiniteComplex n} (h : L.faces ⊆ K.faces) :
      ElementaryCollapse K L → SimpleSimplicialMap (inclusion h)
  | collapse {K L : FiniteComplex n} (h : L.faces ⊆ K.faces)
      (r : C(Realization K, Realization L)) :
      ElementaryCollapse K L → AreHomotopyInverses (inclusion h) r → SimpleSimplicialMap r
  | comp {K L M : FiniteComplex n}
      {f : C(Realization K, Realization L)} {g : C(Realization L, Realization M)} :
      SimpleSimplicialMap f → SimpleSimplicialMap g → SimpleSimplicialMap (g.comp f)

def IsSimpleHomotopyEquivalence {Y : Type*} [TopologicalSpace Y] (p : C(X, Y)) : Prop :=
  ∃ (n : ℕ) (K L : FiniteComplex n)
    (e : X ≃ₜ Realization K) (b : Y ≃ₜ Realization L)
    (f : C(Realization K, Realization L)),
    SimpleSimplicialMap f ∧
      (⟨fun x => b (p (e.symm x)), b.continuous.comp (p.continuous.comp e.symm.continuous)⟩ :
        C(Realization K, Realization L)).Homotopic f

/--
Nicolas Boerger, https://mathoverflow.net/questions/314975.

Is the projection of a locally trivial topological interval bundle over the
Klein bottle a simple homotopy equivalence, given that it is a homotopy equivalence?

The displayed bundle I → E → K uses the closed unit interval for I and the
usual quotient of the square for K. Local triviality is expressed by
fiber-preserving homeomorphisms over open neighborhoods. The sentence stating
that the projection is a homotopy equivalence supplies the homotopy inverse
hypothesis. The question about simple homotopy equivalence uses finite
triangulations and homotopy of the projection to a composite of elementary
expansions and collapses. This is the triangulated convention used in the
comment of mme - inactive. All complexes in a finite sequence can be labeled
in a common finite vertex set. Topological invariance of simple homotopy
equivalence makes the condition independent of the choice of endpoint
triangulations (Cohen, A Course in Simple-Homotopy Theory, Appendix,
https://doi.org/10.1007/978-1-4684-9372-6).

The finite checks used a single edge and a two-edge path. The single edge
collapsed to the other endpoint, and the middle vertex of the path had two
strict cofaces. Gluing the corners of a triangulated 4 by 4 square grid gave
one corner class. For each of the four choices of swapping the fiber endpoints
across the identified edges, the prism model started with 928 nonempty faces.
After 416 elementary deletions of free-face pairs, the remaining face set
equaled the 96 nonempty faces of the base triangulation.
-/
theorem main :
    ∀ p : C(X, KleinBottle), IsIntervalBundle p →
      (∃ q : C(KleinBottle, X), AreHomotopyInverses p q) →
      IsSimpleHomotopyEquivalence p := by
  sorry

end OMA.S_mo_314975
