import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.UnitInterval

/-!
# The arc index and Turaev genus of a link

Del Valle Vílchez and Lowrance, Conjecture 1.1 and §2.
Source: https://arxiv.org/pdf/2509.21274v2
Credit: @samuelmichelich

Tame links are represented by polygonal embeddings up to ambient isotopy.
A splitting or connected-sum sphere can be put in planar position, with the
point at infinity on the sphere. The arguments below use plane cuts of
polygonal representatives in this position. For the arc index, the pages
are represented by the three-sided rectangles of Figure 1.
-/

namespace OMA.S_arxiv_2509_21274

abbrev Space := Fin 3 → ℝ

/-- Every orbit of the successor permutation is an oriented component. -/
structure PolygonalLink (n : ℕ) where
  vertex : Fin n → Space
  next : Equiv.Perm (Fin n)

def PolygonalLink.point {n : ℕ} (L : PolygonalLink n) (i : Fin n) (t : ℝ) : Space :=
  (1 - t) • L.vertex i + t • L.vertex (L.next i)

abbrev Position (n : ℕ) := Fin n × Set.Ico (0 : ℝ) 1

/-- Half-open edges count every vertex exactly once. -/
def PolygonalLink.atPosition {n : ℕ} (L : PolygonalLink n) (p : Position n) : Space :=
  L.point p.1 p.2

def PolygonalLink.embedded {n : ℕ} (L : PolygonalLink n) : Prop :=
  0 < n ∧ Function.Injective L.atPosition

def PolygonalLink.carrier {n : ℕ} (L : PolygonalLink n) : Set Space :=
  Set.range L.atPosition

/-- The maps and their inverses vary continuously in time and position. -/
def AmbientIsotopic (K L : Set Space) : Prop :=
  ∃ H : unitInterval → (Space ≃ₜ Space),
    Continuous (fun tx : unitInterval × Space => H tx.1 tx.2) ∧
    Continuous (fun tx : unitInterval × Space => (H tx.1).symm tx.2) ∧
    (∀ x, H 0 x = x) ∧ H 1 '' K = L

def IsUnknot (L : Set Space) : Prop :=
  AmbientIsotopic L {x | x 2 = 0 ∧ (x 0)^2 + (x 1)^2 = 1}

def cutPlane : Set Space := {x | x 2 = 0}
def below : Set Space := {x | x 2 < 0}
def above : Set Space := {x | 0 < x 2}

def NonSplit (L : Set Space) : Prop :=
  ¬ ∃ (n : ℕ) (P : PolygonalLink n),
    P.embedded ∧ AmbientIsotopic L P.carrier ∧ Disjoint P.carrier cutPlane ∧
      (P.carrier ∩ below).Nonempty ∧ (P.carrier ∩ above).Nonempty

/-- In a two-point transverse cut, close each half with the interval in the cutting plane.
Primeness says that at least one resulting summand is the unknot. -/
def Prime (L : Set Space) : Prop :=
  ¬ IsUnknot L ∧
  ∀ (n : ℕ) (P : PolygonalLink n), P.embedded → AmbientIsotopic L P.carrier →
    (∀ i, P.vertex i 2 ≠ 0) →
    ∀ p q : Space, p ≠ q → P.carrier ∩ cutPlane = ({p, q} : Set Space) →
      IsUnknot ((P.carrier ∩ {x | x 2 ≤ 0}) ∪ segment ℝ p q) ∨
      IsUnknot ((P.carrier ∩ {x | 0 ≤ x 2}) ∪ segment ℝ p q)

def projectsTogether (p q : Space) : Prop := p 0 = q 0 ∧ p 1 = q 1

def PolygonalLink.edgeVector {n : ℕ} (L : PolygonalLink n) (i : Fin n) : Space :=
  L.vertex (L.next i) - L.vertex i

def planarDet (a b : Space) : ℝ := a 0 * b 1 - a 1 * b 0

/-- The listed crossings are all and only the double points of the projection.
Each lies strictly inside two transverse edges. The true branch passes over the false branch. -/
structure Diagram (n m : ℕ) where
  link : PolygonalLink n
  embedded : link.embedded
  branch : Fin m → Bool → Position n
  distinctBranches : Function.Injective (Function.uncurry branch)
  interiorBranch : ∀ (c : Fin m) (over : Bool), 0 < ((branch c over).2 : ℝ)
  transverse : ∀ c, planarDet (link.edgeVector (branch c true).1)
    (link.edgeVector (branch c false).1) ≠ 0
  doublePoint : ∀ c, projectsTogether (link.atPosition (branch c true))
    (link.atPosition (branch c false))
  overAbove : ∀ c, link.atPosition (branch c false) 2 < link.atPosition (branch c true) 2
  allDoublePoints : ∀ p q : Position n, p ≠ q →
    projectsTogether (link.atPosition p) (link.atPosition q) →
      ∃ (c : Fin m) (over : Bool), p = branch c over ∧ q = branch c (!over)

/-- A smoothing graph has one vertex for each polygon vertex and four ends at every crossing.
The booleans at a crossing pick the overpassing branch and the forward ray, respectively. -/
abbrev StateVertex (n m : ℕ) := Fin n ⊕ (Fin m × Bool × Bool)

/-- The lower endpoint of an interval along an edge uses its forward ray. The upper
endpoint uses its backward ray. Polygon vertices link to the two incident intervals. -/
def Diagram.isEndpoint {n m : ℕ} (D : Diagram n m)
    (i : Fin n) (lower : Bool) (t : ℝ) : StateVertex n m → Prop
  | .inl v =>
      if lower then v = i ∧ t = 0 else v = D.link.next i ∧ t = 1
  | .inr (c, over, forward) =>
      (D.branch c over).1 = i ∧ (D.branch c over).2.val = t ∧ forward = lower

def Diagram.sameInterval {n m : ℕ} (D : Diagram n m) (a b : StateVertex n m) : Prop :=
  ∃ (i : Fin n) (s t : ℝ), s < t ∧ D.isEndpoint i true s a ∧ D.isEndpoint i false t b ∧
    ∀ (c : Fin m) (over : Bool), (D.branch c over).1 = i →
      (D.branch c over).2.val ∉ Set.Ioo s t

def raySign (forward : Bool) : ℝ := if forward then 1 else -1

/-- The two smoothings pair each over-ray with the next under-ray in the selected
cyclic direction. Interchanging the names of the two states preserves their sum. -/
def Diagram.smoothing {n m : ℕ} (D : Diagram n m) (positive : Bool)
    (a b : StateVertex n m) : Prop :=
  ∃ (c : Fin m) (u v : Bool),
    a = .inr (c, true, u) ∧ b = .inr (c, false, v) ∧
    (0 < raySign u * raySign v *
      planarDet (D.link.edgeVector (D.branch c true).1)
        (D.link.edgeVector (D.branch c false).1) ↔ positive = true)

/-- The connected components of the smoothed diagram are the state circles. -/
noncomputable def Diagram.stateCircles {n m : ℕ} (D : Diagram n m) (positive : Bool) : ℕ :=
  Nat.card (Quot fun a b => D.sameInterval a b ∨ D.smoothing positive a b)

/-- Twice the genus from the Euler characteristic of a connected diagram's Turaev surface. -/
noncomputable def Diagram.twiceGenus {n m : ℕ} (D : Diagram n m) : ℤ :=
  2 + (m : ℤ) - (D.stateCircles true : ℤ) - (D.stateCircles false : ℤ)

noncomputable def atRadius (θ t z : ℝ) : Space := ![t * Real.cos θ, t * Real.sin θ, z]

/-- The z-axis is the binding. Distinct angles specify distinct pages, each holding
one simple arc. Each binding point occurs at exactly two arc ends. -/
def ArcPresentation (L : Set Space) (n : ℕ) : Prop :=
  ∃ (angle height : Fin n → ℝ) (low high : Fin n → Fin n),
    Function.Injective angle ∧ (∀ i, angle i ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) ∧
    StrictMono height ∧ (∀ i, low i < high i) ∧
    (∀ j, Nat.card {p : Fin n × Bool // (if p.2 then high p.1 else low p.1) = j} = 2) ∧
    AmbientIsotopic L
      (⋃ i : Fin n,
        segment ℝ (atRadius (angle i) 0 (height (low i)))
          (atRadius (angle i) 1 (height (low i))) ∪
        segment ℝ (atRadius (angle i) 1 (height (low i)))
          (atRadius (angle i) 1 (height (high i))) ∪
        segment ℝ (atRadius (angle i) 1 (height (high i)))
          (atRadius (angle i) 0 (height (high i))))

noncomputable def crossingNumber (L : Set Space) : ℕ :=
  sInf {m | ∃ (n : ℕ) (D : Diagram n m), AmbientIsotopic L D.link.carrier}

noncomputable def arcIndex (L : Set Space) : ℕ := sInf {n | ArcPresentation L n}

noncomputable def twiceTuraevGenus (L : Set Space) : ℤ :=
  sInf {z | ∃ (n m : ℕ) (D : Diagram n m),
    AmbientIsotopic L D.link.carrier ∧ D.twiceGenus = z}

/-- For every non-split prime link, `c(L) + 2 - α(L) ≥ 2 g_T(L)`. -/
theorem main : ∀ (n : ℕ) (P : PolygonalLink n), P.embedded →
    NonSplit P.carrier → Prime P.carrier →
    (crossingNumber P.carrier : ℤ) + 2 - (arcIndex P.carrier : ℤ) ≥
      twiceTuraevGenus P.carrier := by
  sorry

end OMA.S_arxiv_2509_21274
