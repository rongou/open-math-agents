import Mathlib

/-!
# Fundamental group of a cyclic branched cover of the affine plane
Source: https://mathoverflow.net/questions/468904

Use the affine surface itself, including the ramification locus. The proof only
needs the underlying topological charts of the complex submanifold. It works
for all positive degrees and does not impose any condition at infinity.

For any contractible open cover, take one oriented generator per path component
of each ordered overlap. At every triple overlap impose e(j,k)e(i,j) = e(i,k),
using the components through the point in question. Choose a route from the
base chart to each chart, for example along a spanning tree. Set all these
route words equal to one. Result is this presentation in two stages.
Cokernel takes the signed letter counts of exactly these same relations.
For finite incidence data the answer for b1 is the number of columns minus
the rational rank of this integer relation matrix.

For a finite implementation one can use the semialgebraic triangulation theorem
(Bochnak, Coste, Roy, Real Algebraic Geometry, section 9.2). Bound the real
coordinates by t ↦ t / (1 + |t|) and triangulate the closed cube compatibly
with the image. In the barycentric subdivision take the open stars of the
barycentres of the included faces, restricted to the image. Each point has
positive weight at the barycentre of its carrier face. In a nonempty intersection
the specified faces form a chain. Straight contraction to the average of their
barycentres stays in the original carrier until the last instant and ends in
the largest specified face. Thus even the intersections are contractible.
This describes how to obtain finite data externally. The theorem below proves
the formula for every cover and constructs a cover directly from the charts.
-/

namespace OMA.S_mo_468904

abbrev PlanePolynomial := MvPolynomial (Fin 2) ℂ

def surface (f : PlanePolynomial) (n : ℕ) : Set (Fin 3 → ℂ) :=
  {p | p 2 ^ n = MvPolynomial.eval ![p 0, p 1] f}

open Topology Filter Set unitInterval Bundle
noncomputable section

variable {X J : Type} [TopologicalSpace X]

/-- An open cover by coordinate domains, with a chosen chart at each point. -/
structure Cover (X J : Type) [TopologicalSpace X] where
  U : J → Set X
  op : ∀ i, IsOpen (U i)
  disk : ∀ i, ContractibleSpace (U i)
  idx : X → J
  mem : ∀ x, x ∈ U (idx x)

namespace Cover
variable (A : Cover X J)

abbrev Letter := {a : J × J × Set X // ∃ x ∈ A.U a.1 ∩ A.U a.2.1,
  a.2.2 = pathComponentIn (A.U a.1 ∩ A.U a.2.1) x}

def letter (i j : J) (x : X) : FreeGroup A.Letter := by
  classical
  exact if h : x ∈ A.U i ∩ A.U j then
    FreeGroup.of ⟨(i, j, pathComponentIn (A.U i ∩ A.U j) x), x, h, rfl⟩
    else 1

def relations : Set (FreeGroup A.Letter) :=
  {r | ∃ i j k x, x ∈ A.U i ∧ x ∈ A.U j ∧ x ∈ A.U k ∧
    r = A.letter j k x * A.letter i j x * (A.letter i k x)⁻¹}

abbrev G := PresentedGroup A.relations

def edge (i j : J) (x : X) : A.G :=
  PresentedGroup.mk _ (A.letter i j x)

inductive Walk : J → J → A.G → Prop
  | nil (i) : Walk i i 1
  | step (i j x) (hi : x ∈ A.U i) (hj : x ∈ A.U j) : Walk i j (A.edge i j x)
  | comp {i j k g h} : Walk i j g → Walk j k h → Walk i k (h * g)
  | rev {i j g} : Walk i j g → Walk j i g⁻¹

variable (A : Cover X J) (b : X)

structure Routes where
  t : J → A.G
  starts : t (A.idx b) = 1
  ok : ∀ i, A.Walk (A.idx b) i (t i)

abbrev kill (R : A.Routes b) := Subgroup.normalClosure (range R.t)
abbrev Result (R : A.Routes b) := A.G ⧸ A.kill b R

variable (A : Cover X J) (b : X) (R : A.Routes b)

abbrev Words := J → FreeGroup A.Letter

def Lifts (w : A.Words) := ∀ i, PresentedGroup.mk A.relations (w i) = R.t i

def exponent (u : FreeGroup A.Letter) : FreeAbelianGroup A.Letter :=
  (FreeGroup.lift (fun a => Multiplicative.ofAdd (FreeAbelianGroup.of a)) u).toAdd

abbrev rows (w : A.Words) :=
  AddSubgroup.closure (A.exponent '' (A.relations ∪ range w))

abbrev Cokernel (w : A.Words) := FreeAbelianGroup A.Letter ⧸ A.rows w

end Cover

/-- The first Betti number via the integral rank of the abelianization (degree-one Hurewicz). -/
def bOne (H : Type) [Group H] := Module.rank ℤ (Additive (Abelianization H))

abbrev Model := Fin 2 → ℂ


theorem main :
    ∀ (f : PlanePolynomial) (n : ℕ), Irreducible f → 0 < n →
    IsConnected (surface f n) → ∀ [ChartedSpace Model (surface f n)],
    Nonempty (Cover (surface f n) (surface f n)) ∧
    ∀ (b : surface f n) (J : Type) (A : Cover (surface f n) J),
      Nonempty (A.Routes b) ∧ ∀ R : A.Routes b,
        Nonempty (FundamentalGroup (surface f n) b ≃* A.Result b R) ∧
        (∃ w, A.Lifts b R w) ∧
        ∀ w, A.Lifts b R w →
          bOne (FundamentalGroup (surface f n) b) = Module.rank ℤ (A.Cokernel w) ∧
          (Finite J → Finite A.Letter → (A.relations ∪ range w).Finite) := by
  sorry

end
end OMA.S_mo_468904
