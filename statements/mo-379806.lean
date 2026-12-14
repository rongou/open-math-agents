import Mathlib

namespace OMA.S_mo_379806

/-- A visit is a slot in the traversal and its parity, with true denoting even.
A dart at a visit is outgoing when its second coordinate is true. -/
abbrev Visit (n : ℕ) := Fin n × Bool

abbrev Dart (n : ℕ) := Visit n × Bool

/-- Crossing i is named by its odd visit, numbered 2i + 1.
Its even visit is numbered 2(evenPartner i) + 2. -/
structure Diagram (n : ℕ) where
  evenPartner : Equiv.Perm (Fin n)
  evenUnder : Fin n → Bool
  oddOutToEvenOutCCW : Fin n → Bool

def reverseDart {n : ℕ} : Dart n → Dart n
  | ((slot, even), outgoing) =>
    if outgoing then
      if even then ((finRotate n slot, false), false) else ((slot, true), false)
    else
      if even then ((slot, false), true) else (((finRotate n).symm slot, true), true)

def acrossEdge {n : ℕ} : Equiv.Perm (Dart n) :=
  Function.Involutive.toPerm reverseDart (by
    rintro ⟨⟨slot, _ | _⟩, _ | _⟩ <;>
      simp [reverseDart, -finRotate_apply, -finRotate_symm_apply])

def Diagram.turn {n : ℕ} (D : Diagram n) : Equiv.Perm (Dart n) where
  toFun := fun ((slot, even), outgoing) =>
    if even then
      let crossing := D.evenPartner.symm slot
      ((crossing, false), outgoing != D.oddOutToEvenOutCCW crossing)
    else
      ((D.evenPartner slot, true), outgoing == D.oddOutToEvenOutCCW slot)
  invFun := fun ((slot, even), outgoing) =>
    if even then
      let crossing := D.evenPartner.symm slot
      ((crossing, false), outgoing == D.oddOutToEvenOutCCW crossing)
    else
      ((D.evenPartner slot, true), outgoing != D.oddOutToEvenOutCCW slot)
  left_inv := by
    rintro ⟨⟨slot, _ | _⟩, _ | _⟩ <;> simp
  right_inv := by
    rintro ⟨⟨slot, _ | _⟩, _ | _⟩ <;> simp

def Diagram.face {n : ℕ} (D : Diagram n) : Equiv.Perm (Dart n) :=
  acrossEdge.trans D.turn

/-- The traversal connects the shadow. For positive n its n vertices and 2n
edges give the sphere condition of n + 2 face cycles, including fixed points. -/
def Diagram.IsPlanar {n : ℕ} (D : Diagram n) : Prop :=
  n = 0 ∨ Nat.card (Quotient (Equiv.Perm.SameCycle.setoid D.face)) = n + 2

def Diagram.code {n : ℕ} (D : Diagram n) : List ℤ :=
  List.ofFn fun i : Fin n =>
    let evenLabel : ℤ := 2 * ((D.evenPartner i).val : ℤ) + 2
    if D.evenUnder i then -evenLabel else evenLabel

/-- The visit position counted from zero. -/
def visitIndex {n : ℕ} (v : Visit n) : ℕ :=
  2 * v.1.val + v.2.toNat

def Diagram.visit {n : ℕ} (D : Diagram n) (i : Fin n) (even : Bool) : Visit n :=
  if even then (D.evenPartner i, true) else (i, false)

/-- Arcs are numbered cyclically by counting completed underpasses. -/
def Diagram.arc {n : ℕ} (D : Diagram n) (cut : ℕ) : Fin (max n 1) :=
  let count := (Finset.univ.filter fun i : Fin n =>
    visitIndex (D.visit i (D.evenUnder i)) < cut).card
  ⟨count % max n 1, Nat.mod_lt _ (by omega)⟩

def Diagram.wirtingerRelator {n : ℕ} (D : Diagram n) (i : Fin n) :
    FreeGroup (Fin (max n 1)) :=
  let under := visitIndex (D.visit i (D.evenUnder i))
  let overpass := visitIndex (D.visit i (!D.evenUnder i))
  let incoming := FreeGroup.of (D.arc under)
  let outgoing := FreeGroup.of (D.arc (under + 1))
  let overArc := FreeGroup.of (D.arc overpass)
  let conjugator := if D.oddOutToEvenOutCCW i == D.evenUnder i then overArc else overArc⁻¹
  conjugator * incoming * conjugator⁻¹ * outgoing⁻¹

abbrev Diagram.knotGroup {n : ℕ} (D : Diagram n) :=
  PresentedGroup (Set.range D.wirtingerRelator)

/--
MathOverflow question 379806 by user1437.
https://mathoverflow.net/questions/379806

Any two tame knots admitting diagrams with a common Dowker–Thistlethwaite
code have isomorphic knot groups.

The sentence beginning Given a (tame) knot diagram is modeled by a single
cyclic traversal of a classical diagram. At each crossing the two visits
alternate in the cyclic order of the darts. The Euler characteristic test
is the spherical rotation-system criterion. Removing a point outside the
diagram gives a plane diagram. The empty traversal denotes the circle with
no crossings.

The description of travelling around the knot and numbering each encounter
allows any starting point and direction. The even-odd pairs are indexed in
ascending odd order, and the even label is negative exactly on an underpass,
as in the question. The circle with no crossings has the empty code.

The question asks for isomorphism of knot groups, which the asker describes
as fundamental groups. The Wirtinger presentation of the complement group
has one meridian per arc between successive underpasses. At a crossing the
outgoing meridian is the incoming one conjugated by the over-arc meridian
or its inverse, according to the counterclockwise order of the outgoing
overpass and underpass darts. The crossing-free circle has one meridian and
no relators.

Numerical controls used the Lean definitions to compare codes, face cycle
counts, and Fox 3-colorings, counted by sending arc meridians to
transpositions of three letters. The crossing-free circle and the
one-crossing curl gave codes [] and [2] and three colorings each. The curl
gave three faces and its relator reduced to the empty word. The trefoil
and its planar reflection both gave [-4, -6, -2], five faces and nine
colorings. The sum of two trefoils and the sum with the second summand
reflected both gave [-4, -6, -2, -10, -12, -8], eight faces and 27
colorings. Switching one trefoil overpass gave [4, -6, -2], five faces
and three colorings. Reversing the cyclic order at just one trefoil
crossing gave three face cycles, which fails the five-face sphere test.

Rotation-system criterion at https://arxiv.org/abs/1507.03163
Wirtinger presentation at https://mathweb.ucsd.edu/~justin/190-W19/Roberts-Knotes-Jan2015.pdf
-/
theorem main : ∀ {n m : ℕ} (D : Diagram n) (E : Diagram m),
    D.IsPlanar → E.IsPlanar → D.code = E.code →
    Nonempty (D.knotGroup ≃* E.knotGroup) := by
  sorry

end OMA.S_mo_379806
