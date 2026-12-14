import Mathlib

/-!
# The homological and quantum filtrations of Szabó's complex

Source: https://mathoverflow.net/questions/404473

Szabó, *A geometric spectral sequence in Khovanov homology*, Section 7,
https://arxiv.org/abs/1010.4252v2, uses the grading δ = q - 2h. The component d_i
raises h by i ≥ 1 and q by 2i - 2. Therefore the total differential lowers δ
by two and sends each homogeneous piece to the indicated sum of pieces.

The argument applies to any such differential on a bigraded vector space over
the field with two elements. The input pieces are indexed by (δ, h); the piece
at (δ, h) has quantum grading q = 2h + δ. Both filtrations are built from
their own cutoff on these pieces. The compressed quantum index is
k = (q - (δ mod 2))/2 on each of the two parity subcomplexes.

A page is described by its subquotient of representatives in the original
complex. A comparison identifies the subquotients and commutes with the
differentials induced by the total differential on representatives.
-/

namespace OMA.S_mo_404473

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

abbrev Pieces (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  ℤ → ℤ → Submodule (ZMod 2) V

abbrev Differential (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :=
  V →ₗ[ZMod 2] V

def homological (G : Pieces V) (δ p : ℤ) : Submodule (ZMod 2) V :=
  ⨆ (h : ℤ) (_ : p ≤ h), G δ h

def quantum (G : Pieces V) (δ q : ℤ) : Submodule (ZMod 2) V :=
  ⨆ (h : ℤ) (_ : q ≤ 2 * h + δ), G δ h

def compressedQuantum (G : Pieces V) (δ k : ℤ) : Submodule (ZMod 2) V :=
  quantum G δ (2 * k + δ % 2)

def IsFiltered (d : Differential V) (F : Pieces V) : Prop :=
  (∀ δ, Antitone (F δ)) ∧ ∀ δ p, F δ p ≤ (F (δ - 2) p).comap d

structure PageData (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] where
  cycles : Submodule (ZMod 2) V
  boundaries : Submodule (ZMod 2) V

namespace PageData

abbrev relations (A : PageData V) : Submodule (ZMod 2) A.cycles :=
  A.boundaries.comap A.cycles.subtype

abbrev Page (A : PageData V) : Type _ :=
  A.cycles ⧸ A.relations

def Descends (d : Differential V) (A B : PageData V) : Prop :=
  A.cycles ≤ B.cycles.comap d ∧ A.boundaries ≤ B.boundaries.comap d

def differential {d : Differential V} {A B : PageData V} (hd : Descends d A B) :
    A.Page →ₗ[ZMod 2] B.Page :=
  let onCycles : A.cycles →ₗ[ZMod 2] B.cycles :=
    (d.comp A.cycles.subtype).codRestrict B.cycles fun x => hd.1 x.property
  A.relations.mapQ B.relations onCycles fun _ hx => hd.2 hx

def identify {A B : PageData V} (h : A = B) : A.Page ≃ₗ[ZMod 2] B.Page := by
  cases h
  exact LinearEquiv.refl _ _

def SameDifferential (d : Differential V) (A B A' B' : PageData V) : Prop :=
  ∃ (hA : A = A') (hB : B = B') (hd : Descends d A B) (hd' : Descends d A' B'),
    (identify hB).toLinearMap.comp (differential hd) =
      (differential hd').comp (identify hA).toLinearMap

end PageData

/-- The usual subquotient for the page of a decreasing filtration.
The second summand in the denominator consists of differentials of
representatives on the preceding page in degree δ + 2. -/
def page (F : Pieces V) (d : Differential V) (δ p r : ℤ) : PageData V :=
  let next := (F (δ - 2) (p + r)).comap d
  ⟨F δ p ⊓ next,
    (F δ (p + 1) ⊓ next) ⊔ ((F (δ + 2) (p - r + 1) ⊓ (F δ p).comap d).map d)⟩

namespace TorusLink

abbrev Label := ℕ × ℕ

/-- Each row has three top and then three bottom ports. The successive
crossings of the positive three-braid are 0, 1, 0, 1, 0, 1, where a
crossing number in this word denotes the left strand. Closing each
bottom strand to its corresponding top strand by nested arcs outside
the braid rectangle gives T(3,3). The decoration directs every surgery
arc from the left strand to the right. -/
def leftStrand (row : ℕ) : ℕ := row % 2

def wire (v : ℕ) : ℕ :=
  if v % 6 < 3 then 6 * ((v / 6 + 5) % 6) + 3 + v % 3
  else 6 * ((v / 6 + 1) % 6) + v % 3

/-- The zero smoothing is vertical. The one smoothing joins the two top
ports and the two bottom ports at its crossing. -/
def smooth (I v : ℕ) : ℕ :=
  let row := v / 6
  let col := v % 3
  let left := leftStrand row
  if I.testBit row && (col == left || col == left + 1) then
    v - col + (2 * left + 1 - col)
  else if v % 6 < 3 then v + 3 else v - 3

def walk (I start : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v =>
    let w := smooth I v
    let next := wire w
    v :: w :: (if next == start then [] else walk I start fuel next)

def circlesAux (I : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ | _, [] => []
  | fuel + 1, start :: rest =>
    let circle := walk I start 18 start
    circle :: circlesAux I fuel (rest.filter fun v => !circle.contains v)

def circles (I : ℕ) : List (List ℕ) :=
  circlesAux I 36 (List.range 36)

def circleAt (cs : List (List ℕ)) (port : ℕ) : ℕ :=
  cs.findIdx fun c => c.contains port

def leftPort (row : ℕ) : ℕ := 6 * row + leftStrand row

def ports (row : ℕ) : List ℕ :=
  let v := leftPort row
  [v, v + 1, v + 3, v + 4]

def height (I : ℕ) : ℕ :=
  ((List.range 6).filter I.testBit).length

/-- The braid has six positive crossings and no negative crossings. -/
def quantumDegree (a : Label) : ℤ :=
  6 + (height a.1 : ℤ) + (circles a.1).length -
    2 * (((List.range 4).filter a.2.testBit).length : ℤ)

def valid (a : Label) : Bool := decide (a.2 < 2 ^ (circles a.1).length)

abbrev Generator := {a : Fin 64 × Fin 16 // valid (a.1.val, a.2.val) = true}

def label (a : Generator) : Label := (a.val.1.val, a.val.2.val)

def h (a : Generator) : ℤ := height (label a).1

def delta (a : Generator) : ℤ := quantumDegree (label a) - 2 * h a

structure Endpoint where
  circle : ℕ
  position : ℕ
  rightSide : Bool

/-- Choose the orientation of each resolved circle by the traversal
in `walk`. A left-to-right surgery arc is on the right side at a
downward right endpoint or at an upward left endpoint. -/
def endpoint (cs : List (List ℕ)) (row : ℕ) (right : Bool) : Endpoint :=
  let v := leftPort row + if right then 1 else 0
  let c := circleAt cs v
  let pos := (cs[c]?.getD []).findIdx (· == v)
  ⟨c, pos, (pos % 2 == 0) == right⟩

def between (a b c : ℕ) : Bool :=
  decide (a < b ∧ b < c ∨ b < c ∧ c < a ∨ c < a ∧ a < b)

def mask (xs : List ℕ) : ℕ := (xs.map fun i => 2 ^ i).sum

def active (cs : List (List ℕ)) (ps : List ℕ) : List ℕ :=
  (List.range cs.length).filter fun i => (cs[i]?.getD []).any ps.contains

def passiveMask (src tgt : List (List ℕ)) (rows : List ℕ) (m : ℕ) : ℕ :=
  let ps := rows.flatMap ports
  mask ((List.range tgt.length).filter fun i =>
    let c := tgt[i]?.getD []
    !(c.any ps.contains) && c.any (fun v => m.testBit (circleAt src v)))

/-- The ordinary merge and split maps on an edge of the cube. A set bit
in the label specifies the generator x on the corresponding circle. -/
def edge (a : Label) (row : ℕ) : List Label :=
  let J := a.1 + 2 ^ row
  let src := circles a.1
  let tgt := circles J
  let input := active src (ports row)
  let output := active tgt (ports row)
  let marked := (input.filter a.2.testBit).length
  let passive := passiveMask src tgt [row] a.2
  let outputs :=
    if input.length == 2 then
      if marked == 0 then [0] else if marked == 1 then [mask output] else []
    else if marked == 0 then output.map (fun i => 2 ^ i) else [mask output]
  outputs.map fun m => (J, passive + m)

/-- The two-dimensional face rules of Szabó, Definition 3.1 and Figure 2.
The endpoints are read in the orientation that puts a given loop on the
right when comparing it with another endpoint. Reversing the chosen
orientation of a circle changes both the order and the side.

With three active starting circles, the two arrows must both point
towards or both point away from the central circle (types 2 and 3).
With two joining arcs the directions distinguish types 1 and 9.
In the mixed case, compare the join endpoint on the loop's circle with
the interval from the loop tail to its head (types 6 and 7).
For two loops, alternating endpoints give type 8 or 16. Otherwise type
4 has separated tails in cyclic order and type 5 has adjacent tails;
the difference records whether the loops lie on the same side.
The central ending circle, when needed, meets both dual arcs. -/
def square (a : Label) (i j : ℕ) : List Label :=
  let J := a.1 + 2 ^ i + 2 ^ j
  let src := circles a.1
  let tgt := circles J
  let input := active src (ports i ++ ports j)
  let output := active tgt (ports i ++ ports j)
  let marked := input.filter a.2.testBit
  let passive := passiveMask src tgt [i, j] a.2
  let central := (active tgt (ports i)).filter (active tgt (ports j)).contains
  let a₀ := endpoint src i false
  let a₁ := endpoint src i true
  let b₀ := endpoint src j false
  let b₁ := endpoint src j true
  let results :=
    match input.length with
    | 3 =>
      if (a₀.circle == b₀.circle && marked == input.filter (· != a₀.circle)) ||
         (a₁.circle == b₁.circle && marked == input.filter (· != a₁.circle))
      then [mask output] else []
    | 2 =>
      let aLoop := a₀.circle == a₁.circle
      let bLoop := b₀.circle == b₁.circle
      if !aLoop && !bLoop then
        if a₀.circle == b₀.circle then
          if marked.isEmpty then [0] else []
        else if marked == input then [mask output] else []
      else if aLoop != bLoop then
        let (tail, head, u, v) :=
          if aLoop then (a₀, a₁, b₀, b₁) else (b₀, b₁, a₀, a₁)
        let outwards := u.circle == tail.circle
        let join := if outwards then u else v
        let inInterval := between tail.position join.position head.position
        if (inInterval == tail.rightSide) == outwards &&
           marked == input.filter (· != tail.circle) then
          central.map (fun c => 2 ^ c)
        else []
      else []
    | 1 =>
      let tailInside := between a₀.position b₀.position a₁.position
      let headInside := between a₀.position b₁.position a₁.position
      if tailInside != headInside then
        if tailInside == a₀.rightSide then
          if marked.isEmpty then [0] else [mask output]
        else []
      else
        let tailsSeparate :=
          between a₀.position a₁.position b₀.position !=
            between a₀.position b₁.position b₀.position
        if (tailsSeparate == (a₀.rightSide == b₀.rightSide)) && marked.isEmpty then
          central.map (fun c => 2 ^ c)
        else []
    | _ => []
  results.map fun m => (J, passive + m)

def coefficient (k : ℕ) (a b : Label) : ZMod 2 :=
  let rows := (List.range 6).filter fun i => b.1.testBit i && !a.1.testBit i
  let output :=
    match k, rows with
    | 1, [i] => edge a i
    | 2, [i, j] => square a i j
    | _, _ => []
  if output.contains b then 1 else 0

abbrev Space := Generator → ZMod 2

def supported (P : Generator → Prop) : Submodule (ZMod 2) Space where
  carrier := {x | ∀ a, ¬ P a → x a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy a ha
    change x a + y a = 0
    rw [hx a ha, hy a ha, add_zero]
  smul_mem' := by
    intro s x hx a ha
    change s * x a = 0
    rw [hx a ha, mul_zero]

def grading (δ p : ℤ) : Submodule (ZMod 2) Space :=
  supported fun a => delta a = δ ∧ h a = p

noncomputable def basisVector (a : Generator) : Space := Pi.single a 1

/-- Only the edge and square coefficients of the unreduced Szabó differential
are needed on this diagram. The total differential is left arbitrary above
these coefficients, subject to its grading and its square being zero. -/
def FirstTwo (d : Differential Space) : Prop :=
  ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ a b : Generator,
    h b = h a + k → delta b = delta a - 2 →
    d (basisVector a) b = coefficient k (label a) (label b)

def RefutesShift (d : Differential Space) : Prop :=
  let Q₂ := (page (quantum grading) d 3 7 2).Page
  let H₃ := (page (homological grading) d 3 2 3).Page
  ¬ Nonempty (Q₂ ≃ₗ[ZMod 2] H₃)

end TorusLink

/-- In the six-crossing positive braid closure T(3,3), the quantum page
E′₂ and the homological page E₃ differ in bidegree (h,q) = (2,7).
The higher terms of Szabó's differential cannot change this obstruction.
Sections 5 and 7 of Szabó give the square-zero and grading conditions
for the total differential on this diagram. The comparison uses the
actual unreduced complex: its generators come from the closed braid,
and its first two differential components come from the edge and square
face rules. The circle bound ensures that every enhancement occurs. -/
def TorusLinkComparison : Prop :=
  (∀ I : Fin 64, (TorusLink.circles I.val).length ≤ 4) ∧
  ∀ d : Differential TorusLink.Space,
    (∀ x, d (d x) = 0) →
    (∀ δ p, TorusLink.grading δ p ≤
      (homological TorusLink.grading (δ - 2) (p + 1)).comap d) →
    TorusLink.FirstTwo d → TorusLink.RefutesShift d

def GeneralComparison : Prop :=
    ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
      (G : Pieces V) (d : Differential V),
      (∀ x, d (d x) = 0) →
      (∀ δ h, G δ h ≤ (homological G (δ - 2) (h + 1)).comap d) →
      let H := page (homological G) d
      let Q := page (quantum G) d
      let C := page (compressedQuantum G) d
      IsFiltered d (homological G) ∧ IsFiltered d (quantum G) ∧
      IsFiltered d (compressedQuantum G) ∧
      (∀ δ p s : ℤ, 1 ≤ s →
        PageData.SameDifferential d
          (H δ p (s + 1)) (H (δ - 2) (p + s + 1) (s + 1))
          (Q δ (2 * p + δ) (2 * s)) (Q (δ - 2) (2 * p + δ + 2 * s) (2 * s)) ∧
        Q δ (2 * p + δ) (2 * s - 1) = Q δ (2 * p + δ) (2 * s) ∧
        (∃ hd : PageData.Descends d
            (Q δ (2 * p + δ) (2 * s - 1))
            (Q (δ - 2) (2 * p + δ + (2 * s - 1)) (2 * s - 1)),
          PageData.differential hd = 0) ∧
        PageData.SameDifferential d
          (H δ p (s + 1)) (H (δ - 2) (p + s + 1) (s + 1))
          (C δ (p + δ / 2) s) (C (δ - 2) (p + δ / 2 + s) s)) ∧
      (∀ δ q r : ℤ, 1 ≤ r → (q - δ) % 2 = 1 →
        (Q δ q r).boundaries = (Q δ q r).cycles)

theorem main : GeneralComparison ∧ TorusLinkComparison := by
  sorry

end OMA.S_mo_404473
