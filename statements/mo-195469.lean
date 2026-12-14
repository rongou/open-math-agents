import Mathlib.Tactic.Ring

/-!
# MathOverflow 195469: Complex lines arrangements from a given wiring diagram

Source: https://mathoverflow.net/questions/195469
Title: Complex lines arrangements from a given wiring diagram

Question: Given an abstract wiring diagram W (Arvola; Cohen-Suciu), does there always exist
a complex line arrangement A in C^2 whose associated wiring diagram is W?

Answer: Certainly not. Take the wiring diagram of a Desargues arrangement with one of the
ten triple points perturbed into three double points. The perturbed diagram remains a valid
abstract wiring diagram (of pseudo-lines), yet by Desargues's theorem it cannot be realized
by any line arrangement in K^2 over any field K (in particular over C).

We formalize:
1. Abstract wiring diagrams `WiringDiagram n` as sequences of contiguous half-twist crossings
   `[lo, hi]`, together with wire-permutation evolution, intersection blocks, validity
   (`IsValidWiringDiagram`: final permutation is full reversal and every pair of wires meets
   in a unique crossing), and triple-concurrency predicate `AreCollinearInWiring`.
2. Affine line arrangements `Fin n -> AffineLine K` over any field K (lines `a*x + b*y + c = 0`
   in K^2 with `(a, b) != (0, 0)`), pairwise unique intersection, triple concurrency, and
   combinatorial realization `RealizesWiring W A`.
3. The concrete 10-line Desargues wiring diagram `desarguesWiring` (25 crossings: 10 triple,
   15 double) and its explicit realization `desarguesLinesQ` by 10 rational lines in Q^2.
4. The perturbed non-Desargues wiring diagram `nonDesarguesWiring` (27 crossings: 9 triple,
   18 double), obtained by perturbing the triple crossing {C1, C2, M} at [6, 8] into three
   double crossings [6, 7], [7, 8], [6, 7]: we prove it is a valid abstract wiring diagram
   yet admits NO line-arrangement realization in K^2 over ANY field K.
-/

namespace OMA.S_mo_195469

/-- A single crossing event in an n-wire abstract wiring diagram: the contiguous block of
    wires at positions `[lo, hi]` (`lo < hi < n`) meet at a single vertex and reverse order. -/
structure Crossing (n : Nat) where
  lo : Nat
  hi : Nat
  lt_lo_hi : lo < hi
  lt_hi_n : hi < n

/-- An abstract wiring diagram on `n` wires is a list of crossing events. -/
abbrev WiringDiagram (n : Nat) : Type := List (Crossing n)

/-- Apply a half-twist crossing `[lo, hi]` to a wire ordering `perm : Fin n -> Fin n`,
    reversing positions `lo .. hi` and fixing all other positions. -/
def applyCrossing {n : Nat} (c : Crossing n) (perm : Fin n -> Fin n) : Fin n -> Fin n :=
  fun pos =>
    if h : c.lo ≤ pos.val ∧ pos.val ≤ c.hi then
      perm ⟨c.lo + c.hi - pos.val, by have := c.lt_hi_n; omega⟩
    else
      perm pos

/-- Collect the list of intersection blocks (lists of wire indices meeting at each crossing)
    along with the final wire ordering produced by running the wiring diagram from the
    identity ordering. -/
def runWiringAux {n : Nat} :
    WiringDiagram n -> (Fin n -> Fin n) -> List (List (Fin n)) × (Fin n -> Fin n)
  | [], perm => ([], perm)
  | c :: rest, perm =>
    let blk : List (Fin n) :=
      (List.finRange n).filterMap fun pos =>
        if c.lo ≤ pos.val ∧ pos.val ≤ c.hi then some (perm pos) else none
    let (blks, finalPerm) := runWiringAux rest (applyCrossing c perm)
    (blk :: blks, finalPerm)

/-- The list of intersection blocks of an abstract wiring diagram `W`. -/
def wiringBlocks {n : Nat} (W : WiringDiagram n) : List (List (Fin n)) :=
  (runWiringAux W id).1

/-- The final wire ordering after running all crossings of `W`. -/
def wiringFinalPerm {n : Nat} (W : WiringDiagram n) : Fin n -> Fin n :=
  (runWiringAux W id).2

/-- Count how many crossing blocks of `W` contain both wires `i` and `j`. -/
def pairMeetingCount {n : Nat} (W : WiringDiagram n) (i j : Fin n) : Nat :=
  ((wiringBlocks W).filter fun blk => blk.contains i && blk.contains j).length

/-- An abstract wiring diagram on `n` wires is valid (a simple pseudo-line wiring diagram)
    if every pair of distinct wires meets in a unique crossing block and the final ordering
    is the full reversal `pos |-> n - 1 - pos`. -/
def IsValidWiringDiagram {n : Nat} (W : WiringDiagram n) : Prop :=
  (∀ pos : Fin n, (wiringFinalPerm W pos).val = n - 1 - pos.val) ∧
  (∀ i j : Fin n, i.val < j.val -> pairMeetingCount W i j = 1)

/-- Three wires `i, j, k` are concurrent in the wiring diagram `W` iff some crossing block
    of `W` contains all three wires. -/
def AreConcurrentInWiring {n : Nat} (W : WiringDiagram n) (i j k : Fin n) : Prop :=
  (wiringBlocks W).any (fun blk => blk.contains i && blk.contains j && blk.contains k) = true

/-- An affine line `a * x + b * y + c = 0` in `K^2` over a field `K`. -/
structure AffineLine (K : Type) [Field K] where
  a : K
  b : K
  c : K
  nondeg : a ≠ 0 ∨ b ≠ 0

/-- Incidence of a point `(x, y) in K^2` on an affine line `L`. -/
def OnLine {K : Type} [Field K] (L : AffineLine K) (p : K × K) : Prop :=
  L.a * p.1 + L.b * p.2 + L.c = 0

/-- Two affine lines in `K^2` intersect at a unique affine point (non-parallel and distinct). -/
def IntersectsUniquely {K : Type} [Field K] (L1 L2 : AffineLine K) : Prop :=
  L1.a * L2.b - L1.b * L2.a ≠ 0

/-- Three affine lines in `K^2` are concurrent if they share a common point in `K^2`. -/
def Concurrent {K : Type} [Field K] (L1 L2 L3 : AffineLine K) : Prop :=
  ∃ p : K × K, OnLine L1 p ∧ OnLine L2 p ∧ OnLine L3 p

/-- A line arrangement `A : Fin n -> AffineLine K` in `K^2` realizes the incidence structure
    of a wiring diagram `W` if all pairs of distinct lines intersect uniquely in `K^2` and
    every triple of distinct lines is concurrent in `K^2` iff the three wires are concurrent
    in `W`. -/
def RealizesWiring {K : Type} [Field K] {n : Nat}
    (W : WiringDiagram n) (A : Fin n -> AffineLine K) : Prop :=
  (∀ i j : Fin n, i ≠ j -> IntersectsUniquely (A i) (A j)) ∧
  (∀ i j k : Fin n, i ≠ j -> i ≠ k -> j ≠ k ->
    (Concurrent (A i) (A j) (A k) ↔ AreConcurrentInWiring W i j k))

/-- Helper constructor for a crossing event on 10 wires. -/
def mkC10 (lo hi : Nat) (h1 : lo < hi) (h2 : hi < 10) : Crossing 10 :=
  ⟨lo, hi, h1, h2⟩

/-- Concrete 10-wire Desargues wiring diagram (25 crossings: 10 triple, 15 double).
    Wire indices: 0=LR, 1=C1, 2=LQ, 3=A1, 4=LP, 5=B1, 6=A2, 7=B2, 8=M, 9=C2. -/
def desarguesWiring : WiringDiagram 10 :=
  [ mkC10 0 1 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 1 3 (by decide) (by decide),
    mkC10 3 5 (by decide) (by decide),
    mkC10 2 3 (by decide) (by decide),
    mkC10 0 2 (by decide) (by decide),
    mkC10 2 4 (by decide) (by decide),
    mkC10 5 7 (by decide) (by decide),
    mkC10 7 8 (by decide) (by decide),
    mkC10 8 9 (by decide) (by decide),
    mkC10 4 5 (by decide) (by decide),
    mkC10 5 6 (by decide) (by decide),
    mkC10 6 8 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 2 3 (by decide) (by decide),
    mkC10 4 6 (by decide) (by decide),
    mkC10 6 7 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 4 6 (by decide) (by decide),
    mkC10 1 3 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 4 5 (by decide) (by decide),
    mkC10 0 1 (by decide) (by decide),
    mkC10 1 3 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide) ]

/-- Concrete 10-wire non-Desargues wiring diagram (27 crossings: 9 triple, 18 double),
    obtained from `desarguesWiring` by perturbing the triple crossing `[6, 8]` (wires
    `{1=C1, 8=M, 9=C2}`) into three double crossings `[6, 7]`, `[7, 8]`, `[6, 7]`. -/
def nonDesarguesWiring : WiringDiagram 10 :=
  [ mkC10 0 1 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 1 3 (by decide) (by decide),
    mkC10 3 5 (by decide) (by decide),
    mkC10 2 3 (by decide) (by decide),
    mkC10 0 2 (by decide) (by decide),
    mkC10 2 4 (by decide) (by decide),
    mkC10 5 7 (by decide) (by decide),
    mkC10 7 8 (by decide) (by decide),
    mkC10 8 9 (by decide) (by decide),
    mkC10 4 5 (by decide) (by decide),
    mkC10 5 6 (by decide) (by decide),
    mkC10 6 7 (by decide) (by decide),
    mkC10 7 8 (by decide) (by decide),
    mkC10 6 7 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 2 3 (by decide) (by decide),
    mkC10 4 6 (by decide) (by decide),
    mkC10 6 7 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 4 6 (by decide) (by decide),
    mkC10 1 3 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide),
    mkC10 4 5 (by decide) (by decide),
    mkC10 0 1 (by decide) (by decide),
    mkC10 1 3 (by decide) (by decide),
    mkC10 3 4 (by decide) (by decide) ]

/-- Explicit rational line arrangement in `Q^2` realizing `desarguesWiring`:
    0: 2x - y = 0,          1: 5x - 3y - 10 = 0,    2: x - y = 0,
    3: 3x - 4y + 5 = 0,     4: y = 0,               5: 2x + y - 4 = 0,
    6: 6x + y - 56 = 0,     7: 7x + y - 63 = 0,     8: 606x + 83y - 5524 = 0,
    9: 8x + y - 72 = 0. -/
def desarguesLinesQ : Fin 10 -> AffineLine Rat
  | ⟨0, _⟩ => ⟨2, -1, 0, Or.inl (by decide)⟩
  | ⟨1, _⟩ => ⟨5, -3, -10, Or.inl (by decide)⟩
  | ⟨2, _⟩ => ⟨1, -1, 0, Or.inl (by decide)⟩
  | ⟨3, _⟩ => ⟨3, -4, 5, Or.inl (by decide)⟩
  | ⟨4, _⟩ => ⟨0, 1, 0, Or.inr (by decide)⟩
  | ⟨5, _⟩ => ⟨2, 1, -4, Or.inl (by decide)⟩
  | ⟨6, _⟩ => ⟨6, 1, -56, Or.inl (by decide)⟩
  | ⟨7, _⟩ => ⟨7, 1, -63, Or.inl (by decide)⟩
  | ⟨8, _⟩ => ⟨606, 83, -5524, Or.inl (by decide)⟩
  | ⟨9, _⟩ => ⟨8, 1, -72, Or.inl (by decide)⟩

/-- Main theorem (MO 195469):
    (1) Positive witness: `desarguesWiring` is a valid 10-wire abstract wiring diagram
        and is realized in `Q^2` by the concrete rational line arrangement `desarguesLinesQ`.
    (2) Negative answer to the MathOverflow question: `nonDesarguesWiring` (obtained by
        perturbing one triple point of `desarguesWiring` into three double points) is a
        valid 10-wire abstract wiring diagram, yet for EVERY field `K` (in particular C),
        there does NOT exist any affine line arrangement `A : Fin 10 -> AffineLine K`
        realizing `nonDesarguesWiring`. -/
theorem main :
    (IsValidWiringDiagram desarguesWiring ∧
      RealizesWiring desarguesWiring desarguesLinesQ) ∧
    (IsValidWiringDiagram nonDesarguesWiring ∧
      ∀ (K : Type) [Field K],
        ¬ ∃ A : Fin 10 -> AffineLine K, RealizesWiring nonDesarguesWiring A) := by
  sorry

end OMA.S_mo_195469
