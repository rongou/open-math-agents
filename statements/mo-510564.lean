import Mathlib

/-!
# Factoring and discrete logarithm over elliptic curves

Source: https://mathoverflow.net/questions/510564 (Turbo, CC BY-SA)
Credit: @tempico

The source asks whether integer factoring is reducible to the elliptic-curve
discrete logarithm problem (ECDLP):

* Is factoring reducible to any ECDLP?
* Is factoring reducible to ECDLP where the underlying cyclic groups have
  efficient bilinear pairing?

`main` below pins the first bullet as the positive claim: there exists a
randomized polynomial-time oracle computation that, given access to any
correct oracle for the ECDLP membership language over prime-field
Weierstrass curves, outputs a nontrivial divisor of every composite
integer, with the standard bounded-error success convention (at least two
thirds of the random tapes succeed for every input).

Translation notes, stated so a reviewer can check faithfulness against the
source question:

* factoring is the search task on composite integers: given N with
  2 <= N and some nontrivial divisor d (1 < d < N, d dividing N), find
  such a d; the success condition is imposed on composite N only, since a
  prime has no nontrivial divisor — the standard promise reading of the
  factoring task;
* ECDLP is rendered as its decision language: the set of encoded tuples
  (prime p, Weierstrass coefficients, base point P, target point Q) over
  the prime field ZMod p such that Q lies in the cyclic subgroup generated
  by P, that is, some natural multiple of P equals Q in the group of
  nonsingular affine points of the curve (Mathlib's WeierstrassCurve.Affine
  with its group law); an oracle deciding this language is exactly the
  decision form of the discrete-log search problem;
* the reduction is a randomized polynomial-time Turing (oracle)
  reduction: one machine, one tape, a distinguished query state, a
  polynomial step bound covering the encoded input and the random tape,
  and the standard bounded-error convention over random tapes of length
  polynomial in the input length;
* the second bullet (the pairing-friendly variant, the asker's main
  interest) is recorded in the docstring of `main` as a tagged follow-up
  target: the same reduction with the underlying cyclic groups restricted
  to those carrying an efficient bilinear pairing. Bilinear-pairing
  machinery is out of the scope of this statement, so that variant is not
  stated here.

Every notion is defined in this file from the one-tape model below (the
same pattern as the merged statement for mo-371362); the encodings are
self-delimiting and uniquely decodable.
-/

namespace OMA.S_mo_510564

/-! ## A standard one-tape Turing machine model -/

/-- Tape symbols: the two bits and the blank. -/
inductive Sym
  | zero | one | blank

/-- Head movement directions. -/
inductive Dir
  | L | R

def symBit : Sym → Bool
  | Sym.zero => false
  | Sym.one => true
  | Sym.blank => false

def symOf : Bool → Sym
  | false => Sym.zero
  | true => Sym.one

/-- True exactly on nonblank symbols. -/
def nonBlank : Sym → Bool
  | Sym.blank => false
  | Sym.zero => true
  | Sym.one => true

def symsOf : List Bool → List Sym := List.map symOf
def bitsOf : List Sym → List Bool := List.map symBit

/-- A machine configuration: state, tape contents left of the head (stored
reversed), the symbol under the head, and the tape contents to the right. -/
structure Cfg where
  st : ℕ
  left : List Sym
  head : Sym
  right : List Sym

/-- A deterministic one-tape Turing machine: a transition function from state
and read symbol to a next state, a written symbol, and a move; no transition
means halting.  The initial state is 0. -/
structure TM where
  trans : ℕ → Sym → Option (ℕ × Sym × Dir)

/-- One step of a machine; a halted configuration is a fixed point. -/
def step (M : TM) (c : Cfg) : Cfg :=
  match M.trans c.st c.head with
  | none => c
  | some (q, s, Dir.L) =>
    match c.left with
    | [] => { st := q, left := [], head := Sym.blank, right := s :: c.right }
    | a :: l => { st := q, left := l, head := a, right := s :: c.right }
  | some (q, s, Dir.R) =>
    match c.right with
    | [] => { st := q, left := s :: c.left, head := Sym.blank, right := [] }
    | b :: r => { st := q, left := s :: c.left, head := b, right := r }

/-- Running a machine for a given number of steps from a configuration. -/
def run (M : TM) : ℕ → Cfg → Cfg
  | 0, c => c
  | n + 1, c => run M n (step M c)

/-- Initial configuration: state 0, the head on the first symbol of the input
(or on the blank square for the empty input), the rest of the input to the
right, blank tape everywhere else. -/
def initCfg : List Sym → Cfg
  | [] => { st := 0, left := [], head := Sym.blank, right := [] }
  | s :: r => { st := 0, left := [], head := s, right := r }

/-- Output convention: on halting, the output is the maximal block of nonblank
squares from the head position rightwards, read as bits. -/
def outBits (c : Cfg) : List Bool :=
  bitsOf ((c.head :: c.right).takeWhile nonBlank)

/-- The input for a computation with a main input x and an auxiliary tape w:
x, then a blank separator, then w. -/
def pairTape (x w : List Bool) : List Sym :=
  symsOf x ++ [Sym.blank] ++ symsOf w

/-! ## Encodings -/

/-- Standard binary representation of a natural number, most significant bit
first; for n >= 1 it starts with the bit true. -/
def natBits (n : ℕ) : List Bool :=
  match n with
  | 0 => []
  | n + 1 => natBits ((n + 1) / 2) ++ [(n + 1) % 2 == 1]
termination_by n
decreasing_by omega

/-- Self-delimiting binary encoding of a natural number: as many bits false
as the binary representation has bits, then a bit true, then the binary
representation.  Each block is self-delimiting, so every encoding determines
its own parse and is injective. -/
def encNat (n : ℕ) : List Bool :=
  List.replicate (natBits n).length false ++ true :: natBits n

/-- Self-delimiting binary encoding of an integer: a sign bit (true when the
integer is negative) followed by the self-delimiting encoding of the absolute
value.  The sign and the absolute value determine the integer uniquely, and
each block is self-delimiting. -/
def encInt (i : ℤ) : List Bool :=
  [decide (i < 0)] ++ encNat i.natAbs

/-! ## Oracle machines -/

/-- The oracle query written on the tape: the maximal block of nonblank
squares from the head position rightwards, read as bits. -/
def queryOf : List Sym → List Bool :=
  fun t => bitsOf (t.takeWhile nonBlank)

/-- One step of an oracle machine with answer function A.  State 1 is the
query state: the machine writes its query string on the tape to the right of
the head, and in one step the oracle reads the query q, replaces the head
symbol by the answer bit A q, and passes control to state 2, from which the
machine's own program resumes with the answer under the head.  In every other
state the machine takes its ordinary step.  The initial state is 0, so a
machine never queries by accident, and each query costs one step. -/
def ostep (M : TM) (A : List Bool → Bool) (c : Cfg) : Cfg :=
  if c.st = 1 then
    { st := 2, left := c.left, head := symOf (A (queryOf c.right)), right := c.right }
  else step M c

/-- Running an oracle machine for a given number of steps from a
configuration; as with `run`, a configuration that the machine has left
unchanged stays unchanged. -/
def orun (M : TM) (A : List Bool → Bool) : ℕ → Cfg → Cfg
  | 0, c => c
  | n + 1, c => orun M A n (ostep M A c)

/-! ## The ECDLP language -/

/-- The discrete-log relation on a prime-field Weierstrass curve: with W the
curve over ZMod p with coefficients a1 a2 a3 a4 a6 (a field, since p is
prime), the base point P = (xP, yP) and the target point Q = (xQ, yQ) are
nonsingular affine points of W, and Q lies in the cyclic subgroup generated
by P: some natural multiple of P equals Q in the group of nonsingular
points. -/
def ecdlpRel (p : ℕ) [Fact p.Prime] (a1 a2 a3 a4 a6 xP yP xQ yQ : ZMod p) : Prop :=
  let W : WeierstrassCurve.Affine (ZMod p) := ⟨a1, a2, a3, a4, a6⟩
  ∃ (hP : W.Nonsingular xP yP) (hQ : W.Nonsingular xQ yQ) (k : ℕ),
    k • WeierstrassCurve.Affine.Point.some xP yP hP
      = WeierstrassCurve.Affine.Point.some xQ yQ hQ

/-- The ECDLP membership language: the set of binary strings that encode a
tuple (prime p, curve coefficients a1 a2 a3 a4 a6, base point (xP, yP),
target point (xQ, yQ)) over the prime field ZMod p whose discrete-log
relation holds.  Values of ZMod p are encoded by their natural
representatives; each block is self-delimiting, so every string in the
language has a unique parse. -/
def ecdlpLang : Set (List Bool) :=
  {s | ∃ p : ℕ, ∃ hp : p.Prime, ∃ (a1 a2 a3 a4 a6 xP yP xQ yQ : ZMod p),
    (encNat p ++ encNat a1.val ++ encNat a2.val ++ encNat a3.val ++ encNat a4.val
      ++ encNat a6.val ++ encNat xP.val ++ encNat yP.val ++ encNat xQ.val
      ++ encNat yQ.val) = s
      ∧ @ecdlpRel p ⟨hp⟩ a1 a2 a3 a4 a6 xP yP xQ yQ}

/-! ## The reduction -/

/-- Success of an oracle machine M with answer function A on input N with
random tape r: after c * (encoded length of N + 1 + length of r) ^ k + c
steps (a polynomial bound), the nonblank block on the tape encodes an
integer d with 1 < d < N and d dividing N — a nontrivial divisor of N.  A
configuration the machine has halted on is a fixed point of the step
function, so the output is read from the configuration reached within the
bound. -/
def successOn (M : TM) (A : List Bool → Bool) (c k : ℕ) (N : ℤ) (r : List Bool) : Prop :=
  ∃ d : ℤ,
    outBits (orun M A (c * ((encInt N).length + 1 + r.length) ^ k + c)
      (initCfg (pairTape (encInt N) r))) = encInt d
    ∧ 1 < d ∧ d < N ∧ d ∣ N

open Classical in
/-- The first bullet of the source, as a positive claim: factoring reduces
to the ECDLP.  There is a machine M and constants c, k, e such that, for
EVERY answer function A correct for the ECDLP language (A q is true exactly
on the members of ecdlpLang), and every composite N with 2 <= N (some d
with 1 < d < N divides N), at least two thirds of the random tapes of
length e * (encoded length of N) + e succeed: running M on the encoded N
and the random tape for the polynomial time bound, the output encodes a
nontrivial divisor of N.  The random-tape length is polynomial in the input
length, the time bound covers the input and the random tape, and the
two-thirds threshold is the standard bounded-error convention; this is the
standard form of a randomized polynomial-time Turing (oracle) reduction. -/
def factoringReducesToECDLP : Prop :=
  ∃ (c k e : ℕ) (M : TM),
    ∀ A : List Bool → Bool,
      (∀ q : List Bool, A q = true ↔ q ∈ ecdlpLang) →
        ∀ N : ℤ, 2 ≤ N →
          (∃ d : ℤ, 1 < d ∧ d < N ∧ d ∣ N) →
            3 * ((Finset.univ : Finset (Fin (e * (encInt N).length + e) → Bool)).filter
              (fun r => successOn M A c k N (List.ofFn r))).card
              ≥ 2 * 2 ^ (e * (encInt N).length + e)

/-- The main claim: factoring is reducible to the ECDLP (the first bullet of
the source).  Follow-up target, tagged here: the second bullet — the same
reduction with the underlying cyclic groups restricted to those carrying an
efficient bilinear pairing, the asker's main interest — is not stated,
because bilinear-pairing machinery is out of the scope of this statement. -/
theorem main : factoringReducesToECDLP := by
  sorry

end OMA.S_mo_510564
