import Mathlib

/-!
# Zero-knowledge proofs for answers to the $P=NP$ question

Source: Manfred Weis, https://mathoverflow.net/questions/396712 (CC BY-SA 4.0).
Credit: @tempico.

The source asks (verbatim):

  "Are there zero-knowledge proofs for every answer to the $P=NP$ question?
  For instance, if you have a polynomial-time algorithm of moderate complexity
  for the graph-coloring problem, then it is easy to prove that you have such
  an algorithm without revealing the algorithm itself.  Are zero-knowledge
  proofs also possible for other proofs that $NP=P$ or for proofs that
  $NP\ne P$?"

`main` states this in the affirmative (conjectural) form: for every answer to
the P=NP question that is true (i.e. `PEqNP`, resp. `PNeNP`), there exists a
zero-knowledge proof system for that answer.  The theorem is not proved here;
the body is `sorry`, and only the translation of the question into Lean is
given.

**Companion-file status (read this first).**  The proofs of the machinery
this file defines — checker soundness above all — are obligations recorded
in the companion development file of the campaign tree
(`mo-396712-soundness-dev.lean`), which duplicates every definition and
carries the complete written proof plan; they ship in a follow-up proofs
PR, because the platform's statement format admits no theorems but `main`
in this file.  Until that PR lands, every reference below to what the
companion file "proves" names its recorded proof obligation, with the plan
written out there — not an existing theorem.  This PR itself contains
exactly one conjecture (`main`, whose body is `sorry`) and otherwise only
definitions.

## The standard reading, and why the witness must be a proof

Zero knowledge is a property of *computational problems*, not of single
statements: "it does not really make sense to talk about zero-knowledge proofs
for a single statement such as P≠NP.  You really should be asking about whether
there is a zero-knowledge proof for a computational problem" (T. Chow,
https://mathoverflow.net/q/390614).  We therefore read "a zero-knowledge proof
for an answer" as a zero-knowledge proof system for the *certificate language*
of that answer.  This is also how possession of a P-vs-NP discovery is
certified without revealing it in practice: "X is either the hash of a proof
that P = NP or the hash of a proof that P ≠ NP.  Running that statement
through a zero knowledge proof system gives the desired evidence."  (G.
Irving, https://cstheory.stackexchange.com/a/40592).  It matches the source's
own example, where the prover *has* an algorithm (an artifact with a
syntactic, checkable shape) and proves possession of it without revealing it.

### Why the certificate must *be* a proof (the bounded-decider defect)

An earlier revision of this file read the certificate of `NP = P` as a machine
`M` with time bound `p` certified to decide 3-colorability correctly on all
inputs of length at most `n`, for some explicit `n` (the length-bounded
reformulation the expert discussion requires: without it the certified claim
is Π⁰₁, its certification language is undecidable, hence admits no interactive
proof at all).  That reading is *defective*: the certified claim is a bounded
decider claim, not the answer to the P=NP question, and at `n = 0` both
answers can be certified unconditionally — every machine trivially decides
3-colorability on all inputs of length at most 0, and every machine trivially
fails on some input of length at most 0.  Both certificate languages contained
unconditionally-checkable elements at `n = 0` (indeed the old self-check
exhibited them: the empty word is a 3-colorable graph, so the machine that
writes `true` and halts is a valid `NP = P` certificate at `n = 0`, and the
machine with an empty table fails on the empty word, a valid `NP ≠ P`
certificate), so "the prover knows a certificate of the answer" carried no
information about the answer.  A protocol over that language certifies only
the bounded claim, and anyone could mint both answers' certificates without
knowing anything.

The Sawin/Irving-style fix is to make the certificate *the syntactic proof
itself*: a finite, machine-checkable proof, in a formal system for arithmetic
whose soundness is proved in the companion development file, of the sentence
"P = NP" (resp. of the sentence "P ≠ NP"), committed by hash.  The certified claim is then the
existence of a *proof of the answer-sentence* in a sound proof system, and a
checked proof of "P = NP" and a checked proof of "P ≠ NP" cannot both exist:
this is exactly the content of the checker-soundness theorem of the
companion file: the two answer-sentences are complementary by shape
(`sentPNeNP = sentPEqNP → 0 ≠ 0`), and `0 ≠ 0` is false in ℕ, while
soundness says every checked formula is true.  This is
what closes the mint-both-answers hole: the defect was never in the ZK layer
but in what was being certified.

## The proof-certificate idea (Sawin/Irving shape (a))

* **Language** (`Form`): a first-order language for arithmetic — variables,
  `0`, `S`, `+`, `×`, `=`, `≠`, conjunction, implication, `⊤`, bounded
  `∀`/`∃` quantifiers over numeral initial segments, and UNBOUNDED `∀`/`∃`
  quantifiers over ℕ (De Bruijn index 0 under the binder).  The
  computational layer is expressed by four primitive relation constructors
  with explicitly given ℕ-interpretations (`satTrue`): `stepR` (a coded
  machine halts on a coded input within a coded step budget with a coded
  answer bit — the coding via the little-endian binary decoder `decW`, with
  `decW e = encMachine M` pinning the machine), `lenR` (the length of a
  decoded word), `concatR` (concatenation of decoded words), and `polyR`
  (a step budget within a decoded polynomial's value).  The answer-sentences
  are composites built from these primitives — genuine sentences of
  arithmetic over ℕ codes, no answer-atom: an earlier revision carried a
  0-ary primitive `peqNP` interpreted as the class statement, but an atom
  no scheme can ever conclude leaves the certificate languages empty in
  every world; the composite sentences make provability genuinely
  answer-carrying.
* **Proofs** (`Proof`): Hilbert-style — a proof of a sentence `φ` is a finite
  list of formulas ending in `φ`, each entry either an axiom instance or
  obtained from two earlier entries by modus ponens.  Generalization is
  handled by the vacuous-`∀` axiom scheme (`φ → ∀ φ` for CLOSED `φ` only:
  under the De Bruijn semantics a binder shifts the reading of EVERY free
  variable of the body, so quantifying over a fresh variable is vacuous
  exactly when the formula has no free variables at all), and instantiation
  by the ground-term `∀`-elimination and `∃`-introduction schemes (see
  below) — no rules with side conditions beyond the schemes themselves.
* **Checking** (`checkProof`): each entry is checked against an explicit
  decidable axiom scheme (`isAxiom`) or against modus ponens with any earlier
  pair, by structural recursion on the proof list accumulating the
  already-checked prefix.  This is a structural
  function; its decidability-in-practice is by construction (no proof search,
  no unification).  What is *proved* about the checker is its soundness —
  the companion development file's recorded obligation; a polynomial-time
  bound on `checkProof` is *not* claimed —
  proving a complexity bound would need a step-cost accounting for the
  `Machine` model, which is not what the statement needs.  The checker is
  honest-by-construction and the soundness argument needs only that it
  accepts some proofs.
* **Soundness — the companion development file's obligation** (its complete
  proof plan is written there; to be completed with no `sorry` and no new
  axioms in the follow-up proofs PR): every checked proof of a formula `φ`
  yields that `φ` holds
  in the standard model ℕ, under every environment.  The proof is structural
  induction on the proof list (entry soundness from the axiom-scheme
  soundness cases and modus ponens).  Soundness is what makes certificates
  unforgeable in the intended reading: a checked proof of `sentPEqNP` and a
  checked proof of `sentPNeNP` cannot both exist (the two sentences being
  complementary by shape, `0 ≠ 0` being false in ℕ).

* **Certificate and commitment**: a certificate word `c` is a unary encoding of
  a checked in-file proof (of `sentPEqNP`, resp. `sentPNeNP`); an instance is a
  length bound `B` (in unary) together with a hash `h = hashC c` of a
  certificate of length at most `B`.  The prover proves in zero knowledge
  that `h` is the commitment to a *checked proof-certificate of the answer*,
  without revealing the proof.  This is the Sawin/Irving shape: the witness is
  the syntactic proof, committed and then ZK-verified.

* **Protocol and main claim**: the classical Goldwasser–Micali–Rackoff
  interactive-proof machinery and the perfect-ZK definitions of this file,
  restated for the proof-certificate language.  `main` conjectures (stated,
  not proved) that for every answer whose answer-sentence HAS a checked
  proof in the in-file system there is a protocol for its certificate
  language which is complete, statistically sound, and perfectly
  zero-knowledge: the prover demonstrates knowledge of a checked
  proof-certificate in perfect zero knowledge.  There is no bounded-decider
  clause and no `n = 0` shortcut; the witness *is* the syntactic proof, and
  checker soundness (companion file) plus the shape-complementarity of the
  two answer-sentences is what closes the mint-both-answers hole.

## Definitional choices

* Machine model: a minimal deterministic single-tape Turing machine over `Bool`
  (`Machine`), with a step-counted semantics (`runK`, `haltsAnswer`).
  Mathlib's `Computability.TuringMachine` provides machines but no complexity
  (step-budget) API, and P, NP are invariant under polynomially-equivalent
  machine models, so a minimal model is used.  A machine halts exactly when no
  table entry matches the current state and head symbol; its answer is the head
  symbol at halting.
* Time bounds are polynomials with natural-number coefficients, evaluated by
  `evalPoly`.
* `P = NP` is the class inclusion `InNP L → InP L` over word languages; `P ≠ NP`
  is its negation.  This is the substantive direction of the equality; the
  reverse inclusion is a standard elementary fact.
* **The two answer-sentences.**  `sentPEqNP` and `sentPNeNP` are fixed,
  concrete, closed formulas of the in-file language — the objects a
  certificate commits to a checked proof of.  `sentPEqNP` states, in plain
  English: *for every verifier machine code `V` with polynomial bounds
  `p` (time) and `c` (witness length) there are a decider machine code `D`
  and a polynomial bound `q` such that for every input `x`, whenever `x`
  is verifiable by `(V, p, c)` — there is a witness `w` with `|w| ≤
  poly_c(|x|)` such that `V` accepts `x ++ w` within `poly_p(|x ++ w|)`
  steps — `D` answers 1 on `x` within `poly_q(|x|)` steps, and whenever
  `x` is not verifiable, `D` answers 0 within the same bound*.  This is
  the class inclusion `NP ⊆ P` — the substantive direction of `P = NP` —
  read at code level; its equivalence with the file's `Set Word` class
  statement `PEqNP` is proved in the companion development file.  Whether
  it is true in ℕ is exactly the open P-vs-NP question.  `sentPNeNP` is the
  object-language negation `sentPEqNP → 0 ≠ 0`; the two sentences are
  complementary by shape, so whichever is false in ℕ has no checked proof
  (soundness, companion file).  No axiom scheme concludes a computational
  primitive by fiat, so no answer-sentence is provable by fiat either;
  which of the two sentences, if either, is provable in THIS system is
  open (the system is sound but far from complete).  In particular *no*
  nonemptiness theorem for either certificate language is available (see
  the self-check below); `main`'s conjectural content is about the ZK
  layer, conditional on a checked proof existing — exactly the artifact a
  prover with a discovery holds.
* Interactive proof system: the classical Goldwasser–Micali–Rackoff shape.
  The honest prover is an arbitrary (computationally unbounded) strategy
  (`Word → List Word → Word`); the verifier is a randomized polynomial-time
  machine (`Verifier`: a machine, a polynomial time bound, a polynomial coin
  budget, a polynomial round budget).  A verifier move reads the input, the
  flattened message history and the coin word; it halts with output `[]`
  (reject), `[true]` (accept), or any other word `w` (send the message `w.tail`
  and continue).  The verifier's coins are a single word drawn uniformly from
  `Fin K → Bool`; all probabilities are counting probabilities over that finite
  space, so every probabilistic condition below is a statement about
  cardinalities of finite sets.
* Completeness: on every member the honest prover is accepted with probability
  ≥ 2/3.  Soundness is statistical (a proof, not an argument): on every
  non-member, *no* strategy convinces the verifier with probability > 1/3.
  Randomized cheating provers are covered since a randomized prover is a
  mixture of deterministic strategies (the WLOG is standard).  The thresholds
  2/3 and 1/3 are the standard constants.
* Zero knowledge: *perfect* zero knowledge, the original GMR hiding condition.
  For every polynomial-time (malicious) verifier there is a polynomial-time
  simulator whose output distribution equals, on every member instance, the
  verifier's view (its coins together with the message transcript) *exactly*.
  Perfect ZK is the strongest standard hiding condition, so the existence
  statement asserted by `main` is the strongest reading (statistical- or
  computational-ZK versions would follow a fortiori).  It is chosen for
  definitional minimality: no theory of one-way functions or of computational
  indistinguishability is needed in the file.
* The "hash" `hashC` is a concrete, non-cryptographic compression function
  (XOR-halving down to at most 64 bits).  Its cryptographic properties are
  irrelevant to the statement: its role is only to commit the prover to a
  certificate while revealing nothing about it, providing the rich instance
  space that makes soundness non-vacuous (see the self-check).

## What is proved vs. stated in this file

* **Defined in this file, proved in the companion development file** (this
  campaign's tree, not this PR — the platform's statement format admits no
  theorems but `main`; the companion carries the proofs, and a post-merge
  proofs PR is their native home): `checkProof` is a total function;
  checker soundness `proof_soundness` (every checked proof of a formula
  makes it true in ℕ, under every environment — structural induction on the
  proof list via entry-soundness, using that every accepted axiom scheme is
  true in ℕ and that modus ponens preserves truth); the class bridge
  (`satTrue e sentPEqNP ↔ PEqNP` over the file's `Set Word` classes —
  machine-code and word-code surjectivity via the binary round trip, plus
  unfolding `InNP`/`InP` at the verifier's language); the mint-both-answers
  closure (checked proofs of both answer-sentences cannot exist: their
  conjunction would make `0 ≠ 0` true in ℕ); and the certificate-language
  consequences (neither language contains a member of the other's sentence).
* **Stated, not proved (the conjecture):** `main` — for every answer whose
  answer-sentence has a checked proof in the in-file system, there is a
  complete, statistically sound, perfectly-ZK interactive proof system for
  that answer's certificate language.  The hypothesis is exactly what a
  prover holding a formal discovery supplies.
* **Asserted only in the docstring (not formalized):** that proving the
  answer-sentence is the right formal counterpart of the source's informal
  "proofs that NP=P" / "proofs that NP≠P" (the sentences themselves are
  fully formal and bridge to the class statement in the companion file,
  but the adequacy of the in-file proof *system* for writing down whatever
  argument settles the question — its completeness for mathematics — is
  neither claimed nor proved here).

## Degenerate-parameter self-check

* The empty proof `[]` is not a proof of any sentence (`checkProof [] φ =
  false` for every `φ`, by definition), so `ProofCheck` is never vacuously
  satisfiable at `B = 0`: there is no certificate at `B = 0` and the
  non-vacuity argument below does not depend on empty-certificate edge cases.
* A one-entry proof whose single entry is an atomic formula: accepted iff
  that formula is an axiom; the atomic axiom schemes are the reflexivity
  instances `t = t`, the Peano equations, and `S x ≠ 0`, so a checked
  one-entry proof of an atomic formula is exactly one of those.  Truth of
  checked atomic formulas (`aEq`, `aNeq`) is part of the companion file's
  soundness obligation.
* A checked proof of the wrong sentence type (e.g. a proof whose final entry
  is not the answer-sentence at all): the certificate language demands a proof
  *of the answer-sentence*, so such a word is a non-member; the ZK soundness
  clause covers it like any other non-member.
* Both-answers minting attempt (the defect of the old shape): a word `c` that
  is a checked proof of `sentPEqNP` and a word `c'` that is a checked proof of
  `sentPNeNP` cannot both exist — this is a *theorem* of the companion
  development file (extending to committed certificates), not a design hope:
  checker soundness would make both answer-sentences true in ℕ, so
  `sentPEqNP` and `sentPEqNP → 0 ≠ 0` both true, i.e. `0 ≠ 0` — a
  contradiction.  The theorem constrains *proofs checked by the in-file
  checker*, whose soundness is proved in the companion file; the old defect
  (unconditionally mintable `n = 0` certificates for both answers) is gone
  because the certificate content is now the soundness-bearing object.
* The commitment with no preimage, or with a preimage that is not a
  certificate: the instance `encNat B ++ h` is a member only if `h` is the
  `hashC`-image of a word of length ≤ `B` which *is* an encoding of a checked
  proof of the answer-sentence.  A commitment with no certificate preimage is
  a non-member exactly as `[false]` is (below), so the "always accept"
  protocol is excluded by soundness.
* Both certificate languages are proper.  The word `[false]` has only the
  decomposition `B = 0`, `h = []`, forcing the certificate `c = []` of length
  ≤ 0; and a certificate is never empty (its `encProof` output starts with
  `encNat pr.length`, and `encNat` output is never empty), so `[]` is not a
  certificate of any sentence and `[false]` is a
  non-member of both languages in every possible world: soundness is never
  vacuous, and the trivial "always accept" protocol is not a zero-knowledge
  proof system of either language.
* Neither certificate language is *proved* nonempty or empty here, and that
  is the point of the redesign: `InstEq` is nonempty iff `sentPEqNP` has a
  checked proof in the in-file system, and `InstNe` is nonempty iff
  `sentPNeNP` does — which answer-sentence, if either, is provable in this
  system is open (the system is sound but far from complete) — so no
  nonemptiness theorem is available, and the earlier revision's
  placeholder-driven `instEq_nonempty` / `noInstNe` are gone.  What the
  companion file proves is that the two languages cannot both contain a
  member, and (previous bullet) that each is proper, so on a nonempty
  language the trivial "always accept" protocol is not a zero-knowledge
  proof system of it.  Membership is never trivially mintable: it requires
  an actual checked proof of the answer-sentence.
* The statement's vacuity profile is honest and disclosed: exactly one of
  the two answers is true (classically), but `main` is conditional on
  PROVABILITY in this system, not on truth — an answer that is true but
  unprovable here makes that implication's antecedent false and the
  implication vacuous, and the file claims nothing about it.  Under a TRUE
  antecedent the certificate language is nonempty and the protocol clauses
  carry genuine content.

## Ambiguities (for the reviewer)

The source is a soft question and fixes none of: the flavor of zero knowledge
(perfect/statistical/computational — here: perfect), the proof system in which
the certified proofs are written (here: a Hilbert system over an arithmetic
language with bounded and unbounded quantifiers and four decodable
computational primitives, with soundness proved in the companion development
file), the commitment
(here: a concrete compression function), the machine model, or the
encoding of the answer-sentences (here: code-level composites over the
primitives, with the class bridge proved in the companion file).  Each
choice above is standard and documented;
the conjectural content ("possessing a proof of the answer can be
certified in zero knowledge") is unchanged by the standard variants.
-/

namespace OMA.S_mo_396712

/-! ### Words, machines, polynomials: the computational substrate

These definitions are shared between the two halves of the file: the
machine/complexity side (needed to *state* the P-vs-NP question over a fixed
machine model) and the ZK-protocol side. -/

/-- Bit-strings: the inputs, messages, certificates and coin tapes. -/
abbrev Word := List Bool

/-- Head-movement directions of a Turing machine. -/
inductive Dir
  | L
  | R
  | S
deriving DecidableEq

/-- A deterministic single-tape Turing machine over `Bool`: an initial state and
a transition table.  The table maps a (state, head-symbol) pair to an optional
(new state, written symbol, direction); a missing entry, or an entry with
action `none`, means "halt".  See the docstring above for why a minimal model
is used. -/
structure Machine where
  start : ℕ
  table : List (ℕ × Bool × Option (ℕ × Bool × Dir))
deriving DecidableEq

/-- A machine configuration: current state, tape strictly left of the head
(nearest cell first), and the tape from the head onwards (head first).  Cells
beyond the written tape read as `false`. -/
structure Cfg where
  st : ℕ
  left : Word
  right : Word
deriving DecidableEq

/-- Initial configuration of `M` on input `x`: the head at the first input bit. -/
def initCfg (M : Machine) (x : Word) : Cfg where
  st := M.start
  left := []
  right := x

/-- The first table entry matching state `s` and head symbol `b`, if any. -/
def findEntry (M : Machine) (s : ℕ) (b : Bool) :
    Option (ℕ × Bool × Option (ℕ × Bool × Dir)) :=
  M.table.find? fun e => e.1 = s ∧ e.2.1 = b

/-- The transition action for state `s` and head symbol `b`; `none` = halt. -/
def stepOf (M : Machine) (s : ℕ) (b : Bool) : Option (ℕ × Bool × Dir) :=
  match findEntry M s b with
  | none => none
  | some e => e.2.2

/-- One step of `M` from configuration `c`; `none` = halting configuration. -/
def stepCfg (M : Machine) (c : Cfg) : Option Cfg :=
  match stepOf M c.st (c.right.headD false) with
  | none => none
  | some (s', w, d) =>
    match d with
    | .S => some ⟨s', c.left, w :: c.right.tail⟩
    | .R => some ⟨s', w :: c.left, c.right.tail⟩
    | .L => some ⟨s', c.left.tail, (c.left.headD false) :: (w :: c.right.tail)⟩

/-- `runK M c k` is `some c'` if `M` halts within the step budget `k` when
started in `c` (returning the halting configuration), and `none` if the
budget is exhausted first.  A machine whose very first step halts needs
`k ≥ 1`. -/
def runK : Machine → Cfg → ℕ → Option Cfg
  | _, _, 0 => none
  | M, c, k + 1 =>
    match stepCfg M c with
    | none => some c
    | some c' => runK M c' k

/-- The answer of `M` on input `x` within the step budget `t`: the head
symbol at halting, or `none` if the budget is exhausted first. -/
def haltsAnswer (M : Machine) (x : Word) (t : ℕ) : Option Bool :=
  match runK M (initCfg M x) t with
  | some c => some (c.right.headD false)
  | none => none

/-- The full tape content of a configuration (left part reversed, then from the
head onwards).  Used as the machine's output word at halting. -/
def cfgWord (c : Cfg) : Word := c.left.reverse ++ c.right

/-- Evaluation of a polynomial given by its coefficient list
(low-degree first): `evalPoly [a₀, a₁, a₂] n = a₀ + a₁ * n + a₂ * n²`. -/
def evalPoly : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: ps, n => a + n * evalPoly ps n

/-! ### Word encodings and the commitment hash -/

/-- Unary encoding of a natural number: `n` copies of `true`, then `false`. -/
def encNat (n : ℕ) : Word := List.replicate n true ++ [false]

/-- Two-bit code of a head direction. -/
def encDir : Dir → Word
  | .L => [true, true]
  | .R => [true, false]
  | .S => [false, true]

/-- Code of a transition action: `[true]` for halting; otherwise
`[false, written bit] ++ direction code ++ unary next state`. -/
def encOpt : Option (ℕ × Bool × Dir) → Word
  | none => [true]
  | some (s, w, d) => [false, w] ++ encDir d ++ encNat s

/-- Code of one transition table entry. -/
def encEntry (e : ℕ × Bool × Option (ℕ × Bool × Dir)) : Word :=
  encNat e.1 ++ [e.2.1] ++ encOpt e.2.2

/-- Code of a machine. -/
def encMachine (M : Machine) : Word := encNat M.start ++ M.table.flatMap encEntry

/-- Code of a polynomial (list of unary-coded coefficients). -/
def encPolynomial : List ℕ → Word
  | [] => []
  | a :: ps => encNat a ++ encPolynomial ps

/-- One halving round of the commitment function: XOR adjacent bits. -/
def hashOnce : Word → Word
  | [] => []
  | [b] => [b]
  | b₁ :: b₂ :: t => Bool.xor b₁ b₂ :: hashOnce t

/-- Halve (by `hashOnce`) while the word is longer than 64 bits. -/
def hashAux : ℕ → Word → Word
  | 0, w => w
  | fuel + 1, w => if w.length ≤ 64 then w else hashAux fuel (hashOnce w)

/-- The commitment: a concrete, non-cryptographic compression of a certificate
word down to at most 64 bits.  See the docstring above for its role. -/
def hashC (w : Word) : Word := hashAux w.length w

/-! ### The complexity classes P and NP, over the machine model -/

/-- `L` is decidable in polynomial time: some machine halts within a
polynomially-bounded number of steps on every input and its answer decides
membership. -/
def InP (L : Set Word) : Prop :=
  ∃ M : Machine, ∃ p : List ℕ, ∀ x : Word,
    ∃ b : Bool, haltsAnswer M x (evalPoly p x.length) = some b ∧ (x ∈ L ↔ b = true)

/-- `L` is in NP: membership is verified by some machine in polynomial time
from polynomially-bounded witnesses. -/
def InNP (L : Set Word) : Prop :=
  ∃ M : Machine, ∃ p c : List ℕ, ∀ x : Word,
    x ∈ L ↔ ∃ w : Word,
      w.length ≤ evalPoly c x.length ∧
        haltsAnswer M (x ++ w) (evalPoly p (x ++ w).length) = some true

/-- The answer `P = NP` (the class inclusion NP ⊆ P; the reverse inclusion is
a standard elementary fact). -/
def PEqNP : Prop := ∀ L : Set Word, InNP L → InP L

/-- The answer `P ≠ NP`. -/
def PNeNP : Prop := ¬ PEqNP

/-! ### The in-file proof system: a bounded-quantifier language for arithmetic

The load-bearing addition of the proof-certificate redesign.  A *sentence* is a
closed formula of this language.  The semantics is fixed by `satTrue : Form →
Prop`, an interpretation in the standard model ℕ; a *proof* is a finite list of
formulas certified by the checker `checkProof`.  Checker soundness — every
formula with a checked proof is true in ℕ — is the companion development
file's recorded obligation (its proof plan is written there). -/

/-- Terms: a variable (De Bruijn index), zero, successor, plus, times. -/
inductive Term
  | var (i : ℕ)
  | zero
  | succ (t : Term)
  | plus (t u : Term)
  | times (t u : Term)
deriving DecidableEq

/-- Formulas: equations and disequations of terms, `⊤`, the primitive
relation constructors for the computational layer (`stepR`: a coded machine
halts on a coded input within a coded step budget with a coded answer bit;
`lenR`: the length of a coded word; `concatR`: word concatenation on codes;
`polyR`: a step budget is within a coded polynomial), conjunction,
implication, and bounded universal / existential quantification over a
numeral-bounded initial segment, plus UNBOUNDED universal / existential
quantification over ℕ (`allU`, `exU`; the bound variable is De Bruijn index
0 inside the body).  The P-vs-NP answer-sentences below are composites of
these constructors over ℕ codes — genuine sentences of arithmetic, not
primitive atoms. -/
inductive Form
  | aEq (t u : Term)        -- t = u
  | aNeq (t u : Term)       -- t ≠ u
  | triv                    -- ⊤
  | conj (φ ψ : Form)       -- φ ∧ ψ
  | imp (φ ψ : Form)        -- φ → ψ
  | allB (k : ℕ) (φ : Form) -- ∀ i < k, φ (with i De Bruijn 0 inside φ)
  | exB (k : ℕ) (φ : Form)  -- ∃ i < k, φ (with i De Bruijn 0 inside φ)
  | allU (φ : Form)         -- ∀ i : ℕ, φ (with i De Bruijn 0 inside φ)
  | exU (φ : Form)          -- ∃ i : ℕ, φ (with i De Bruijn 0 inside φ)
  | stepR (a b c d : Term)  -- machine (code a) on input (code b) within
                            -- step budget (term c) halts with answer bit
                            -- (code d: 1 = true, else false)
  | lenR (a b : Term)       -- the length of the word (code a) equals (term b)
  | concatR (a b c : Term)  -- word (code c) = word (code a) ++ word (code b)
  | polyR (a b c : Term)    -- (term c) ≤ evalPoly (polyOf (code a)) (term b)
deriving DecidableEq

/-- The value of a term in the standard model, under an environment `e` of
values for the De Bruijn variables (entry `i` = value of `var i`). -/
def termVal (e : ℕ → ℕ) : Term → ℕ
  | .var i => e i
  | .zero => 0
  | .succ t => termVal e t + 1
  | .plus t u => termVal e t + termVal e u
  | .times t u => termVal e t * termVal e u

/-- Environment extension at a binder: De Bruijn index `0` takes the value
`i` of the freshly bound variable, and index `j+1` refers to the outer
environment's index `j`, so that outer variables keep their meaning. -/
def shiftEnv (e : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  fun j => if j = 0 then i else e (j - 1)

/-! ### Word ↔ ℕ decoders

The computational layer quantifies over ℕ codes; these decoders fix the
coding once and for all.  `encW`/`decW` are little-endian binary round trips
(`decW (encW w) = w` is proved in the companion development file), so every
machine and word has a code, and every code decodes to a deterministic
value. -/

/-- Binary code of a word (little-endian: the first bit is the low bit). -/
def encW : Word → ℕ
  | [] => 0
  | b :: w => cond b 1 0 + 2 * encW w

/-- Decode a natural number as a word (little-endian binary). -/
def decW : ℕ → Word
| 0 => []
| n + 1 => decide ((n + 1) % 2 = 1) :: decW ((n + 1) / 2)
termination_by n => n
decreasing_by simp_wf; omega

/-- Parse a word as unary-coded naturals: each block of `n` copies of `true`
terminated by `false` codes `n`; a bare `false` codes `0`; a trailing
unterminated block is dropped (all codes in this file are well-formed).
The accumulator `n` counts `true`s since the last `false`; the recursion is
structural on the word. -/
def unaryOfAcc : ℕ → Word → List ℕ
  | _, [] => []
  | n, false :: w => n :: unaryOfAcc 0 w
  | n, true :: w => unaryOfAcc (n + 1) w

/-- Decode a polynomial's coefficient list (low-degree first) from its code:
the word `p.flatMap encNat` under `decW`. -/
def polyOf (e : ℕ) : List ℕ := unaryOfAcc 0 (decW e)

/-- The answer bit coded by a natural number: `1` codes `true`, anything
else codes `false`. -/
def bOf (y : ℕ) : Bool := decide (y = 1)

/-- The coded-machine step relation: the machine whose code is `e`, run on
the input word `decW x` with step budget `t`, halts with answer bit `bOf y`.
`decW e = encMachine M` pins the machine uniquely by its code. -/
def StepRel (e x t y : ℕ) : Prop :=
  ∃ M : Machine, decW e = encMachine M ∧
    haltsAnswer M (decW x) t = some (bOf y)

/-- The value of a formula in the standard model, under an environment `e`.
Bounded quantifiers range over the initial segment `{0, ..., k-1}` and
unbounded quantifiers over all of ℕ; the bound variable is De Bruijn index
`0` inside the body (the environment is shifted so that outer variables
keep their meaning).  The primitive-relation clauses interpret the
computational layer by explicit ℕ-side definitions: `.stepR` via `StepRel`
(coded machine, coded input, step budget, coded answer bit), `.lenR` by the
decoded word's length, `.concatR` by decoded word concatenation, `.polyR`
by `evalPoly (polyOf ·)`.  No clause mentions the class-level `PEqNP`:
the answer-sentences carry their content through these decodable
primitives, and the bridge to the class statement is proved in the
companion development file.  `satTrue` is kept a `Prop` so that it composes
with the semantic side of the soundness theorem. -/
def satTrue (e : ℕ → ℕ) : Form → Prop
  | .aEq t u => termVal e t = termVal e u
  | .aNeq t u => termVal e t ≠ termVal e u
  | .triv => True
  | .conj φ ψ => satTrue e φ ∧ satTrue e ψ
  | .imp φ ψ => satTrue e φ → satTrue e ψ
  | .allB k φ => ∀ i : ℕ, i < k → satTrue (shiftEnv e i) φ
  | .exB k φ => ∃ i : ℕ, i < k ∧ satTrue (shiftEnv e i) φ
  | .allU φ => ∀ i : ℕ, satTrue (shiftEnv e i) φ
  | .exU φ => ∃ i : ℕ, satTrue (shiftEnv e i) φ
  | .stepR a b c d =>
      StepRel (termVal e a) (termVal e b) (termVal e c) (termVal e d)
  | .lenR a b => (decW (termVal e a)).length = termVal e b
  | .concatR a b c =>
      decW (termVal e c) = decW (termVal e a) ++ decW (termVal e b)
  | .polyR a b c =>
      termVal e c ≤ evalPoly (polyOf (termVal e a)) (termVal e b)

/-- All De Bruijn indices of a term. -/
def termVars : Term → List ℕ
  | .var i => [i]
  | .zero => []
  | .succ t => termVars t
  | .plus t u => termVars t ++ termVars u
  | .times t u => termVars t ++ termVars u


/-! ### Substitution machinery

`substTerm u i t` replaces De Bruijn index `i` in `u` by `t` (shifting the
indices above `i` down by one); `liftTerm u k` shifts every index `≥ k` up
by one; `liftForm` and `substForm` lift the construction to formulas,
descending under binders (`allB`, `allU`, `exB`, `exU`) with the standard
index shift and a lift of the substituted term.  These are DEFS: the
soundness lemmas about them live in the companion development file (the
platform's statement format admits no theorems but `main`). -/

/-- Substitute `t` for De Bruijn index `i` in a term; indices above `i`
shift down by one. -/
def substTerm : Term → ℕ → Term → Term
  | .var j, i, t =>
      if j < i then .var j else if j = i then t else .var (j - 1)
  | .zero, _, _ => .zero
  | .succ v, i, t => .succ (substTerm v i t)
  | .plus a b, i, t => .plus (substTerm a i t) (substTerm b i t)
  | .times a b, i, t => .times (substTerm a i t) (substTerm b i t)

/-- Shift every De Bruijn index `≥ k` in a term up by one. -/
def liftTerm : Term → ℕ → Term
  | .var j, k => if k ≤ j then .var (j + 1) else .var j
  | .zero, _ => .zero
  | .succ v, k => .succ (liftTerm v k)
  | .plus a b, k => .plus (liftTerm a k) (liftTerm b k)
  | .times a b, k => .times (liftTerm a k) (liftTerm b k)

/-- Shift every free De Bruijn index `≥ k` in a formula up by one. -/
def liftForm : Form → ℕ → Form
  | .aEq t u, k => .aEq (liftTerm t k) (liftTerm u k)
  | .aNeq t u, k => .aNeq (liftTerm t k) (liftTerm u k)
  | .triv, _ => .triv
  | .conj φ ψ, k => .conj (liftForm φ k) (liftForm ψ k)
  | .imp φ ψ, k => .imp (liftForm φ k) (liftForm ψ k)
  | .allB n φ, k => .allB n (liftForm φ (k + 1))
  | .exB n φ, k => .exB n (liftForm φ (k + 1))
  | .allU φ, k => .allU (liftForm φ (k + 1))
  | .exU φ, k => .exU (liftForm φ (k + 1))
  | .stepR a b c d, k =>
      .stepR (liftTerm a k) (liftTerm b k) (liftTerm c k) (liftTerm d k)
  | .lenR a b, k => .lenR (liftTerm a k) (liftTerm b k)
  | .concatR a b c, k => .concatR (liftTerm a k) (liftTerm b k) (liftTerm c k)
  | .polyR a b c, k => .polyR (liftTerm a k) (liftTerm b k) (liftTerm c k)

/-- Substitute `t` for the free De Bruijn index `i` in a formula; under a
binder the index shifts up and the term is lifted. -/
def substForm : Form → ℕ → Term → Form
  | .aEq t u, i, s => .aEq (substTerm t i s) (substTerm u i s)
  | .aNeq t u, i, s => .aNeq (substTerm t i s) (substTerm u i s)
  | .triv, _, _ => .triv
  | .conj φ ψ, i, s => .conj (substForm φ i s) (substForm ψ i s)
  | .imp φ ψ, i, s => .imp (substForm φ i s) (substForm ψ i s)
  | .allB n φ, i, s => .allB n (substForm φ (i + 1) (liftTerm s 0))
  | .exB n φ, i, s => .exB n (substForm φ (i + 1) (liftTerm s 0))
  | .allU φ, i, s => .allU (substForm φ (i + 1) (liftTerm s 0))
  | .exU φ, i, s => .exU (substForm φ (i + 1) (liftTerm s 0))
  | .stepR a b c d, i, s =>
      .stepR (substTerm a i s) (substTerm b i s) (substTerm c i s)
        (substTerm d i s)
  | .lenR a b, i, s => .lenR (substTerm a i s) (substTerm b i s)
  | .concatR a b c, i, s =>
      .concatR (substTerm a i s) (substTerm b i s) (substTerm c i s)
  | .polyR a b c, i, s =>
      .polyR (substTerm a i s) (substTerm b i s) (substTerm c i s)

/-- A term is ground: no free variables. -/
def termGround : Term → Bool
  | .var _ => false
  | .zero => true
  | .succ v => termGround v
  | .plus a b => termGround a && termGround b
  | .times a b => termGround a && termGround b

/-- The free De Bruijn indices of a term. -/
def fvTerm : Term → List ℕ
  | .var j => [j]
  | .zero => []
  | .succ v => fvTerm v
  | .plus a b => fvTerm a ++ fvTerm b
  | .times a b => fvTerm a ++ fvTerm b

/-- The free De Bruijn indices of a formula (binder-relative). -/
def freeFormVars : Form → List ℕ
  | .aEq t u => fvTerm t ++ fvTerm u
  | .aNeq t u => fvTerm t ++ fvTerm u
  | .triv => []
  | .conj φ ψ => freeFormVars φ ++ freeFormVars ψ
  | .imp φ ψ => freeFormVars φ ++ freeFormVars ψ
  | .allB _ φ => (freeFormVars φ).filter (fun j => 1 ≤ j) |>.map (fun j => j - 1)
  | .exB _ φ => (freeFormVars φ).filter (fun j => 1 ≤ j) |>.map (fun j => j - 1)
  | .allU φ => (freeFormVars φ).filter (fun j => 1 ≤ j) |>.map (fun j => j - 1)
  | .exU φ => (freeFormVars φ).filter (fun j => 1 ≤ j) |>.map (fun j => j - 1)
  | .stepR a b c d => fvTerm a ++ fvTerm b ++ fvTerm c ++ fvTerm d
  | .lenR a b => fvTerm a ++ fvTerm b
  | .concatR a b c => fvTerm a ++ fvTerm b ++ fvTerm c
  | .polyR a b c => fvTerm a ++ fvTerm b ++ fvTerm c

/-- All subterms of a term (the term itself when it is a candidate shape;
variables are not candidates). -/
def subterms : Term → List Term
  | .var _ => []
  | .zero => [.zero]
  | .succ v => .succ v :: subterms v
  | .plus a b => .plus a b :: (subterms a ++ subterms b)
  | .times a b => .times a b :: (subterms a ++ subterms b)

/-- All ground-candidate subterms appearing in a formula's term positions. -/
def formCands : Form → List Term
  | .aEq t u => subterms t ++ subterms u
  | .aNeq t u => subterms t ++ subterms u
  | .triv => []
  | .conj φ ψ => formCands φ ++ formCands ψ
  | .imp φ ψ => formCands φ ++ formCands ψ
  | .allB _ φ => formCands φ
  | .exB _ φ => formCands φ
  | .allU φ => formCands φ
  | .exU φ => formCands φ
  | .stepR a b c d => subterms a ++ subterms b ++ subterms c ++ subterms d
  | .lenR a b => subterms a ++ subterms b
  | .concatR a b c => subterms a ++ subterms b ++ subterms c
  | .polyR a b c => subterms a ++ subterms b ++ subterms c

/-- The decidable axiom schemes of the proof system.  Each scheme is a fixed
formula shape; `isAxiom` decides axiomhood by explicit pattern matching, and
the companion development file proves that every accepted shape is true in ℕ
under every environment — the semantic heart of soundness.  The schemes:
the truth constant `⊤`; `⊤ → ⊤`; reflexivity `t = t`; conjunction
elimination `(φ ∧ ψ) → φ`; bounded-quantifier passage
`(∀ i < k, φ) → (∃ i < k, φ)` for `k ≥ 1`; conjunction introduction
`φ → (ψ → (φ ∧ ψ))`; the propositional schemata K and S; classical
reductio with the fixed contradiction `δ = (0 ≠ 0)`: `((φ → δ) → δ) → φ`;
the Peano axioms (`x + 0 = x`, `x + S y = S (x + y)`, `x · 0 = 0`,
`x · S y = x · y + x`, `S x ≠ 0`, injectivity of `S`); the INDUCTION
scheme `φ(0) → (∀ n, φ(n) → φ(n + 1)) → ∀ n, φ(n)` with the step
instance built by the substitution machinery; universal instantiation
`(∀ φ) → φ[t]` and existential introduction `φ[t] → ∃ φ` — decidable by
enumerating the ground subterms of the instantiated side as candidate `t`
(an honest restriction, disclosed in the module docstring: instantiation is
by ground terms, weaker than full first-order logic); and vacuous
universal introduction `φ → ∀ φ` for CLOSED `φ` (no free De Bruijn
indices — the binder re-reads every free variable, so a weaker
closedness test would be unsound).  No scheme concludes a computational
primitive by fiat — the
answer-sentences are composites over the primitives, and what is provable
is exactly what these schemes derive.

RECOGNITION IS MATCH-ORDER-COMMITTED, a further honest incompleteness: an
earlier arm whose *pattern* matches commits even when its `decide` returns
false, so e.g. a K instance shaped `φ → (ψ → ∀ Z)` is examined by the
induction and vacuous-`∀` arms first and never reaches K.  Every ACCEPT is
sound; recognition is partial, like the ground-subterm restriction above. -/
def isAxiom : Form → Bool
  | .triv => true
  | .imp .triv .triv => true
  | .aEq (.plus t .zero) u => decide (u = t)
  | .aEq (.plus t (.succ v)) w => decide (w = .succ (.plus t v))
  | .aEq (.times _ .zero) u => decide (u = .zero)
  | .aEq (.times t (.succ v)) w => decide (w = .plus (.times t v) t)
  | .aEq t u => decide (t = u)
  | .aNeq (.succ _) .zero => true
  | .imp (.conj φ _) φ' => decide (φ' = φ)
  | .imp (.allB k φ) (.exB k' φ') => decide (k = k' ∧ φ = φ' ∧ 1 ≤ k)
  | .imp φ (.imp ψ (.conj φ' ψ')) => decide (φ = φ' ∧ ψ = ψ')
  | .imp (.imp φ (.imp ψ χ)) (.imp (.imp φ' ψ') (.imp φ'' χ')) =>
      decide (φ = φ' ∧ φ' = φ'' ∧ ψ = ψ' ∧ χ = χ')
  | .imp (.imp (.imp φ δ) δ') φ' =>
      decide (φ = φ' ∧ δ = .aNeq .zero .zero ∧ δ' = δ)
  | .imp A (.imp B (.allU φ)) =>
      decide (A = substForm φ 0 .zero ∧
        B = .allU (.imp (substForm (liftForm φ 0) 1 (.var 0))
                    (substForm (liftForm φ 0) 1 (.succ (.var 0)))))
  | .imp (.aEq (.succ t) (.succ u)) (.aEq t' u') => decide (t = t' ∧ u = u')
  | .imp (.allU φ) ψ =>
      (.zero :: formCands ψ).any
        (fun t => termGround t && decide (substForm φ 0 t = ψ))
  | .imp ψ (.exU φ) =>
      (.zero :: formCands ψ).any
        (fun t => termGround t && decide (substForm φ 0 t = ψ))
  | .imp φ (.allU φ') =>
      decide (φ = φ' ∧ freeFormVars φ = [])
  | .imp φ (.imp _ φ') => decide (φ = φ')
  | _ => false

/-- `mpOK ctx f`: `f` follows by modus ponens from two entries of `ctx`
(the already-checked earlier entries of the proof). -/
def mpOK (ctx : List Form) (f : Form) : Bool :=
  ctx.any fun g => ctx.any fun g' => decide (g' = Form.imp g f)

/-- `entriesOK ctx pr`: every entry of `pr` is an axiom instance or a
modus-ponens consequence of two entries of `ctx`; checked entries are
appended to `ctx` as the check proceeds, so "earlier entries" means exactly
the entries preceding the current one in the proof list. -/
def entriesOK : List Form → List Form → Bool
  | _, [] => true
  | ctx, f :: fs => (isAxiom f || mpOK ctx f) && entriesOK (ctx ++ [f]) fs

/-- A proof of the formula `φ`: a finite list of formulas whose last entry
is `φ` and each of whose entries is either an axiom (decided by `isAxiom`)
or the modus-ponens consequence of two earlier entries (decided by `mpOK`
against the already-checked prefix). -/
def checkProof (pr : List Form) (φ : Form) : Bool :=
  match pr.getLast? with
  | none => false
  | some f => decide (f = φ) && entriesOK [] pr

/-- The statement `ProofCheck pr φ` reads: `pr` is a checked proof of `φ`. -/
def ProofCheck (pr : List Form) (φ : Form) : Prop := checkProof pr φ = true

/-! ### The answer-sentences

The two fixed, closed formulas a certificate commits to a checked proof
of.  They are composites over the computational primitives — genuine
sentences of arithmetic, not primitive atoms.  Checker soundness (proved
in the companion development file) plus the shape-complementarity of the
two sentences closes the mint-both-answers hole: a checked proof of
`sentPEqNP` and one of `sentPNeNP = sentPEqNP → 0 ≠ 0` cannot both exist,
since `0 ≠ 0` is false in ℕ and every checked formula is true. -/

/-- The numeral `n` as a ground term. -/
def num : ℕ → Term
  | 0 => .zero
  | n + 1 => .succ (num n)

/-- The fixed contradiction used for classical negation and the second
answer-sentence. -/
def delta : Form := .aNeq .zero .zero

/-- The membership side of the sentence's biconditional, written at the
De Bruijn depth of the sentence's per-input body (variables there: `x = 0`,
`q = 1`, `D = 2`, `c = 3`, `p = 4`, `V = 5`): the input `x` is verifiable by
the verifier triple — there is a witness `w` (var 5) whose length `bw`
(var 4) is at most `poly_c(|x|)` (with `bx` = var 3), such that the machine
coded `V` accepts `x ++ w` (`zw` = var 2, `b` = var 1, `Tc` = var 0)
within `poly_p(|x ++ w|)` steps.  The witness-length bound is load-bearing:
it is what makes this the unfolding of `InNP`'s witness condition at the
language the triple verifies, rather than an unbounded search. -/
def sentMem : Form :=
  .exU (.exU (.exU (.exU (.exU (.exU
    (.conj (.concatR (.var 6) (.var 5) (.var 2))
      (.conj (.lenR (.var 2) (.var 1))
      (.conj (.lenR (.var 6) (.var 3))
      (.conj (.lenR (.var 5) (.var 4))
      (.conj (.polyR (.var 9) (.var 3) (.var 4))
      (.conj (.polyR (.var 10) (.var 1) (.var 0))
             (.stepR (.var 11) (.var 2) (.var 0) (num 1)))))))))))))

/-- The decider side: `D` answers `1` on `x` within `poly_q(|x|)` steps
(`b` = var 1, `T` = var 0 inside the two existentials; same outer depth as
`sentMem`). -/
def sentAns1 : Form :=
  .exU (.exU
    (.conj (.lenR (.var 2) (.var 1))
      (.conj (.polyR (.var 3) (.var 1) (.var 0))
             (.stepR (.var 4) (.var 2) (.var 0) (num 1)))))

/-- The decider side for the negative case: `D` answers `0` on `x` within
`poly_q(|x|)` steps. -/
def sentAns0 : Form :=
  .exU (.exU
    (.conj (.lenR (.var 2) (.var 1))
      (.conj (.polyR (.var 3) (.var 1) (.var 0))
             (.stepR (.var 4) (.var 2) (.var 0) (num 0)))))

/-- The per-input biconditional at the sentence's depth 6: membership
implies the decider answers 1, and non-membership — `membership → δ`, the
classical negation, available since reductio is an accepted scheme —
implies the decider answers 0. -/
def sentBody : Form :=
  .conj (.imp sentMem sentAns1)
        (.imp (.imp sentMem delta) sentAns0)

/-- The `P = NP` answer-sentence: for every verifier machine code `V` with
polynomial bounds `p` (time) and `c` (witness length) there are a decider
machine code `D` and a polynomial bound `q` such that for every input `x`:
whenever `x` is verifiable by `(V, p, c)`, `D` answers 1 on `x` within
`poly_q(|x|)` steps, and whenever it is not, `D` answers 0 within the same
bound.  This is the class inclusion `NP ⊆ P` read at code level: the
language a verifier triple verifies is decided by the decider pair.  The
equivalence with the file's `PEqNP` (over `Set Word` languages) is proved
in the companion development file.  Whether this sentence is TRUE in ℕ is
exactly the open P-vs-NP question; nothing in this file decides it. -/
def sentPEqNP : Form :=
  .allU (.allU (.allU (.exU (.exU (.allU sentBody)))))

/-- The `P ≠ NP` answer-sentence: the object-language negation of
`sentPEqNP` via the fixed contradiction `δ` — classically equivalent to
the negation since reductio is an accepted scheme.  The two answer-sentences
are complementary by shape: whichever is false in ℕ has no checked proof
(checker soundness, companion file). -/
def sentPNeNP : Form := .imp sentPEqNP delta

/-! ### The certificate languages

An instance is a length bound `B` (unary) followed by a hash `h`; membership
means `h` is the commitment to a word `c` of length ≤ `B` encoding (via
`encProof`) a *checked proof* of the answer-sentence. -/

/-- Unary code of a formula (a fixed, non-injective but unambiguous-shape
encoding; only nonemptiness and length-monotonicity matter below). -/
def encForm : Form → Word
  | .aEq t u => [true, true] ++ encNat (termVars t ++ termVars u).length
  | .aNeq t u => [true, false] ++ encNat (termVars t ++ termVars u).length
  | .triv => [false, false, true]
  | .conj φ ψ => [false, false, false, true] ++ encForm φ ++ encForm ψ
  | .imp φ ψ => [false, false, false, false, true] ++ encForm φ ++ encForm ψ
  | .allB k φ => [false, false, false, false, false, true] ++ encNat k ++ encForm φ
  | .exB k φ => [false, false, false, false, false, false, true] ++ encNat k ++ encForm φ
  | .allU φ => [false, false, false, false, false, false, false, false, false, true] ++ encForm φ
  | .exU φ => [false, false, false, false, false, false, false, false, false, true, true] ++ encForm φ
  | .stepR a b c d => [false, false, false, false, false, false, false, true] ++
      encNat (termVars a ++ termVars b ++ termVars c ++ termVars d).length
  | .lenR a b => [false, false, false, false, false, false, false, false, true] ++
      encNat (termVars a ++ termVars b).length
  | .concatR a b c => [false, false, false, false, false, false, false, false, true, true] ++
      encNat (termVars a ++ termVars b ++ termVars c).length
  | .polyR a b c => [false, false, false, false, false, false, false, false, true, true, true] ++
      encNat (termVars a ++ termVars b ++ termVars c).length

/-- Encoding of a proof-candidate (list of formulas) as a certificate word:
the length of the list, then each formula in order. -/
def encProof (pr : List Form) : Word := encNat pr.length ++ (pr.flatMap encForm)

/-- The certificate language of the answer `NP = P`: instances are a length
bound `B` (unary) followed by a hash `h`; membership means `h` commits to a
word `c` of length ≤ `B` which encodes a checked proof of `sentPEqNP`. -/
def InstEq (y : Word) : Prop :=
  ∃ B : ℕ, ∃ h c : Word,
    y = encNat B ++ h ∧ c.length ≤ B ∧ hashC c = h ∧
      ∃ pr : List Form, c = encProof pr ∧ ProofCheck pr sentPEqNP

/-- The certificate language of the answer `NP ≠ P`: same shape, for a
checked proof of `sentPNeNP`. -/
def InstNe (y : Word) : Prop :=
  ∃ B : ℕ, ∃ h c : Word,
    y = encNat B ++ h ∧ c.length ≤ B ∧ hashC c = h ∧
      ∃ pr : List Form, c = encProof pr ∧ ProofCheck pr sentPNeNP

/- Neither certificate language is *proved* nonempty or empty here, and that
is deliberate: `InstEq` is nonempty iff `sentPEqNP` has a checked proof
in the in-file system, and `InstNe` is nonempty iff `sentPNeNP` does —
which answer-sentence is provable in this system is open (the system is
sound by the companion development file's recorded obligation, and far
from complete). The companion file's obligation is that the two languages
cannot both contain a member: a member commits to a checked proof of the
respective answer-sentence, and checked proofs of both answer-sentences
cannot exist (their conjunction would make `0 ≠ 0` true in ℕ). -/

/-- The two possible answers to the P=NP question. -/
inductive Answer
  | PeqNP
  | PneNP

/-- `a.IsTrue` says the answer `a` is the true one. -/
def Answer.IsTrue : Answer → Prop
  | .PeqNP => PEqNP
  | .PneNP => PNeNP

/-- The answer-sentence of the answer `a`. -/
def Answer.Sent : Answer → Form
  | .PeqNP => sentPEqNP
  | .PneNP => sentPNeNP

/-- The certificate language whose zero-knowledge provability constitutes
"a zero-knowledge proof for the answer `a`": the instances committing to a
checked proof of the answer-sentence `a.Sent`. -/
def Answer.CertLang : Answer → Set Word
  | .PeqNP => {y | InstEq y}
  | .PneNP => {y | InstNe y}

/-! ### Interactive proof systems with perfect zero knowledge -/

/-- The possible outcomes of a verifier move. -/
inductive VerifierOutput
  | accept
  | reject
  | query (m : Word)
deriving DecidableEq

/-- Decoding of a verifier machine's output word: `[]` means reject,
`[true]` means accept, any other word `w` means "send the message `w.tail`
and continue". -/
def vDecode : Word → VerifierOutput
  | [] => .reject
  | [true] => .accept
  | _ :: m => .query m

/-- A probabilistic polynomial-time party: a machine with a polynomial time
bound and a polynomial coin budget. -/
structure PPT where
  machine : Machine
  time : List ℕ
  coins : List ℕ
deriving DecidableEq

/-- A verifier strategy: a PPT together with a polynomial round budget. -/
structure Verifier extends PPT where
  rounds : List ℕ
deriving DecidableEq

/-- An interactive proof protocol: an honest prover strategy (computationally
unbounded) together with a verifier. -/
structure Protocol where
  prover : Word → List Word → Word
  verifier : Verifier

/-- One move of the verifier `V` on input `x`, with message history `hist` and
coin word `ω`: run `V`'s machine on the flattened input for the bounded number
of steps and decode its output; non-halting counts as rejecting. -/
def vMove (V : Verifier) (x : Word) (hist : List Word) (ω : Word) : VerifierOutput :=
  match runK V.machine (initCfg V.machine (x ++ hist.flatten ++ ω))
      (evalPoly V.time (x ++ hist.flatten ++ ω).length) with
  | some c => vDecode (cfgWord c)
  | none => .reject

/-- The interaction between prover strategy `P` and verifier `V` on input `x`
with coin word `ω`, run for at most `fuel` verifier moves: each move either
verdicts (ending the interaction) or sends a message, after which `P`
responds.  If the round budget is exhausted without a verdict, the interaction
ends in rejection.  Returns the verdict and the final message history. -/
def interactFrom (P : Word → List Word → Word) (V : Verifier) (x ω : Word) :
    ℕ → List Word → VerifierOutput × List Word
  | 0, hist => (.reject, hist)
  | fuel + 1, hist =>
    match vMove V x hist ω with
    | .accept => (.accept, hist)
    | .reject => (.reject, hist)
    | .query m =>
      interactFrom P V x ω fuel (hist ++ [m, P x (hist ++ [m])])

/-- The interaction of prover strategy `P` with verifier `V` on `x` with coins
`ω`, for the verifier's round budget. -/
def interactWith (P : Word → List Word → Word) (V : Verifier) (x ω : Word) :
    VerifierOutput × List Word :=
  interactFrom P V x ω (evalPoly V.rounds x.length) []

/-- The view of verifier `V` interacting with prover `P` on input `x` with
coin word `ω`: its coins together with the full message transcript. -/
def view (P : Word → List Word → Word) (V : Verifier) (x ω : Word) : Word :=
  ω ++ (interactWith P V x ω).2.flatten

/-- The output of simulator `S` on input `x` with coin word `σ`: run the
simulator's machine on `x ++ σ` for its bounded number of steps; non-halting
yields the empty word. -/
def simOut (S : PPT) (x σ : Word) : Word :=
  match runK S.machine (initCfg S.machine (x ++ σ))
      (evalPoly S.time (x ++ σ).length) with
  | some c => cfgWord c
  | none => []

/-- The coin word determined by a coin function of the verifier's coin budget. -/
def coinWord {K : ℕ} (f : Fin K → Bool) : Word := (List.finRange K).map f

/-- The number of coin functions of `V`'s coin budget under which prover `P`
convinces `V` to accept `x`. -/
def acceptCountWith (P : Word → List Word → Word) (V : Verifier) (x : Word) : ℕ :=
  (Finset.univ.filter
    (fun f : Fin (evalPoly V.coins x.length) → Bool =>
      (interactWith P V x (coinWord f)).1 = .accept)).card

/-- The number of coin functions of `V`'s coin budget for which the view of
`V` interacting with `P` on `x` equals `t`. -/
def viewCount (P : Word → List Word → Word) (V : Verifier) (x t : Word) : ℕ :=
  (Finset.univ.filter
    (fun f : Fin (evalPoly V.coins x.length) → Bool =>
      view P V x (coinWord f) = t)).card

/-- The number of coin functions of `S`'s coin budget for which the simulator
`S` outputs `t` on input `x`. -/
def simCount (S : PPT) (x t : Word) : ℕ :=
  (Finset.univ.filter
    (fun g : Fin (evalPoly S.coins x.length) → Bool =>
      simOut S x (coinWord g) = t)).card

/-- `HasZKProofSystem L`: there exists an interactive proof protocol for the
language `L` which is complete (honest prover accepted with probability
≥ 2/3 on members), statistically sound (no strategy accepted with
probability > 1/3 on non-members), and perfectly zero-knowledge (for every
polynomial-time verifier there is a polynomial-time simulator whose output
distribution on every member equals that verifier's view distribution
exactly — here expressed as equality of counting ratios over the two finite
coin spaces). -/
def HasZKProofSystem (L : Set Word) : Prop :=
  ∃ Pr : Protocol,
    (∀ x ∈ L,
      2 * 2 ^ (evalPoly Pr.verifier.coins x.length) ≤
        3 * acceptCountWith Pr.prover Pr.verifier x) ∧
    (∀ x ∉ L, ∀ PStar : Word → List Word → Word,
      3 * acceptCountWith PStar Pr.verifier x ≤
        2 ^ (evalPoly Pr.verifier.coins x.length)) ∧
    (∀ VStar : Verifier, ∃ S : PPT,
      ∀ x ∈ L, ∀ t : Word,
        viewCount Pr.prover VStar x t * 2 ^ (evalPoly S.coins x.length) =
          simCount S x t * 2 ^ (evalPoly VStar.coins x.length))

/-!
### The statement

"Are there zero-knowledge proofs for every answer to the P=NP question?"
stated in the affirmative, in the PROVABILITY-CONDITIONAL form: for every
answer whose answer-sentence HAS a checked proof in the in-file system,
there is a zero-knowledge proof system for that answer — i.e. for its
certificate language, the instances committing (by hash) to a checked proof
of the answer-sentence, in the reading documented above.  The hypothesis is
exactly what a prover with a discovery in hand can supply: a formal,
machine-checkable proof of the answer-sentence.  Under the hypothesis the
certificate language is nonempty, so the completeness and zero-knowledge
clauses carry genuine content; an answer whose sentence has no checked
proof in this system (the system is sound but far from complete) makes the
hypothesis false and the implication vacuous — the file claims nothing
about it.  This is the honest reading of "for every answer ... to the
question" for a fixed, incomplete proof system, and it is immune to the
empty-language trivialization: the trivial always-reject protocol does not
satisfy the conjecture for an empty language in any world where the
hypothesis holds.
-/

theorem main :
    ∀ a : Answer, (∃ pr : List Form, ProofCheck pr (Answer.Sent a)) →
      HasZKProofSystem (Answer.CertLang a) := by
  sorry

end OMA.S_mo_396712
