import Mathlib

/-!
# Counting independent sets in comparability graphs of maximum degree three

Source: https://mathoverflow.net/questions/72775 (Peng Zhang)
Credit: @Eloitor

The answer is yes under polynomial-time Turing reductions. Xia, Zhang and Zhao
(https://doi.org/10.1016/j.tcs.2007.05.023) give hardness for vertex covers of
3-regular bipartite planar graphs. Complementation gives independent sets, and
orienting edges from one part to the other gives a transitive orientation.
See also Eppstein, Counting Polygon Triangulations is Hard, §§2.2–2.3
(https://doi.org/10.4230/LIPIcs.SoCG.2019.33).

We use the exact equality Δ(G) = 3 from the question. No orientation is given
as input. The count includes the empty set and all nonmaximal independent sets.
-/

namespace OMA.S_mo_72775

open scoped Classical

abbrev Bits := List Bool

/-- Adjacency means comparability in some strict partial order. -/
def IsComparability {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ r : Fin n → Fin n → Prop, IsStrictOrder (Fin n) r ∧
    ∀ i j, G.Adj i j ↔ r i j ∨ r j i

/-- Unary vertex count with a zero delimiter, then the full row-major adjacency matrix. -/
noncomputable def encodeGraph {n : ℕ} (G : SimpleGraph (Fin n)) : Bits :=
  List.replicate n true ++ [false] ++
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten

/-- Exactly the legal inputs and their required numerical answers. -/
def GraphCount (x : Bits) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    x = encodeGraph G ∧ IsComparability G ∧ G.maxDegree = 3 ∧
    k = Nat.card {s : Set (Fin n) // G.IsIndepSet s}

/- A deterministic finite control with three binary stacks. Two stacks already
simulate a Turing tape. Stack 2 holds the query, its replacement by the oracle
answer, and the final output. Each instruction costs one step. -/

inductive Instruction (Q : Type) where
  | halt
  | push (i : Fin 3) (b : Bool) (next : Q)
  | pop (i : Fin 3) (next : Q)
  | query (next : Q)

structure Machine where
  states : ℕ
  start : Fin states
  step : Fin states → (Fin 3 → Option Bool) → Instruction (Fin states)

/-- Exhausted time and queries outside the oracle domain both fail. -/
def execute (M : Machine) (oracle : Bits → Option Bits) :
    ℕ → Fin M.states → (Fin 3 → Bits) → Option Bits
  | 0, _, _ => none
  | t + 1, q, s =>
    match M.step q (fun i => (s i).head?) with
    | .halt => some (s 2)
    | .push i b q' => execute M oracle t q' (Function.update s i (b :: s i))
    | .pop i q' => execute M oracle t q' (Function.update s i (s i).tail)
    | .query q' =>
      match oracle (s 2) with
      | none => none
      | some a => execute M oracle t q' (Function.update s 2 a)

/-- The input and auxiliary word start on separate stacks, with the output empty. -/
def run (M : Machine) (oracle : Bits → Option Bits) (t : ℕ) (x w : Bits) : Option Bits :=
  execute M oracle t M.start ![x, w, []]

/-- Count accepted binary witnesses of a prescribed polynomial length.
The verifier has no oracle and must halt with one bit on every such witness. -/
def InSharpP (f : Bits → ℕ) : Prop :=
  ∃ (M : Machine) (length time : Polynomial ℕ) (accept : Bits → Bits → Bool),
    ∀ x : Bits,
      (∀ w : Bits, w.length = length.eval x.length →
        run M (fun _ => none) (time.eval x.length) x w = some [accept x w]) ∧
      f x = Nat.card {w : Fin (length.eval x.length) → Bool //
        accept x (List.ofFn w) = true}

/-- The oracle accepts only legal graph encodings. Natural numbers are written
in binary, least significant bit first, with zero represented by the empty word. -/
noncomputable def graphOracle (x : Bits) : Option Bits :=
  if h : ∃ k, GraphCount x k then some (Nat.bits h.choose) else none

/-- A single deterministic polynomial-time machine may make adaptive queries. -/
def ReducesToGraphCount (f : Bits → ℕ) : Prop :=
  ∃ (M : Machine) (time : Polynomial ℕ), ∀ x : Bits,
    run M graphOracle (time.eval x.length) x [] = some (Nat.bits (f x))

/-- The count, extended by zero off the input domain, belongs to #P, and every
function in #P reduces to it using only legal instances. -/
theorem main :
    (∃ f : Bits → ℕ, InSharpP f ∧
      (∀ x k, GraphCount x k → f x = k) ∧
      (∀ x, (¬ ∃ k, GraphCount x k) → f x = 0)) ∧
    (∀ f : Bits → ℕ, InSharpP f → ReducesToGraphCount f) := by
  sorry

end OMA.S_mo_72775
