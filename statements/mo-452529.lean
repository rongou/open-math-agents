import Mathlib

namespace OMA.S_mo_452529

abbrev Program := Nat.Partrec.Code

def initialSegment (f : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => f i)

def graph (f : ℕ → ℕ) : Set ℕ :=
  {p | f (Nat.unpair p).1 = (Nat.unpair p).2}

noncomputable def characteristic (A : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact if n ∈ A then 1 else 0

def reducesTo (A B : Set ℕ) : Prop :=
  TuringReducible
    (fun n => Part.some (characteristic A n)) (fun n => Part.some (characteristic B n))

def turingJoin (A B : Set ℕ) : Set ℕ :=
  {p | (p % 2 = 0 ∧ p / 2 ∈ A) ∨ (p % 2 = 1 ∧ p / 2 ∈ B)}

def turingJump (A : Set ℕ) : Set ℕ :=
  {e | ∃ n, ((Nat.Partrec.Code.ofNatCode e).eval
    (Encodable.encode (initialSegment (characteristic A) n))).Dom}

inductive NotationStep : ℕ → ℕ → Prop
  | succ (a : ℕ) (ha : a ≠ 0) : NotationStep a (2 ^ a)
  | limit (e : Program) (n a : ℕ) (ha : a ∈ e.eval n) :
      NotationStep a (3 * 5 ^ e.encodeCode)

def kleeneLT : ℕ → ℕ → Prop :=
  Relation.TransGen NotationStep

def kleeneLE (a b : ℕ) : Prop :=
  a = b ∨ kleeneLT a b

inductive KleeneO : ℕ → Prop
  | zero : KleeneO 1
  | succ (a : ℕ) (ha : KleeneO a) : KleeneO (2 ^ a)
  | limit (e : Program) (s : ℕ → ℕ)
      (evaluates : ∀ n, s n ∈ e.eval n) (valid : ∀ n, KleeneO (s n))
      (increasing : ∀ n, kleeneLT (s n) (s (n + 1))) :
      KleeneO (3 * 5 ^ e.encodeCode)

structure JumpHierarchy (base : Set ℕ) (top : ℕ) (H : ℕ → Set ℕ) : Prop where
  zero : H 1 = base
  succ : ∀ a, a ≠ 0 → kleeneLE (2 ^ a) top → H (2 ^ a) = turingJump (H a)
  limit : ∀ (e : Program), kleeneLE (3 * 5 ^ e.encodeCode) top →
    H (3 * 5 ^ e.encodeCode) =
      {p | ∃ a, a ∈ e.eval (Nat.unpair p).1 ∧ (Nat.unpair p).2 ∈ H a}

def Subgeneric (f : ℕ → ℕ) (α : ℕ) : Prop :=
  ∃ H₀ Hf : ℕ → Set ℕ,
    JumpHierarchy ∅ α H₀ ∧ JumpHierarchy (graph f) α Hf ∧
    (∀ β, kleeneLE β α →
      reducesTo (turingJoin (H₀ β) (graph f)) (Hf β) ∧
      reducesTo (Hf β) (turingJoin (H₀ β) (graph f))) ∧
    (∀ X : Set ℕ, reducesTo X (H₀ α) → ∀ β, kleeneLE β α →
      reducesTo X (Hf β) → reducesTo X (H₀ β))

def IsComputableTree (T : Set (List ℕ)) : Prop :=
  (∀ s t, s ++ t ∈ T → s ∈ T) ∧
    ∃ test : List ℕ → Bool, Computable test ∧ ∀ s, test s = true ↔ s ∈ T

def IsPath (T : Set (List ℕ)) (f : ℕ → ℕ) : Prop :=
  ∀ n, initialSegment f n ∈ T

/--
Peter Gerdes, https://mathoverflow.net/questions/452529.

There is a computable tree of finite sequences of natural numbers with a nonempty
path set, and every path is α-subgeneric for every computable ordinal α.

The sentence asking for a computable tree all of whose paths are subgeneric below
ω₁^CK gives the strict ordinal bound. The definition beginning with α in O uses
Kleene notations, so the statement ranges over all genuine notations and uses
their predecessor order in both clauses. Notations for zero, successors and
limits are coded by 1, 2^a and 3·5^e, using Mathlib program indices.

The displayed subgenericity clauses use sets as oracles. A path is represented
by its graph when used as an oracle. Joins use even and odd positions. A
successor jump uses the halting set for programs that halt on some finite prefix of the
oracle as input, which is complete for the relative c.e. sets. A limit jump
is the direct sum indexed by the program for its fundamental sequence. The
zero stages are the empty set and the path oracle, respectively.

The sentence excluding a unique path and the final sentence about a perfect
path set show that the requested class must have a path. Perfection follows
from the absence of hyperarithmetic paths, since an isolated path of a
computable tree is hyperarithmetic.

Lean checks compared the initial segment of n ↦ n + 2 at length 3 with
[2, 3, 4], verified the successor notations 1, 2, 4, 16 and the predecessor
comparison from 1 to 4, and checked that entry 4 occurs at position 8 or 9
when placed in the first or second component of the binary join.

The resolution is the answer at https://mathoverflow.net/a/453784 and the
construction is developed in https://arxiv.org/abs/2504.14323.
-/
theorem main :
    ∃ T : Set (List ℕ), IsComputableTree T ∧
      (∃ f, IsPath T f) ∧
      ∀ f, IsPath T f → ∀ α, KleeneO α → Subgeneric f α := by
  sorry

end OMA.S_mo_452529
