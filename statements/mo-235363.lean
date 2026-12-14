import Mathlib

/-!
# Cantor-Bendixson rank of the space of first order theories

Source: https://mathoverflow.net/questions/235363 by Danielle Ulrich.

The answer is the Church-Kleene ordinal. Use the characterization
as the supremum of successor ranks at accessible nodes of co-r.e.
relations on natural numbers. The tree of finite descending chains
at such a node is co-r.e. and well-founded. Requiring all its finite
tests to survive the first length-many enumeration steps gives a
recursive well-founded supertree. Its Kleene-Brouwer order bounds
the rank. Conversely every recursive well-order contributes its
initial segment ranks.

The target is unconditional. The definitions after CK describe
the two coding principles used by the proposed reduction. See
Peretyatkin and Janiczak, Theorems 6 and 7 in Visser, Essential
hereditary undecidability.
-/

namespace OMA.S_mo_235363

open FirstOrder FirstOrder.Language CantorBendixson Set Topology

/-- One binary relation and no function symbols. -/
def lang : Language := ⟨fun _ => Empty, fun n => PLift (n = 2)⟩

abbrev Space := (∅ : lang.Theory).CompleteType Empty

def CoRE (r : ℕ → ℕ → Prop) : Prop :=
  REPred (fun p : ℕ × ℕ => ¬ r p.1 p.2)

structure Root where
  r : ℕ → ℕ → Prop
  effective : CoRE r
  i : ℕ
  acc : Acc r i

noncomputable def CK : Ordinal.{0} := ⨆ t : Root, Order.succ t.acc.rank

abbrev Snt := lang[[Empty]].Sentence

def cell (p : Snt) : Set Space := (∅ : lang.Theory).typesWith p

/-- Syntactically split every sentence by conjunction with a
sentence and with its negation. Both halves must be consistent. -/
def split (A B : List Snt) : Prop :=
  (∃ f : Snt → Snt, B = A.flatMap (fun p => [p ⊓ f p, p ⊓ ∼(f p)])) ∧
  ∀ p ∈ B, (cell p).Nonempty

def EffectiveSyntax : Prop :=
  ∃ e : ℕ → List Snt, Function.Surjective e ∧ CoRE (fun j i => split (e i) (e j))

abbrev Path := List (ℕ × ℕ)

def label (t : Root) : Path → ℕ
  | [] => t.i
  | (j,_)::_ => j

/-- Edges go down the relation. The second coordinate repeats
each edge infinitely often. Paths are stored in reverse order. -/
inductive Valid (t : Root) : Path → Prop
  | nil : Valid t []
  | extend {p : Path} {j : ℕ} (m : ℕ) :
      Valid t p → t.r j (label t p) → Valid t ((j,m)::p)

def bits (p : Path) : Path → Bool := fun q => decide (q <:+ p)

def paths (t : Root) : Set (Path → Bool) := bits '' {p | Valid t p}

/-- Instance of clopen universality for the effectively closed
sets of chains. Accessibility makes every chain finite. -/
def Coding : Prop := ∀ t : Root, ∃ f : paths t → Space, IsOpenEmbedding f

theorem main :
    IsLeast {a : Ordinal.{0} | Perfect (iteratedDerivedSet (univ : Set Space) a)} CK := by
  sorry

end OMA.S_mo_235363
