import Mathlib.Init

/-!
MathOverflow 445599. Finite sums of the five reduced monomials in the
determinacy example. W denotes the first uncountable ordinal, R the reals
and Q the quotient by rational translations. All ambient regularity and
coding inputs are explicit. No well-order on R or Q is used.

The theorem is conditional on two structures given as hypotheses.
`Codes` holds the pairing and tagging maps for the three named sets and
an embedding of R into Q (all of these exist in ZF). `Data` adds the
regularity facts of the determinacy model ZF + AD + V = L(R), with
"small" meaning meager (inverse images for Q): sets that map injectively
into W are small, no cover by W-many small sets exists, every map from Q
to R is constant off a small set, and a subset of W that injects into Q
is bounded. That the intended model satisfies `Data` is argued in prose
and is not proved here.
-/
namespace OMA.S_mo_445599

def emb (A B : Type) := ∃ f : A → B, Function.Injective f

def onSet {X Y : Type} (f : X → Y) (s : X → Prop) : Prop :=
  ∀ x y, s x → s y → f x = f y → x = y

-- Small means meager, using inverse images for the quotient.
structure Category (X W : Type) where
  small : (X → Prop) → Prop
  down : ∀ s t, small t → (∀ x, s x → t x) → small s
  proper : ¬ small (fun _ => True)
  union : ∀ s t, small s → small t → small (fun x => s x ∨ t x)
  thin : ∀ (f : X → W) s, onSet f s → small s
  cover : ∀ S : X → W → Prop, (∀ x, ∃ w, S x w) → ∃ w, ¬ small (fun x => S x w)

structure Codes (W R Q : Type) where
  w : W
  r : R
  wrPair : emb (W × W) W
  rrPair : emb (R × R) R
  qqPair : emb (Q × Q) Q
  rw : emb (W ⊕ W) W
  rr : emb (R ⊕ R) R
  qq : emb (Q ⊕ Q) Q
  rq : emb R Q

structure Data (W R Q : Type) extends Codes W R Q where
  lt : W → W → Prop
  irr : ∀ w, ¬ lt w w
  reals : Category R W
  quotient : Category Q W
  collapse : ∀ f : Q → R, ∃ r, quotient.small (fun x => f x ≠ r)
  bounded : ∀ (f : W → Q) s, onSet f s → ∃ b, ∀ w, s w → lt w b
inductive Atom where
  | w | r | q | wr | wq
  deriving DecidableEq

open Atom

def den (W R Q : Type) : Atom → Type
  | w => W
  | r => R
  | q => Q
  | wr => W × R
  | wq => W × Q

def bag (W R Q : Type) : List Atom → Type
  | [] => Empty
  | a::as => den W R Q a ⊕ bag W R Q as

def join : Atom → Atom → Atom
  | w, w => w
  | r, r => r
  | r, q | q, r | q, q => q
  | w, r | r, w | wr, w | w, wr | wr, r | r, wr | wr, wr => wr
  | _, _ => wq

def below (a b : Atom) := join a b = b
def covered (as bs : List Atom) := ∀ a ∈ as, ∃ b ∈ bs, below a b

inductive Expr where
  | ordinal | real | classes | zero
  | add (x y : Expr)
  | mul (x y : Expr)

def value (W R Q : Type) : Expr → Type
  | .ordinal => W
  | .real => R
  | .classes => Q
  | .zero => Empty
  | .add x y => value W R Q x ⊕ value W R Q y
  | .mul x y => value W R Q x × value W R Q y

def expansion : Expr → List Atom
  | .ordinal => [w]
  | .real => [r]
  | .classes => [q]
  | .zero => []
  | .add x y => expansion x ++ expansion y
  | .mul x y => (expansion x).flatMap fun a => (expansion y).map (join a)

/-- The regularity model has exactly the comparisons forced in all
    coding models, for arbitrary expressions, not only monomials. -/
theorem main : (∀ p : Prop, p ∨ ¬p) → ∀ W R Q : Type, Data W R Q →
    ∀ x y : Expr,
      (emb (value W R Q x) (value W R Q y) ↔ covered (expansion x) (expansion y)) ∧
      (emb (value W R Q x) (value W R Q y) ↔
        ∀ A B C : Type, Codes A B C → emb (value A B C x) (value A B C y)) := by sorry
end OMA.S_mo_445599
