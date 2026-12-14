import Mathlib

/-!
# Eigenvalues of the adjacent-transposition Cayley graph of the symmetric group

The vertices are all permutations of n symbols. Two are adjacent when exchanging
neighboring positions turns one into the other. The spectrum below is counted
with algebraic multiplicity, including n = 0 and n = 1.

Pair m = floor(n/2) disjoint pairs of labels, leaving n mod 2 single labels.
A shape records the positions of the labels with the first member of each pair
to the left of the second. For each k from 0 through m, mark the first k pairs.
Build a matrix on the shapes by swapping neighboring positions and sorting both
members of each pair back into order. Give a move weight -1 when the neighbors
form one of the marked pairs and +1 otherwise. Repeated moves add their weights.

The answer takes the roots of each of the m+1 characteristic polynomials,
counting its block spectrum binom(m,k) times. Each matrix has n!/2^m rows.
The other transposition generating set in the question is unnecessary for
this construction.

Source: https://mathoverflow.net/questions/368729
-/

open scoped BigOperators Classical
noncomputable section
namespace OMA.S_mo_368729

abbrev Label (m u : ℕ) := (Fin m × Bool) ⊕ Fin u

abbrev Arrangement (m u n : ℕ) := Label m u ≃ Fin n

abbrev Bits (m : ℕ) := Fin m → Bool

def Sorted {m u n : ℕ} (x : Arrangement m u n) : Prop :=
  ∀ p : Fin m, x (.inl (p,false)) < x (.inl (p,true))

abbrev Shape (m u n : ℕ) := {x : Arrangement m u n // Sorted x}

def leftPos (n : ℕ) (i : Fin (n-1)) : Fin n := ⟨i.val,by omega⟩

def rightPos (n : ℕ) (i : Fin (n-1)) : Fin n := ⟨i.val+1,by omega⟩

def adjacent (n : ℕ) (i : Fin (n-1)) := Equiv.swap (leftPos n i) (rightPos n i)

def step {m u n : ℕ} (x : Arrangement m u n) (i : Fin (n-1)) : Arrangement m u n :=
  x.trans (adjacent n i)

abbrev Word (n : ℕ) := Equiv.Perm (Fin n)

def neighbor {n : ℕ} (i : Fin (n-1)) (w : Word n) : Word n := (adjacent n i).trans w

def adjacency (n : ℕ) : Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun w v => if ∃ i,neighbor i w=v then 1 else 0

def canonicalPos {m u n : ℕ} (x : Arrangement m u n) : Label m u → Fin n
  | .inl (p,false) => min (x (.inl (p,false))) (x (.inl (p,true)))
  | .inl (p,true) => max (x (.inl (p,false))) (x (.inl (p,true)))
  | .inr a => x (.inr a)

def signAt {m u n : ℕ} (s : Bits m) (q : Shape m u n) (i : Fin (n-1)) : ℂ :=
  ∏ p, if q.val (.inl (p,false)) = leftPos n i ∧
    q.val (.inl (p,true)) = rightPos n i ∧ s p=true then -1 else 1

def smallMatrix {m u n : ℕ} (s : Bits m) : Matrix (Shape m u n) (Shape m u n) ℂ :=
  Matrix.of fun q r => ∑ i : Fin (n-1),
    if ∀ a,canonicalPos (step q.val i) a = r.val a then signAt s q i else 0

def subsetSign {m : ℕ} (t : Finset (Fin m)) : Bits m := fun p => decide (p∈t)

def firstSet (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right k m))

def representative (m u n k : ℕ) : Matrix (Shape m u n) (Shape m u n) ℂ :=
  smallMatrix (subsetSign (firstSet m k))

def calculated (m u n : ℕ) : Multiset ℂ :=
  (Finset.range (m+1)).val.bind fun k =>
    (Nat.choose m k) • ((representative m u n k).charpoly.roots)

theorem main :
  ∀ (n : ℕ),
    let m := n/2
    let u := n%2
    Fintype.card (Shape m u n) * 2^m = n.factorial ∧
    (adjacency n).charpoly = (∏ k ∈ Finset.range (m+1),
      (representative m u n k).charpoly ^ Nat.choose m k) ∧
    (adjacency n).charpoly.roots = calculated m u n ∧
    (∀ z : ℂ, z ∈ spectrum ℂ (adjacency n) ↔ z ∈ calculated m u n) := by
  sorry

end OMA.S_mo_368729
