import Mathlib

/-!
# The largest proper extremal subset of a crystal

You Zhou, *Maximal proper extremal subset in the crystal basis of a
finite-dimensional irreducible module*, Proposition 3.6.
https://arxiv.org/abs/2609.23078

An extremal subset meets each colored crystal string in the empty set, the
whole string or its highest element. From the lowest crystal element every
element is reachable by raising moves. For this result the strings and their
highest elements suffice: a raising move starts below a string head and
ends in that string. The largest proper extremal subset therefore exists
and is the unique maximal proper extremal subset.
-/

namespace OMA.S_arxiv_2609_23078

def Extremal {B I : Type*} (string : I → B → Set B) (head : I → B → B)
    (A : Set B) : Prop :=
  ∀ i b, string i b ∩ A = ∅ ∨ string i b ∩ A = string i b ∨
    string i b ∩ A = {head i b}

theorem main : ∀ {B I : Type*} [Finite B] (string : I → B → Set B) (head : I → B → B)
    (head_mem : ∀ i b, head i b ∈ string i b) (lowest : B)
    (reachable : ∀ x, Relation.ReflTransGen
      (fun u v => ∃ i b, u ∈ string i b ∧ u ≠ head i b ∧ v ∈ string i b) lowest x),
    ∃! A, IsGreatest {A : Set B | Extremal string head A ∧ A ≠ Set.univ} A := by
  sorry

end OMA.S_arxiv_2609_23078
