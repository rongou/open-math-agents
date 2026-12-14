import Mathlib

/-!
# Effective uniqueness of Gödel numberings
Source: https://mathoverflow.net/questions/463555

Use the string presentation of first-order arithmetic. Give each symbol its own
natural number (including a distinct token for each variable). Formulas and
sentences are particular sets of finite words, and proof sequences are lists
of words. We ask that the numbering extend to raw strings and their lists.
This is a proposed sufficient condition, not a claim about all numberings
that suffice for incompleteness.

At each level require primitive recursive prepend, length and indexed reading.
An empty code is just a constant. No behavior is prescribed for invalid codes
or out-of-bounds reads. The reference is the usual recursive list coding by
natural-number pairing, as implemented by Mathlib's Encodable instances.

Isomorphisms act on the ranges, with total primitive recursive extensions in
both directions. Preserving the word itself preserves all syntactic structure.
We include the restriction to arbitrary languages so that the conclusion
applies to exactly the sentences and lists of sentences as well.
-/

namespace OMA.S_mo_463555

abbrev Word := List ℕ

structure Numbering where
  word : Word → ℕ
  seq : List Word → ℕ

def standard : Numbering := ⟨Encodable.encode, Encodable.encode⟩

def LocalOps {α : Type} (letter : α → ℕ) (code : List α → ℕ) : Prop :=
  ∃ (put : ℕ → ℕ → ℕ) (size : ℕ → ℕ) (read : ℕ → ℕ → ℕ),
    Primrec₂ put ∧ Primrec size ∧ Primrec₂ read ∧
    (∀ x xs, put (letter x) (code xs) = code (x :: xs)) ∧
    (∀ xs, size (code xs) = xs.length) ∧
    (∀ xs i (hi : i < xs.length), read (code xs) i = letter xs[i])

def Reasonable (a : Numbering) : Prop :=
  LocalOps id a.word ∧ LocalOps a.word a.seq

def IsoOn {α : Type} (s : Set α) (a b : α → ℕ) : Prop :=
  ∃ f g : ℕ → ℕ, Primrec f ∧ Primrec g ∧
    (∀ x ∈ s, f (a x) = b x ∧ g (b x) = a x) ∧
    Set.BijOn f (a '' s) (b '' s) ∧ Set.InvOn g f (a '' s) (b '' s)

theorem main :
    Reasonable standard ∧
    (∀ a, Reasonable a ↔
      IsoOn Set.univ a.word standard.word ∧ IsoOn Set.univ a.seq standard.seq) ∧
    (∀ a b, Reasonable a → Reasonable b →
      Function.Injective a.word ∧ Function.Injective a.seq ∧
      ∀ L : Set Word, IsoOn L a.word b.word ∧
        IsoOn {xs | ∀ x ∈ xs, x ∈ L} a.seq b.seq) := by
  sorry

end OMA.S_mo_463555
