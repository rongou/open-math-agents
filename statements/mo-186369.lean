import Mathlib

/-!
# Length preserving rewriting system with NP-complete $u\to v$ problem

Source: https://mathoverflow.net/questions/186369
Asked by user59343.
Credit: @evnsnclr

Does there exist a fixed finite system of length-preserving rules on binary words
whose directed reachability problem for pairs of words is NP-complete?

* The existence question specifies a finite length-preserving string rewriting
  system and suggests the binary alphabet. Words are lists of bits, including the
  empty word. Rules form a finite set of ordered word pairs of equal length.
* The input sentence gives only the two words, so the same rule set is used for
  all pairs. A rule replaces a contiguous occurrence of its left side with its
  right side, leaving the prefix and suffix intact. The reference to the
  semi-Thue word problem and the answer at https://mathoverflow.net/a/186531
  identify the arrow with a sequence of rewrites. We use directed reachability
  in zero or more steps.
* For the two-word input, the binary encoding replaces each bit `b` of the first
  word by `[true, b]`, appends a `false` separator, then appends the second word.
  Binary strings outside the image of this encoding are rejected. The same
  encoding is used for an input and its certificate.
* NP-complete in the existence question uses the standard convention of a
  deterministic polynomial-time verifier with polynomially bounded binary
  certificates and polynomial-time many-one reductions from every binary
  language in NP. Polynomial-time computation uses Mathlib's bundled
  deterministic Turing machine model.

In Python, all 225 pairs of binary words of length at most three round-tripped
through the encoding and a separate decoder. The decoder also rejected the
empty encoding and the single bit `true`. For each of the one-rule systems
`ε → ε`, `0 → 1`, and `01 → 10`, graph closure of the prefix/suffix rule
relation agreed on all 225 pairs with search using direct substring replacement.
-/

namespace OMA.S_mo_186369

abbrev Word := List Bool

abbrev Rules := Finset (Word × Word)

def RewriteStep (R : Rules) (u v : Word) : Prop :=
  ∃ lhs rhs leftContext rightContext : Word,
    (lhs, rhs) ∈ R ∧
      u = leftContext ++ lhs ++ rightContext ∧
      v = leftContext ++ rhs ++ rightContext

def encodePair (words : Word × Word) : Word :=
  words.1.flatMap (fun bit => [true, bit]) ++ [false] ++ words.2

def ReachabilityLanguage (R : Rules) : Language Bool :=
  {w | ∃ u v : Word,
    w = encodePair (u, v) ∧ Relation.ReflTransGen (RewriteStep R) u v}

def InNP (L : Language Bool) : Prop :=
  ∃ (verify : Word × Word → Bool) (bound : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encodePair (fun b => [b]) verify) ∧
      ∀ x : Word,
        x ∈ L ↔ ∃ certificate : Word,
          certificate.length ≤ bound.eval x.length ∧ verify (x, certificate) = true

def NPComplete (L : Language Bool) : Prop :=
  InNP L ∧
    ∀ K : Language Bool, InNP K →
      ∃ reduce : Word → Word,
        Nonempty (Turing.TM2ComputableInPolyTime id id reduce) ∧
          ∀ x : Word, x ∈ K ↔ reduce x ∈ L

theorem main :
    ∃ R : Rules, (∀ rule ∈ R, rule.1.length = rule.2.length) ∧
      NPComplete (ReachabilityLanguage R) := by
  sorry

end OMA.S_mo_186369
