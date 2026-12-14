import Mathlib

namespace OMA.S_mo_107830

def cartesianUnion {α : Type*} [DecidableEq α]
    (A B : Finset (Finset α)) : Finset (Finset α) :=
  (A.product B).image fun p => p.1 ∪ p.2

def CDU {α : Type*} [DecidableEq α] (C : Finset (Finset α)) : Prop :=
  ∃ A B : Finset (Finset α),
    A.Nonempty ∧ B.Nonempty ∧
    (∀ a ∈ A, a.Nonempty) ∧ (∀ b ∈ B, b.Nonempty) ∧
    Disjoint (A.biUnion id) (B.biUnion id) ∧ C = cartesianUnion A B

/-- The final empty segment after the row delimiter is discarded. -/
def incidenceRows (word : List (Option Bool)) : List (List Bool) :=
  ((word.splitOn none).dropLast).map (List.filterMap id)

/-- CDU on words encoding incidence matrices with one delimiter after each row. -/
def cduLanguage (word : List (Option Bool)) : Prop :=
  let rows := incidenceRows word
  let C := rows.toFinset.image fun row =>
    ((List.range row.length).filter fun i => row[i]?.getD false).toFinset
  word.getLast? = some none ∧
    (∀ row ∈ rows, row.length = (rows.headD []).length) ∧
    C.Nonempty ∧ CDU C

/-- NP via a deterministic polynomial-time verifier and polynomially bounded
binary certificates. The input word and certificate use tagged alphabets. -/
def InNP {Γ : Type} [Fintype Γ] (L : List Γ → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (verify : List Γ × List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd (Computability.encodingList Γ)
        (Computability.encodingList Bool)).encode Computability.encodeBool verify) ∧
    ∀ word, L word ↔
      ∃ cert : List Bool, cert.length ≤ p.eval word.length ∧ verify (word, cert) = true

/--
Martin, https://mathoverflow.net/questions/107830.

This states Martin's assertion that Problem CDU is in NP. A finite family
admits the requested decomposition exactly when some polynomially bounded
certificate is accepted by a deterministic polynomial-time verifier.

Problem CDU specifies a nonempty finite family of finite sets. Martin's
October 1 comment specifies set families, so finsets discard repetitions.
Labels have decidable equality for finite-set operations. Definition 1 gives
all pairwise unions. Definition 2 requires both factors and all their members
to be nonempty, and Problem CDU requires the unions of their members to be
disjoint. The second displayed decomposition permits a singleton factor.
The input may contain the empty set, as allowed in Problem CDU.

For the explicit finite families in Problem CDU, index the vertices by
columns of an incidence matrix. List the rows as bits, each ending in a
delimiter. A zero-width row represents the empty set. Duplicate rows
represent the same set and unused columns do not affect CDU. Relabeling
vertices and converting between this encoding and an explicit list of sets
with finite string labels take polynomial time. The language rejects
malformed encodings and the empty family.

A certificate can give one bit per column for the side of the partition.
Check that every row meets both sides and that for every ordered pair of
rows, the row formed from the first row on one side and the second row
on the other side is present.

Python controls compared the proposed certificate check with independently
enumerated disjoint products on all 65,809 nonempty families on zero through
four vertices. They also checked both displayed decompositions, duplicate
rows, a zero-width row, and malformed encodings.

Not stated here: whether CDU is NP-hard and hence NP-complete. This is
equivalent to P = NP given the polynomial-time decomposition algorithm
cited at https://mathoverflow.net/a/445786 and the existence of yes and no
instances. The cardinality identity for a decomposition is a supporting
observation, and the title's broader question is open-ended.
-/
theorem main : InNP cduLanguage := by
  sorry

end OMA.S_mo_107830
