import Mathlib

/-!
# When is $\operatorname{Out}(G)$ isomorphic to the symmetries of the character table of $G$? (the sub-question: is the converse of the centralizer criterion true?)

Source: https://mathoverflow.net/questions/427522
Credit: @isaiahadams7

The post asks:
'More specifically, given $\sigma\in\CTS(G)$, are there conditions involving properties of the conjugacy classes and representations that are being permuted by $\sigma$, that allows one to know that there exists $\alpha\in\Out(G)$ such that $\psi\cdot\alpha=\sigma$? For example, one can show that the centralizer of the conjugacy classes that are permuted by an outer automorphism are isomorphic; is the converse true?'

`main` states that the converse is false: it is NOT true that for every finite group `G`, every
symmetry `σ` of the character table of `G` that only sends a conjugacy class to a conjugacy class
with an isomorphic centralizer is induced by an automorphism of `G`. The open-ended parts of the
post ('When is this homomorphism $\psi$ surjective or injective?' and the request for general
conditions) are NOT covered.

Reading choices:
* The character table is the complex one. Its rows are the irreducible complex characters of `G`,
  taken as the functions `G → ℂ` that are characters of simple objects of Mathlib's category
  `FDRep ℂ G` (`IrrChar G`); its columns are the conjugacy classes, `ConjClasses G`.
* A symmetry of the character table ('permuting columns (conjugacy classes) and rows
  (representations)') is a permutation `σ` of the columns together with a permutation `ρ` of the
  rows that leaves the table unchanged: the entry in row `ρ χ` and column `σ c` equals the entry in
  row `χ` and column `c`. Since distinct rows of the table are distinct functions, `ρ` is determined
  by `σ`, so an element of `CTS(G)` is recorded as the column permutation `σ` for which such a `ρ`
  exists (`IsTableSymmetry G σ`).
* 'there exists $\alpha\in\Out(G)$ such that $\psi\cdot\alpha=\sigma$' is read as: there is an
  automorphism `α : MulAut G` whose action on conjugacy classes, `[g] ↦ [α g]`, is `σ`. Inner
  automorphisms act trivially on classes, so this is the same as asking for a class of `Out(G)`;
  the row permutation attached to `α` is then forced, by the previous bullet.
* 'the centralizer of the conjugacy classes that are permuted ... are isomorphic' is read as: for
  every class `c`, the centralizer in `G` of an element of `c` is isomorphic, as a group, to the
  centralizer of an element of `σ c`. Centralizers of conjugate elements are conjugate subgroups,
  so the hypothesis is stated for all representatives `g` of `c` and `h` of `σ c`.
* The converse is read as: every table symmetry `σ` with this centralizer property comes from
  an (outer) automorphism, for every finite group `G`.
* The answer is read as no: `main` is the negation of that universal claim.

Disclosure: the thread has 0 answers and two comments on the question. Benjamin Steinberg
comments that symmetries of the character table usually do not come from outer automorphisms: the
Galois group of the field of n-th roots of unity (n the exponent of G) acts on the character
table, nontrivially whenever some character is not rational, and these symmetries usually do not
come from automorphisms. He names no specific group and does not mention centralizers. This is in
substance our result: our counterexample (inversion of classes, i.e. complex conjugation, in the
Frobenius group of order 21) is such a Galois symmetry, and Galois symmetries send the class of g
to the class of a power g^k with k coprime to the order of g, which has the same centralizer.
Stefan Kohl comments that psi is not always injective (the smallest group with an outer
automorphism fixing every conjugacy class has order 32); that concerns the open-ended part, not
`main`.
-/

open CategoryTheory

namespace OMA.S_mo_427522

/-- The irreducible complex characters of `G`, as functions `G → ℂ`: the characters of the simple
objects of `FDRep ℂ G`. These are the rows of the character table of `G`. -/
def IrrChar (G : Type) [Group G] : Set (G → ℂ) :=
  {χ | ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ}

/-- `σ`, a permutation of the conjugacy classes of `G` (the columns of the character table), is a
symmetry of the character table: there is a permutation `ρ` of the irreducible characters (the
rows) such that the entry in row `ρ χ` at the class `σ [g]` equals the entry in row `χ` at the
class `[g]`. Here `h` ranges over the representatives of the class `σ [g]`. -/
def IsTableSymmetry (G : Type) [Group G] (σ : Equiv.Perm (ConjClasses G)) : Prop :=
  ∃ ρ : Equiv.Perm (IrrChar G), ∀ (χ : IrrChar G) (g h : G),
    σ (ConjClasses.mk g) = ConjClasses.mk h → (ρ χ : G → ℂ) h = (χ : G → ℂ) g

/-- It is not true that, for every finite group `G`, every symmetry `σ` of the character table of
`G` such that the centralizers of elements of `c` and of `σ c` are isomorphic for every conjugacy
class `c` is induced by an automorphism `α` of `G` (that is, `σ [g] = [α g]` for all `g`). -/
theorem main :
    ¬ ∀ (G : Type) [Group G] [Finite G] (σ : Equiv.Perm (ConjClasses G)),
      IsTableSymmetry G σ →
      (∀ g h : G, σ (ConjClasses.mk g) = ConjClasses.mk h →
        Nonempty (Subgroup.centralizer {g} ≃* Subgroup.centralizer {h})) →
      ∃ α : MulAut G, ∀ g : G, σ (ConjClasses.mk g) = ConjClasses.mk (α g) := by
  sorry

end OMA.S_mo_427522
