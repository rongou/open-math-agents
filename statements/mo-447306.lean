import Mathlib

/-!
# Does this code have a name?

Source: https://mathoverflow.net/questions/447306/does-this-code-have-a-name
Credit: Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex.

The final paragraph predicts that the doubled checkerboard period eventually
allows a higher center density. In positive dimension the period lattice has
twice the index of the ordinary binary period. A strict density improvement
therefore requires more than twice as many cosets as any binary distance-four
code. Distances are squared, so center separation by two is tested at four.
-/

open scoped BigOperators

namespace OMA.S_mo_447306

abbrev IntVector (ι : Type*) := ι → ℤ
abbrev BinaryWord (ι : Type*) := ι → Bool

variable {ι : Type*} [Fintype ι]

/-- The integer vectors in the doubled checkerboard lattice. -/
def checkerboard (v : IntVector ι) : Prop :=
  (∀ i, 2 ∣ v i) ∧ 4 ∣ ∑ i, v i

/-- Some vector in this coset has squared Euclidean norm below four. -/
def hasShortRepresentative (v : IntVector ι) : Prop :=
  ∃ z : IntVector ι, checkerboard (fun i => v i - z i) ∧ (∑ i, z i ^ 2) < 4

/-- Pairwise separated coset representatives. A repeated coset has distance zero. -/
def IsSeparated (C : Finset (IntVector ι)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ hasShortRepresentative (x - y)

/-- A binary code with minimum pairwise Hamming distance at least four. -/
def IsBinaryCode (B : Finset (BinaryWord ι)) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, a ≠ b → 4 ≤ hammingDist a b

theorem main :
    ∃ n : ℕ, 0 < n ∧ ∃ C : Finset (IntVector (Fin n)), IsSeparated C ∧
      ∀ B : Finset (BinaryWord (Fin n)), IsBinaryCode B → 2 * B.card < C.card := by
  sorry

end OMA.S_mo_447306
