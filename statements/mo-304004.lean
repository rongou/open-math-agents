import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.Group.Conj
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic

/-!
# MathOverflow 304004: How many non-isomorphic groups share the same character table?

For a finite group `G`, a complete irreducible complex character table consists of a family of
complex matrix representations `rep i : G →* Matrix (Fin (deg i)) (Fin (deg i)) ℂ` indexed by a
finite type `I` in bijection with `ConjClasses G` whose characters `g ↦ (rep i g).trace` satisfy
the first orthogonality relation and the degree-square completeness identity
`∑ i, (deg i) ^ 2 = Fintype.card G`.

Two finite groups share the same character table if their irreducible characters and conjugacy
classes admit bijections (preserving the identity class) that match all character values.

We formalize the complete answer to MathOverflow 304004:
1. **Smallest witness**: `DihedralGroup 4` ($D_8$) and `QuaternionGroup 2` ($Q_8$) are
   non-isomorphic finite groups of order 8 sharing the exact same character table.
2. **Unboundedness**: For every `n : ℕ`, the `n + 1` groups
   `GroupFamily n a := (Fin a.val → DihedralGroup 4) × (Fin (n - a.val) → QuaternionGroup 2)`
   (`a : Fin (n + 1)`) all have order `8 ^ n`, are pairwise non-isomorphic, and all share the exact
   same character table.
3. **Finiteness for any fixed character table**: Any two finite groups sharing a character table
   have the same order `m`, and any family of `k` pairwise non-isomorphic finite groups sharing the
   character table of a fixed finite group `G` satisfies `k ≤ m ^ (m * m)`.
-/

namespace OMA.S_mo_304004

/-- The character of a complex matrix representation `ρ : G →* Matrix (Fin d) (Fin d) ℂ`. -/
noncomputable def repChar {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) : ℂ :=
  (ρ g).trace

/-- A complete irreducible complex character table of a finite group `G`. -/
structure CharacterTable (G : Type*) [Group G] [Fintype G] where
  /-- Index type for the irreducible complex characters of `G`. -/
  I : Type
  /-- Finiteness of the irreducible character index type. -/
  instFintype : Fintype I
  /-- Decidable equality on the irreducible character index type. -/
  instDecidableEq : DecidableEq I
  /-- Degree of each irreducible representation. -/
  deg : I → ℕ
  /-- Every irreducible representation has positive degree. -/
  deg_pos : ∀ i, 0 < deg i
  /-- Complex matrix representation realizing each irreducible character. -/
  rep : ∀ i, G →* Matrix (Fin (deg i)) (Fin (deg i)) ℂ
  /-- The number of irreducible characters equals the number of conjugacy classes. -/
  equivConjClasses : Nonempty (I ≃ ConjClasses G)
  /-- First orthogonality relation (irreducibility and pairwise orthogonality). -/
  orthonormal : ∀ i j : I,
    ∑ g : G, repChar (rep i) g * starRingEnd ℂ (repChar (rep j) g) =
      if i = j then (Fintype.card G : ℂ) else 0
  /-- Completeness: sum of squares of irreducible degrees equals `|G|`. -/
  sum_sq_deg : @Finset.sum I ℕ _ (@Finset.univ I instFintype) (fun i => deg i ^ 2) =
    Fintype.card G

/-- Two finite groups `G` and `H` share the same complex character table if they admit complete
irreducible character tables whose character values agree under bijections of irreducible
characters and conjugacy classes preserving the identity class. -/
def SameCharacterTable (G H : Type*) [Group G] [Fintype G] [Group H] [Fintype H] : Prop :=
  ∃ (TG : CharacterTable G) (TH : CharacterTable H)
    (eIrr : TG.I ≃ TH.I) (eConj : ConjClasses G ≃ ConjClasses H),
    eConj (ConjClasses.mk (1 : G)) = ConjClasses.mk (1 : H) ∧
    ∀ (i : TG.I) (g : G) (h : H),
      eConj (ConjClasses.mk g) = ConjClasses.mk h →
      repChar (TG.rep i) g = repChar (TH.rep (eIrr i)) h

/-- Explicit family of `n + 1` groups of order `8 ^ n` built from `DihedralGroup 4` and
`QuaternionGroup 2`. -/
abbrev GroupFamily (n : ℕ) (a : Fin (n + 1)) : Type :=
  (Fin a.val → DihedralGroup 4) × (Fin (n - a.val) → QuaternionGroup 2)

/-- Complete answer to MathOverflow 304004:
1. `DihedralGroup 4` and `QuaternionGroup 2` are non-isomorphic groups of order 8 with the same
   character table.
2. For every `n : ℕ`, the `n + 1` groups `GroupFamily n a` (`a : Fin (n + 1)`) all have order
   `8 ^ n`, are pairwise non-isomorphic, and all share the same character table (so multiplicity is
   unbounded).
3. For any fixed finite group `G`, any group `H` sharing its character table has the same order
   `|H| = |G|`, and any family of `k` pairwise non-isomorphic finite groups sharing `G`'s character
   table satisfies `k ≤ |G| ^ (|G| * |G|)`. -/
theorem main :
    (SameCharacterTable (DihedralGroup 4) (QuaternionGroup 2) ∧
      IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2)) ∧
    (∀ n : ℕ,
      (∀ a : Fin (n + 1), Fintype.card (GroupFamily n a) = 8 ^ n) ∧
      (∀ a b : Fin (n + 1), a ≠ b → IsEmpty (GroupFamily n a ≃* GroupFamily n b)) ∧
      (∀ a b : Fin (n + 1), SameCharacterTable (GroupFamily n a) (GroupFamily n b))) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      (∀ (H : Type) [Group H] [Fintype H],
        SameCharacterTable G H → Fintype.card H = Fintype.card G) ∧
      (∀ (k : ℕ) (H : Fin k → Type) [∀ r, Group (H r)] [∀ r, Fintype (H r)],
        (∀ r, SameCharacterTable G (H r)) →
        (∀ r s, r ≠ s → IsEmpty (H r ≃* H s)) →
        k ≤ Fintype.card G ^ (Fintype.card G * Fintype.card G))) := by
  sorry

end OMA.S_mo_304004
