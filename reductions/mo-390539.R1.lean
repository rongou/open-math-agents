import OMAStatements.S_mo_390539
import Mathlib

/-!
# Vertex stars as complete residue systems

There are (N-1 choose k-1) increasing k-tuples through a fixed vertex.
Two such tuples intersect, so the coloring rule forces distinct residues.
This leaves a finite counting statement and a simultaneous coverage obstruction.
-/

namespace OMA.R_mo_390539_R1

open OMA.S_mo_390539

/-- On one star, any assignment injective modulo the color count is onto. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (f : (Fin k → ℕ) → ℤ) (v : ℕ), 2 < k → 0 < N → k ∣ N → v < N →
    (∀ a b : Fin k → ℕ, StrictMono a → StrictMono b →
      (∀ i, a i < N) → (∀ i, b i < N) → v ∈ Set.range a → v ∈ Set.range b →
      f a % (M k N : ℤ) = f b % (M k N : ℤ) → a = b) →
    ∀ r : ℤ, ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, a i < N) ∧ v ∈ Set.range a ∧
      f a % (M k N : ℤ) = r % (M k N : ℤ)

/-- Every fixed integer assignment misses a residue in some star at some level. -/
def H2 : Prop :=
  ∀ (k : ℕ), 2 < k → ∀ f : (Fin k → ℕ) → ℤ,
    ∃ N v : ℕ, 0 < N ∧ k ∣ N ∧ v < N ∧ ∃ r : ℤ,
      ∀ a : Fin k → ℕ, StrictMono a → (∀ i, a i < N) → v ∈ Set.range a →
        f a % (M k N : ℤ) ≠ r % (M k N : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_390539.main := by
  rintro cover gap k hk ⟨f, hf⟩
  obtain ⟨N, v, hN, hd, hv, r, miss⟩ := gap k hk f
  have inj : ∀ a b : Fin k → ℕ, StrictMono a → StrictMono b →
      (∀ i, a i < N) → (∀ i, b i < N) → v ∈ Set.range a → v ∈ Set.range b →
      f a % (M k N : ℤ) = f b % (M k N : ℤ) → a = b := by
    intro a b ha hb ba bb va vb eq
    rcases hf N hN hd a b ha hb ba bb eq with same | disj
    · exact same
    · exact (Set.disjoint_left.mp disj va vb).elim
  obtain ⟨a, ha, ba, va, eq⟩ := cover k N f v hk hN hd hv inj r
  exact miss a ha ba va eq

end OMA.R_mo_390539_R1
