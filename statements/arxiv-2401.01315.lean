import Mathlib

/-!
# Extensions of virtually solvable groups by finite kernels

Source: https://arxiv.org/abs/2401.01315, Lemma 2.5 (Lukas Braun and Fernando Figueroa,
"Fundamental Groups, Coregularity, and low dimensional klt Calabi Yau pairs")

Let `F → G → H → 1` be an exact sequence of groups with `F` finite. If `H` is virtually
solvable of length `n` and index `i`, then `G` is virtually solvable of length at most `n + 1`
and index at most `i * (|F| - 1)!`.

Modelling notes.
* Definition 2.4 of the paper literally says that `G` is virtually solvable of length `n` and
  index `i` if it has a subgroup of index `i` that is virtually solvable of length `n`; this is
  circular, and the proof of Lemma 2.5 uses it as: `G` has a subgroup of index `i` that is
  solvable of length `n`. We read solvable of length `n` as: the `n`-th term of the derived
  series is trivial (derived length at most `n`), which is what the proof uses and proves.
* The exact sequence is given by homomorphisms `ι : F →* G` and `φ : G →* H` with `φ`
  surjective and the range of `ι` equal to the kernel of `φ`.
* The hypothesis gives a subgroup of index exactly `i`; the conclusion gives a subgroup of
  index at most `i * (|F| - 1)!`, as in the paper. Indices are `Subgroup.index`.
-/

namespace OMA.S_arxiv_2401_01315

/-- Lemma 2.5: an extension of a group that is virtually solvable of length `n` and index `i`
by a finite group `F` is virtually solvable of length at most `n + 1` and index at most
`i * (|F| - 1)!`. -/
theorem main : ∀ (F G H : Type) [Group F] [Group G] [Group H] [Finite F]
    (ι : F →* G) (φ : G →* H), Function.Surjective φ → ι.range = φ.ker →
    ∀ n i : ℕ, (∃ S : Subgroup H, S.index = i ∧ derivedSeries S n = ⊥) →
    ∃ T : Subgroup G, T.index ≤ i * (Nat.card F - 1).factorial ∧
      derivedSeries T (n + 1) = ⊥ := by
  sorry

end OMA.S_arxiv_2401_01315
