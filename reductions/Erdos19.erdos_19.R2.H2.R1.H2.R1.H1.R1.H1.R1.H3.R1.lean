import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1 of step Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.

The parent step `H3` is the checked `n = 13` case of the Erdős–Faber–Lovász reduction:
a complete linear space on `Fin 13` with a critical core, at least 14 blocks, at least 3
large blocks, all blocks of size at most 9, pairwise intersecting large blocks when there
are exactly 3, and at least one of five cardinality/structure regimes. This reduction
splits `H3` into four separately attackable steps, one per regime family:

- `H1`: block-count extremes, `L.card ≤ 32 ∨ 55 ≤ L.card`;
- `H2`: the large blocks cover few points,
  `((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11`;
- `H3`: a block of intermediate size exists, `∃ b ∈ L, 7 ≤ b.card`;
- `H4`: many large blocks, `20 ≤ (L.filter fun b => 3 ≤ b.card).card`.

(The two block-count extremes are grouped in one step because a reduction may declare
at most four hypotheses; they are also the two regimes governed by global counting.)

None of the regimes is discharged by the parent file's coloring lemmas:
`large_block_gap_le_three_colorable` needs a block of size `≥ 10` (excluded here),
`three_large_with_disjoint_colorable` needs two disjoint large blocks (excluded when
there are exactly 3), and `at_most_two_large_colorable` needs at most 2 large blocks.
Regimes H1 (at 55 blocks) and H2 are not vacuous: the Fano plane on 7 points, extended
by all remaining pairs as 2-point blocks, satisfies every hypothesis of the parent step
with 64 blocks whose large blocks cover 7 points. (Literature: Kirchweger–Peitl–Szeider,
SAT 2023, verify EFL at `n = 13` by SAT for block counts in `[13,32] ∪ [55,78]`; the
range `33 ≤ L.card ≤ 54` is not covered by their published computation. H1 is
mathematically settled by that result but unformalized in Lean — a formalization
obligation for their result, not a new mathematical claim; H2–H4 are not covered by
the SAT result and remain Lean obligations.) Each step is a genuine finite
structural problem; the counting identities `point_degree_plus_excess`,
`block_degree_eq_sum` and `pair_excess_and_slack` of the parent file are the expected
tools. The `main` theorem is the exact case split: the four hypotheses jointly recover
the parent step by disjunction elimination on its last hypothesis.
-/

-- Credit: @TanmayPatil-1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

open scoped Classical

/-- The `n = 13` critical case at the block-count extremes: `L.card ≤ 32` or
`55 ≤ L.card`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    (L.card ≤ 32 ∨ 55 ≤ L.card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The `n = 13` critical case where the large blocks cover at most 11 points. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The `n = 13` critical case with a block of size at least 7. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    (∃ b ∈ L, 7 ≤ b.card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The `n = 13` critical case with at least 20 large blocks. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    20 ≤ (L.filter fun b => 3 ≤ b.card).card →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hcore h14 hlarge h9 hmeet hdisj
  rcases hdisj with h | h | h | h | h
  · exact h1 L hsize hlin hcov hcore h14 hlarge h9 hmeet (Or.inl h)
  · exact h1 L hsize hlin hcov hcore h14 hlarge h9 hmeet (Or.inr h)
  · exact h2 L hsize hlin hcov hcore h14 hlarge h9 hmeet h
  · exact h3 L hsize hlin hcov hcore h14 hlarge h9 hmeet h
  · exact h4 L hsize hlin hcov hcore h14 hlarge h9 hmeet h

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
