import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1 of step
Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2 (`n = 13`, `|⋃ L₃| ≤ 11`).

Splits the `|⋃ L₃| ≤ 11` regime into four disjoint, clean sub-regimes by the
support size `w = ((L.filter fun b => 3 ≤ b.card).biUnion id).card` and maximum block size:
- `H1`: `w ≤ 9` (384 isomorphism classes on `Fin 9`, closed directly by finite certificate);
- `H2`: `w = 10` (5,250 isomorphism classes on `Fin 10`, closed via 4-way split);
- `H3`: `w = 11` with a block of size at least `6` (~357 isomorphism classes, closed directly);
- `H4`: `w = 11` with all blocks of size at most `5` (irreducible `n = 11` core).
-/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

open scoped Classical

/-- Critical `n = 13` linear spaces whose large blocks cover at most 9 points. -/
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
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 9 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical `n = 13` linear spaces whose large blocks cover exactly 10 points. -/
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
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical `n = 13` linear spaces whose large blocks cover exactly 11 points and contain a
block of size at least 6. -/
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
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 →
    (∃ b ∈ L, 6 ≤ b.card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical `n = 13` linear spaces whose large blocks cover exactly 11 points and all have
size at most 5. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hcore h14 hL3 hle9 h3meet hw
  by_cases hw9 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 9
  · exact h1 L hsize hlin hcov hcore h14 hL3 hle9 h3meet hw9
  · by_cases hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10
    · exact h2 L hsize hlin hcov hcore h14 hL3 hle9 h3meet hw10
    · have hw11 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 11 := by omega
      by_cases h6 : ∃ b ∈ L, 6 ≤ b.card
      · exact h3 L hsize hlin hcov hcore h14 hL3 hle9 h3meet hw11 h6
      · push Not at h6
        have hle5 : ∀ b ∈ L, b.card ≤ 5 := fun b hb => by have := h6 b hb; omega
        exact h4 L hsize hlin hcov hcore h14 hL3 hle5 h3meet hw11

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
