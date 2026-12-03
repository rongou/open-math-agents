import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Reduction Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1 of step
Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2 (`n = 13`, `|⋃ L₃| = 10`).

Splits the 5,250 isomorphism classes of `Fin 10` linear spaces (embedded in `Fin 13` with
three pure-2-edge vertices) into four bounded sub-families, each fitting cleanly inside a
single kernel-verified certificate under the 512 KiB OMA limit:
- `H1`: all blocks have size at most `3` (1,680 classes);
- `H2`: maximum block size `4` with a unique `4`-block (2,100 classes);
- `H3`: maximum block size `4` with at least two `4`-blocks (1,138 classes);
- `H4`: at least one block of size `≥ 5` (331 classes).
-/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

open scoped Classical

/-- Critical `n = 13` linear spaces with `|⋃ L₃| = 10` and all blocks of size at most 3. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 3) →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical `n = 13` linear spaces with `|⋃ L₃| = 10`, all blocks of size at most 4,
and a unique 4-block. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 4) →
    (L.filter fun b => b.card = 4).card = 1 →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical `n = 13` linear spaces with `|⋃ L₃| = 10`, all blocks of size at most 4,
and at least two 4-blocks. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 4) →
    2 ≤ (L.filter fun b => b.card = 4).card →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical `n = 13` linear spaces with `|⋃ L₃| = 10` and a block of size at least 5. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    (∃ b ∈ L, 5 ≤ b.card) →
    ((L.filter fun b => 3 ≤ b.card).card = 3 →
      ∀ a ∈ L.filter (fun b => 3 ≤ b.card), ∀ b ∈ L.filter (fun b => 3 ≤ b.card),
        (a ∩ b).Nonempty) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L hsize hlin hcov hcore h14 hL3 hle9 h3meet hw10
  by_cases h5 : ∃ b ∈ L, 5 ≤ b.card
  · exact h4 L hsize hlin hcov hcore h14 hL3 hle9 h5 h3meet hw10
  · push Not at h5
    have hle4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by have := h5 b hb; omega
    by_cases h4zero : (L.filter fun b => b.card = 4).card = 0
    · have hle3 : ∀ b ∈ L, b.card ≤ 3 := by
        intro b hb
        have hb4 := hle4 b hb
        by_contra hgt
        have hb_eq : b.card = 4 := by omega
        have hpos : 0 < (L.filter fun b => b.card = 4).card :=
          Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hb_eq⟩⟩
        omega
      exact h1 L hsize hlin hcov hcore h14 hL3 hle3 h3meet hw10
    · by_cases h4one : (L.filter fun b => b.card = 4).card = 1
      · exact h2 L hsize hlin hcov hcore h14 hL3 hle4 h4one h3meet hw10
      · have h4ge2 : 2 ≤ (L.filter fun b => b.card = 4).card := by omega
        exact h3 L hsize hlin hcov hcore h14 hL3 hle4 h4ge2 h3meet hw10

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
