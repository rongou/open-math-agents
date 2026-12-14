import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Split `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H1` (`8 ≤ n ≤ 10`) into four bounded finite families:
- `H1`: orders `n = 8` and `n = 9`;
- `H2`: order `n = 10` with all blocks of size at most `3`;
- `H3`: order `n = 10` with maximum block size `4` and a unique `4`-block;
- `H4`: order `n = 10` with at least two `4`-blocks or a block of size `5` or `6`.
-/

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open scoped Classical

/-- Critical linear spaces on 8 or 9 points. -/
def H1 : Prop := ∀ (n : ℕ) (L : Finset (Finset (Fin n))),
    (n = 8 ∨ n = 9) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    n < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card + 4 ≤ n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical linear spaces on 10 points with all blocks of size at most 3. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 10 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    10 < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 3) →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical linear spaces on 10 points with maximum block size 4 and a unique 4-block. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 10 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    10 < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 4) →
    (L.filter fun b => b.card = 4).card = 1 →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Critical linear spaces on 10 points with blocks of size at most 6 and either at least
two 4-blocks or a block of size 5 or 6. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 10))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 10, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 10 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    10 < L.card →
    3 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 6) →
    (((∀ b ∈ L, b.card ≤ 4) ∧ 2 ≤ (L.filter fun b => b.card = 4).card) ∨
      ∃ b ∈ L, 5 ≤ b.card) →
    ∃ c : L → Fin 10, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n L h8 h10 hsize hlin hcov hcore hgt hL3 hgap _
  by_cases hn10 : n = 10
  · subst hn10
    have hle6 : ∀ b ∈ L, b.card ≤ 6 := fun b hb => by have := hgap b hb; omega
    by_cases h5 : ∃ b ∈ L, 5 ≤ b.card
    · exact h4 L hsize hlin hcov hcore hgt hL3 hle6 (Or.inr h5)
    · push Not at h5
      have hle4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by have := h5 b hb; omega
      by_cases h4zero : (L.filter fun b => b.card = 4).card = 0
      · have hle3 : ∀ b ∈ L, b.card ≤ 3 := by
          intro b hb
          have hb4 := hle4 b hb
          by_contra hgt3
          have hbe4 : b.card = 4 := by omega
          have hpos : 0 < (L.filter fun b => b.card = 4).card :=
            Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbe4⟩⟩
          omega
        exact h2 L hsize hlin hcov hcore hgt hL3 hle3
      · by_cases h4one : (L.filter fun b => b.card = 4).card = 1
        · exact h3 L hsize hlin hcov hcore hgt hL3 hle4 h4one
        · exact h4 L hsize hlin hcov hcore hgt hL3 hle6 (Or.inl ⟨hle4, by omega⟩)
  · exact h1 n L (by omega) hsize hlin hcov hcore hgt hL3 hgap

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
