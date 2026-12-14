import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1

open Erdos142

/-- Average the number of occupied positions over all affine samples. -/
def H1 : Prop :=
  ∀ (m K L t : ℕ) (A : Finset ℕ), 0 < m → A ⊆ Finset.range m →
    m ≤ K * A.card → 2 * K * t < L →
    let G := ((Finset.range m) ×ˢ (Finset.range m)).filter (fun s =>
      t < ((Finset.range L).filter (fun i => (s.1 + i * s.2) % m ∈ A)).card)
    m ^ 2 ≤ 2 * K * G.card

/-- An interval above the extremal threshold supplies the first two indices
of a progression whose modular image extends through two further terms. -/
def H2 : Prop :=
  ∀ (m L x y : ℕ) (A : Finset ℕ),
    r 4 L < ((Finset.range L).filter (fun i => (x + i * y) % m ∈ A)).card →
    ∃ i j : ℕ, i < j ∧ j < L ∧
      let a := (x + i * y) % m
      let b := (x + j * y) % m
      a ∈ A ∧ b ∈ A ∧ ∃ c ∈ A, ∃ d ∈ A,
        Nat.ModEq m (a + c) (2 * b) ∧ Nat.ModEq m (b + d) (2 * c)

/-- Two prescribed sample positions fix a linear congruence on the slope.
Summing its multiplicity over ordered positions costs at most L cubed. -/
def H3 : Prop :=
  ∀ (m L : ℕ) (G P : Finset (ℕ × ℕ)), 0 < m → L ≤ m →
    G ⊆ (Finset.range m) ×ˢ (Finset.range m) →
    (∀ s ∈ G, ∃ i j : ℕ, i < j ∧ j < L ∧
      ((s.1 + i * s.2) % m, (s.1 + j * s.2) % m) ∈ P) →
    G.card ≤ L ^ 3 * P.card

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1.H2 := by
  intro hav hext hmult n K L A
  dsimp only
  intro hn hL hA hd ht
  let m := 2 ^ n
  have hm : 0 < m := by dsimp [m]; positivity
  let G := ((Finset.range m) ×ˢ (Finset.range m)).filter (fun s =>
    r 4 L < ((Finset.range L).filter (fun i => (s.1 + i * s.2) % m ∈ A)).card)
  let P := (A ×ˢ A).filter (fun p => ∃ c ∈ A, ∃ d ∈ A,
    Nat.ModEq m (p.1 + c) (2 * p.2) ∧ Nat.ModEq m (p.2 + d) (2 * c))
  have hg : m ^ 2 ≤ 2 * K * G.card := hav m K L _ A hm hA hd ht
  have hp : G.card ≤ L ^ 3 * P.card := by
    apply hmult m L G P hm hL (Finset.filter_subset _ _)
    intro s hs
    obtain ⟨i, j, hij, hj, ha, hb, hw⟩ :=
      hext m L s.1 s.2 A (Finset.mem_filter.mp hs).2
    exact ⟨i, j, hij, hj, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hw⟩⟩
  change m ^ 2 ≤ (4 * K * L ^ 3) * P.card
  calc
    _ ≤ 2 * K * (L ^ 3 * P.card) := hg.trans (Nat.mul_le_mul_left _ hp)
    _ ≤ _ := by
      rw [← Nat.mul_assoc]
      gcongr <;> decide

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R2_H1_R1_H2_R1
