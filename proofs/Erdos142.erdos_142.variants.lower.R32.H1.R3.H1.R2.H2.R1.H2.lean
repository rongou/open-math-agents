import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R32.H1.R3.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R32.H1.R3.H1.R2.H2.R1
-- Credit: @MatEE404
-- H2 := for 0 not in D, twice the number of (a, d) in A x D with a + d, a + 2d in A is at most
-- |A| (|A| - 1).
-- Proof: (a, d) -> {a, a + d} is an injective map into the 2-element subsets of A (d > 0, so a is
-- the smaller element and d the gap), and there are |A| (|A| - 1) / 2 of those.

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H2_R1.H2 := by
  intro A D hD
  have hpos : ∀ p ∈ (A ×ˢ D).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A),
      p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.2 ≠ 0 := by
    intro p hp
    obtain ⟨hpAD, h1, _⟩ := mem_filter.mp hp
    obtain ⟨ha, hd⟩ := mem_product.mp hpAD
    exact ⟨ha, h1, fun h => hD (h ▸ hd)⟩
  have hinj : ((A ×ˢ D).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card
      ≤ (A.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun p => ({p.1, p.1 + p.2} : Finset ℕ))
    · intro p hp
      obtain ⟨ha, h1, hd0⟩ := hpos p hp
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ha
        · rw [mem_singleton.mp hx]
          exact h1
      · rw [card_pair]
        omega
    · intro p hp q hq h
      obtain ⟨-, -, hp0⟩ := hpos p hp
      obtain ⟨-, -, hq0⟩ := hpos q hq
      simp only at h
      have h1 : p.1 ∈ ({p.1, p.1 + p.2} : Finset ℕ) := by simp
      have h2 : p.1 + p.2 ∈ ({p.1, p.1 + p.2} : Finset ℕ) := by simp
      have h3 : q.1 ∈ ({q.1, q.1 + q.2} : Finset ℕ) := by simp
      have h4 : q.1 + q.2 ∈ ({q.1, q.1 + q.2} : Finset ℕ) := by simp
      rw [h] at h1 h2
      rw [← h] at h3 h4
      simp only [mem_insert, mem_singleton] at h1 h2 h3 h4
      ext <;> omega
  rw [card_powersetCard, Nat.choose_two_right] at hinj
  generalize A.card * (A.card - 1) = m at *
  omega
