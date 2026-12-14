import OMAReductions.R_arxiv_2603_17434_R3
import Mathlib

-- For prime n, n | (a-1)(a+1) with 1 <= a < n forces a = 1 or a = n - 1, so A(n) has at most 2 elements.
theorem OMA.solution : OMA.R_arxiv_2603_17434_R3.H1 := by
  intro n hn
  have hsub : OMA.S_arxiv_2603_17434.setA n ⊆ ({1, n - 1} : Finset ℕ) := by
    intro a ha
    unfold OMA.S_arxiv_2603_17434.setA at ha
    rw [Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨h1, h2⟩, hdiv, _⟩ := ha
    have e : a ^ 2 - 1 = (a - 1) * (a + 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have : (k + 1) ^ 2 = k * (k + 1 + 1) + 1 := by ring
      omega
    rw [e] at hdiv
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (Nat.Prime.dvd_mul hn).mp hdiv with h | h
    · left
      have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
    · right
      have := Nat.le_of_dvd (by omega) h
      omega
  calc (OMA.S_arxiv_2603_17434.setA n).card ≤ ({1, n - 1} : Finset ℕ).card :=
        Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two
    _ ≤ 3 := by norm_num
