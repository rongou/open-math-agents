import OMAStatements.S_arxiv_2207_01448

-- Problem: arXiv 2207.01448, Theorem 3 (binary Enots Wolley sequence)
-- Credit: @yhay81
-- Proof: if k never occurs, minimality gives 0 < a i < k for every i in S, and a is injective,
-- so S.card <= k - 1 < k, a contradiction (pigeonhole).

open OMA.S_arxiv_2207_01448 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_01448.main := by
  intro a ha k hk S hS hc
  by_contra! hne
  obtain ⟨_, _, hinj, hpos, _, hmin⟩ := ha
  have hmaps : ∀ i ∈ S, a i ∈ Ico 1 k := by
    intro i hi
    have h1 := hmin i k (hc i hi) (fun j _ => hne j)
    have h2 := hpos i
    have h3 := hne i
    rw [mem_Ico]
    omega
  have := card_le_card_of_injOn a hmaps (fun x _ y _ h => hinj h)
  simp at this
  omega
