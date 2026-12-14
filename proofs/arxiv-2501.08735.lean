import OMAStatements.S_arxiv_2501_08735
import Mathlib

theorem OMA.lemL {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool)
    (hd : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (v : V) (S : Finset V) (hS : ∀ u ∈ S, G.Adj v u ∧ c u ≠ c v) : S.card ≤ d := by
  refine le_trans (Finset.card_le_card ?_) (hd v)
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hS u hu

theorem OMA.bichrom {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool)
    (hd : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (A : Finset V) (b1 b2 : V) (h1 : ∀ a ∈ A, G.Adj b1 a ∧ G.Adj b2 a)
    (hb : c b1 ≠ c b2) : A.card ≤ 2 * d := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun u => c u = c b1)
  have hx : (A.filter (fun u => c u = c b1)).card ≤ d := by
    apply OMA.lemL G d c hd b2
    intro u hu
    rw [Finset.mem_filter] at hu
    exact ⟨(h1 u hu.1).2, by rw [hu.2]; exact hb⟩
  have hy : (A.filter (fun u => ¬ c u = c b1)).card ≤ d := by
    apply OMA.lemL G d c hd b1
    intro u hu
    rw [Finset.mem_filter] at hu
    exact ⟨(h1 u hu.1).1, hu.2⟩
  omega

theorem OMA.bip {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool) (hd1 : 1 ≤ d)
    (hd : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (A B : Finset V) (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hA : 2 * d + 1 ≤ A.card) (hB : 2 * d ≤ B.card) :
    ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, c v = c w := by
  have mono : ∀ b1 ∈ B, ∀ b2 ∈ B, c b1 = c b2 := by
    intro b1 h1 b2 h2
    by_contra hne
    have := OMA.bichrom G d c hd A b1 b2
      (fun a ha => ⟨(hadj a ha b1 h1).symm, (hadj a ha b2 h2).symm⟩) hne
    omega
  have cross : ∀ a ∈ A, ∀ b ∈ B, c a = c b := by
    intro a ha b hb
    by_contra hne
    have : B.card ≤ d := by
      apply OMA.lemL G d c hd a
      intro u hu
      refine ⟨hadj a ha u hu, ?_⟩
      rw [mono u hu b hb]
      exact fun h => hne h.symm
    omega
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨b0, hb0⟩ := hBne
  have key : ∀ v ∈ A ∪ B, c v = c b0 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact cross v h b0 hb0
    · exact mono v h b0 hb0
  intro v hv w hw
  rw [key v hv, key w hw]

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd1 hcol
  obtain ⟨_, _, hd⟩ := hcol
  refine ⟨?_, ?_⟩
  · intro r K hr hK v hv w hw
    by_contra hne
    have hcard := hK.card_eq
    have hsplit := Finset.card_filter_add_card_filter_not (s := K) (fun u => c u = c v)
    have hx : (K.filter (fun u => c u = c v)).card ≤ d := by
      apply OMA.lemL G d c hd w
      intro u hu
      rw [Finset.mem_filter] at hu
      have hne' : w ≠ u := by
        intro h; subst h; exact hne hu.2.symm
      exact ⟨hK.isClique hw hu.1 hne', by rw [hu.2]; exact hne⟩
    have hy : (K.filter (fun u => ¬ c u = c v)).card ≤ d := by
      apply OMA.lemL G d c hd v
      intro u hu
      rw [Finset.mem_filter] at hu
      have hne' : v ≠ u := by
        intro h; subst h; exact hu.2 rfl
      exact ⟨hK.isClique hv hu.1 hne', hu.2⟩
    omega
  · intro r s A B _ hAr hBs hadj hmin hmax
    rcases le_total s r with h | h
    · rw [max_eq_left h] at hmax
      rw [min_eq_right h] at hmin
      exact OMA.bip G d c hd1 hd A B hadj (by omega) (by omega)
    · rw [max_eq_right h] at hmax
      rw [min_eq_left h] at hmin
      intro v hv w hw
      rw [Finset.union_comm] at hv hw
      exact OMA.bip G d c hd1 hd B A (fun b hb a ha => (hadj a ha b hb).symm) (by omega) (by omega)
        v hv w hw
