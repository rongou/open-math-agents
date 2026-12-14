import OMAStatements.S_arxiv_2503_08406

/-!
# Reduction of the 2-resilient 3-uniform hypergraph conjecture via the Erdős–Lovász s = 1 case

Credit: @bigdegenenergy

We decompose Conjecture 1.4 of arXiv:2503.08406 by isolating:
- the degenerate matching-number `s = 0` regime and small vertex-count regime `n ≤ 3s + 2`
  (proved directly here),
- `H1`: the classical Erdős–Lovász (1975) theorem corresponding to `s = 1`, stating that every
  intersecting 3-uniform hypergraph with covering number at least 3 (every set of at most 2
  vertices is avoided by at least one edge) has at most `10 = C(5, 3)` edges, and
- `H2`: the remaining open conjecture for matching number `s ≥ 2` on `n ≥ 3s + 3` vertices.
-/

namespace OMA.R_arxiv_2503_08406_R2

private lemma edges_card_le_choose {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) :
    edges.card ≤ n.choose 3 := by
  have hsub : edges ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  calc
    edges.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 3).card :=
      Finset.card_le_card hsub
    _ = n.choose 3 := by simp

private lemma matching_zero_empty {n : ℕ} (edges : Finset (Finset (Fin n)))
    (hmatch : OMA.S_arxiv_2503_08406.HasMatchingNumber edges 0) :
    edges = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hm : OMA.S_arxiv_2503_08406.IsMatching edges {e} := by
    refine ⟨Finset.singleton_subset_iff.mpr he, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  have h1 : 1 ∈ {m : ℕ | ∃ matching,
      OMA.S_arxiv_2503_08406.IsMatching edges matching ∧ matching.card = m} :=
    ⟨{e}, hm, Finset.card_singleton e⟩
  have hle := hmatch.2 h1
  omega

private lemma matching_one_intersecting {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hmatch : OMA.S_arxiv_2503_08406.HasMatchingNumber edges 1) :
    ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f := by
  intro e he f hf hdisj
  have hne : e ≠ f := by
    rintro rfl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h3 e he]; omega)
    exact Finset.disjoint_left.mp hdisj hx hx
  have hm : OMA.S_arxiv_2503_08406.IsMatching edges {e, f} := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hab
  have h2 : 2 ∈ {m : ℕ | ∃ matching,
      OMA.S_arxiv_2503_08406.IsMatching edges matching ∧ matching.card = m} :=
    ⟨{e, f}, hm, Finset.card_pair hne⟩
  have hle := hmatch.2 h2
  omega

private lemma resilient_one_avoid_two {n : ℕ} (edges : Finset (Finset (Fin n)))
    (hres : OMA.S_arxiv_2503_08406.IsResilient edges 1) :
    ∀ deleted : Finset (Fin n), deleted.card ≤ 2 → ∃ e ∈ edges, Disjoint e deleted := by
  intro deleted hdel
  obtain ⟨matching, hmatch, hcard, havoid⟩ := hres deleted hdel
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard
  exact ⟨e, hmatch.1 (Finset.mem_singleton_self e), havoid e (Finset.mem_singleton_self e)⟩

def H1 : Prop :=
  ∀ (n : ℕ) (edges : Finset (Finset (Fin n))),
    (∀ e ∈ edges, e.card = 3) →
    (∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f) →
    (∀ deleted : Finset (Fin n), deleted.card ≤ 2 → ∃ e ∈ edges, Disjoint e deleted) →
    edges.card ≤ 10

def H2 : Prop :=
  ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
    2 ≤ s →
    3 * s + 3 ≤ n →
    (∀ e ∈ edges, e.card = 3) →
    OMA.S_arxiv_2503_08406.HasMatchingNumber edges s →
    OMA.S_arxiv_2503_08406.IsResilient edges s →
    edges.card ≤ (3 * s + 2).choose 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2503_08406.main := by
  intro h1 h2 n s edges h3 hmatch hres
  by_cases hs0 : s = 0
  · subst hs0
    have hemp := matching_zero_empty edges hmatch
    simp [hemp]
  · by_cases hn : n ≤ 3 * s + 2
    · exact le_trans (edges_card_le_choose edges h3) (Nat.choose_le_choose 3 hn)
    · by_cases hs1 : s = 1
      · subst hs1
        have hchoose : (3 * 1 + 2).choose 3 = 10 := by decide
        rw [hchoose]
        exact h1 n edges h3
          (matching_one_intersecting edges h3 hmatch)
          (resilient_one_avoid_two edges hres)
      · exact h2 n s edges (by omega) (by omega) h3 hmatch hres

end OMA.R_arxiv_2503_08406_R2
