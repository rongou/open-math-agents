import OMAReductions.R_arxiv_2611_07082_R1

-- Credit: @longvvy

open OMA.S_arxiv_2611_07082

/-- Mantel's inequality applied to the subgraph induced by the chosen part. -/
private lemma triangleFree_edgesIn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (A : Finset (Fin n)) :
    4 * edgesIn G A ≤ A.card ^ 2 := by
  have hi : (G.induce (A : Set (Fin n))).CliqueFree (2 + 1) := by
    rw [SimpleGraph.cliqueFree_induce_iff]
    exact hG.cliqueFreeOn
  have he : edgesIn G A = (G.induce (A : Set (Fin n))).edgeFinset.card := by
    unfold edgesIn
    rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro e _
    simp only [Finset.subset_iff, Sym2.mem_toFinset]
  have ht := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hi
  have hc : Fintype.card ↥(A : Set (Fin n)) = A.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hz : (A.card % 2).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  simp only [hc, hz, Nat.reduceSub, mul_one, Nat.reduceMul, add_zero] at ht
  rw [he]
  omega

theorem OMA.solution : OMA.R_arxiv_2611_07082_R1.H1 := by
  intro ε hε
  refine ⟨44, ?_⟩
  intro n hn G _ _ _ hG
  -- Every part of size at most ⌈n/2⌉ works, including the larger part for odd n.
  have bound (B : Finset (Fin n)) (hB : 2 * B.card ≤ n + 1) :
      (edgesIn G B : ℝ) ≤ (425 / 6498 + ε) * n ^ 2 := by
    have h₁ : 16 * edgesIn G B ≤ (n + 1) ^ 2 := by
      calc
        _ ≤ (2 * B.card) ^ 2 := by nlinarith [triangleFree_edgesIn G hG B]
        _ ≤ _ := Nat.pow_le_pow_left hB 2
    have h₂ : 6498 * (n + 1) ^ 2 ≤ 425 * 16 * n ^ 2 := by
      nlinarith [Nat.mul_le_mul_right n hn]
    have h₃ : 6498 * edgesIn G B ≤ 425 * n ^ 2 := by linarith
    have h₄ : (6498 : ℝ) * edgesIn G B ≤ 425 * (n : ℝ) ^ 2 := by exact_mod_cast h₃
    linarith [mul_nonneg hε.le (sq_nonneg (n : ℝ))]
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq
    (show n / 2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
  have hs := Finset.card_add_card_compl A
  rw [Fintype.card_fin] at hs
  exact ⟨A, by omega, by omega, bound A (by omega), bound Aᶜ (by omega)⟩
