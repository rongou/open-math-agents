import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R5.H2.R4.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R4.H2.R2.H3.R1
-- H1 := a dense rectangle family forces a subfamily of E with all vertex degrees >= delta n.
-- Proof: delta = eta/8. Rectangles inject into pairs of (e 0, e 3)-projections of E, so the
-- projection M satisfies eta n^4 <= |M|^2 <= |M| n^2, hence |E| >= |M| >= eta n^2. Then prune by
-- strong induction: delete a whole coordinate class of size < delta n; the number K of occupied
-- (coordinate, value) classes drops by one, so delta n K < |G| persists, starting from K <= 4n.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101E1Q

lemma pruneC {ι β : Type} [Fintype ι] [DecidableEq β] (t : ℝ) (ht : 0 ≤ t) :
    ∀ (k : ℕ) (G : Finset (ι → β)), G.card = k →
    t * (∑ i, (G.image (fun g => g i)).card : ℕ) < G.card →
    ∃ G' ⊆ G, G'.Nonempty ∧ ∀ e ∈ G', ∀ i, t ≤ (G'.filter (fun g => g i = e i)).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G hk hlt
    by_cases hall : ∀ e ∈ G, ∀ i, t ≤ (G.filter (fun g => g i = e i)).card
    · refine ⟨G, subset_rfl, ?_, hall⟩
      rw [← Finset.card_pos]
      have : (0 : ℝ) ≤ t * (∑ i, (G.image (fun g => g i)).card : ℕ) := by positivity
      exact_mod_cast this.trans_lt hlt
    · push_neg at hall
      obtain ⟨e, he, i, hlow⟩ := hall
      let C := G.filter (fun g => g i = e i)
      let G' := G.filter (fun g => ¬ g i = e i)
      have hsplit : C.card + G'.card = G.card := Finset.card_filter_add_card_filter_not _
      have heC : e ∈ C := Finset.mem_filter.2 ⟨he, rfl⟩
      have hCpos : 0 < C.card := Finset.card_pos.2 ⟨e, heC⟩
      have hK : (∑ j, (G'.image (fun g => g j)).card) < ∑ j, (G.image (fun g => g j)).card := by
        apply Finset.sum_lt_sum
        · intro j _
          exact Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
        · refine ⟨i, Finset.mem_univ _, Finset.card_lt_card ?_⟩
          rw [Finset.ssubset_iff_of_subset (Finset.image_subset_image (Finset.filter_subset _ _))]
          refine ⟨e i, Finset.mem_image_of_mem _ he, ?_⟩
          intro hm
          obtain ⟨g, hg, hgi⟩ := Finset.mem_image.1 hm
          exact (Finset.mem_filter.1 hg).2 hgi
      have hlt' : t * (∑ j, (G'.image (fun g => g j)).card : ℕ) < G'.card := by
        have h1 : ((∑ j, (G'.image (fun g => g j)).card : ℕ) : ℝ) + 1 ≤
            ((∑ j, (G.image (fun g => g j)).card : ℕ) : ℝ) := by exact_mod_cast hK
        have h2 : (C.card : ℝ) + G'.card = G.card := by exact_mod_cast hsplit
        have h3 : t * ((∑ j, (G'.image (fun g => g j)).card : ℕ) : ℝ) + t ≤
            t * ((∑ j, (G.image (fun g => g j)).card : ℕ) : ℝ) := by nlinarith
        change (C.card : ℝ) < t at hlow
        linarith
      obtain ⟨G'', hG'', hne, hdeg⟩ := ih G'.card (by omega) G' rfl hlt'
      exact ⟨G'', hG''.trans (Finset.filter_subset _ _), hne, hdeg⟩

end OMA.E101E1Q

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2_H3_R1.H1 := by
  intro η hη
  refine ⟨η / 8, by positivity, ?_⟩
  intro n hn S hS E hE Q hQ hQc
  let M := E.image (fun e => (e 0, e 3))
  have hQM : Q.card ≤ (M ×ˢ M).card := by
    refine Finset.card_le_card_of_injOn
      (fun t => ((t.1 0, t.2 0), (t.1 1, t.2 1))) ?_ ?_
    · intro t ht
      obtain ⟨e, he, h0, h3⟩ := hQ t ht 0 0
      obtain ⟨e', he', h0', h3'⟩ := hQ t ht 1 1
      refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨e, he, ?_⟩, Finset.mem_image.2 ⟨e', he', ?_⟩⟩
      · rw [h0, h3]
      · rw [h0', h3']
    · intro t _ t' _ htt
      simp only [Prod.mk.injEq] at htt
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := htt
      have e1 : t.1 = t'.1 := by
        funext k; fin_cases k
        · exact h1
        · exact h3
      have e2 : t.2 = t'.2 := by
        funext k; fin_cases k
        · exact h2
        · exact h4
      exact Prod.ext e1 e2
  rw [Finset.card_product] at hQM
  have hMn : M.card ≤ n * n := by
    have hsub : M ⊆ S 0 ×ˢ S 3 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨hE e he 0, hE e he 3⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hS 0) (hS 3)
  have hME : M.card ≤ E.card := Finset.card_image_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hEbig : η * (n : ℝ) ^ 2 ≤ E.card := by
    have q1 : (Q.card : ℝ) ≤ (M.card : ℝ) * M.card := by exact_mod_cast hQM
    have q2 : (M.card : ℝ) ≤ (n : ℝ) * n := by exact_mod_cast hMn
    have q3 : (M.card : ℝ) ≤ E.card := by exact_mod_cast hME
    have q4 : 0 ≤ (M.card : ℝ) := Nat.cast_nonneg _
    have q5 : η * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 ≤ M.card * (n : ℝ) ^ 2 := by nlinarith
    have q6 : η * (n : ℝ) ^ 2 ≤ M.card := le_of_mul_le_mul_right q5 (by positivity)
    linarith
  have hKle : (∑ i, (E.image (fun g => g i)).card : ℕ) ≤ 4 * n := by
    calc (∑ i, (E.image (fun g => g i)).card : ℕ) ≤ ∑ _i : Fin 4, n := by
          apply Finset.sum_le_sum
          intro i _
          refine (Finset.card_le_card ?_).trans (hS i)
          intro x hx
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
          exact hE e he i
      _ = 4 * n := by simp
  have hK : ((∑ i, (E.image (fun g => g i)).card : ℕ) : ℝ) ≤ 4 * n := by exact_mod_cast hKle
  have hlt : η / 8 * (n : ℝ) * ((∑ i, (E.image (fun g => g i)).card : ℕ) : ℝ) < E.card := by
    have : η / 8 * (n : ℝ) * ((∑ i, (E.image (fun g => g i)).card : ℕ) : ℝ) ≤
        η / 8 * (n : ℝ) * (4 * n) := by gcongr
    have e : η / 8 * (n : ℝ) * (4 * n) = η * (n : ℝ) ^ 2 / 2 := by ring
    have hp : 0 < η * (n : ℝ) ^ 2 := by positivity
    linarith
  exact OMA.E101E1Q.pruneC (η / 8 * n) (by positivity) E.card E rfl hlt
