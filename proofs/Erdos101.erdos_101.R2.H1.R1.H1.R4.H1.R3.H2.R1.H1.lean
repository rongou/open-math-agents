import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R4.H1.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R4.H1.R3.H2.R1
-- Credit: @MatEE404
-- H1 := pruning: there are V in W and E in D with |E| >= |D| - t|W|, every edge of E incident only
-- to points of V, and every point of V incident to at least t edges of E.
-- Proof: strong induction on W. If every point has degree at least t, keep everything. Otherwise
-- delete a point p0 of degree below t together with its incident edges; fewer than t edges are
-- lost while |W| drops by one, and the induction hypothesis finishes.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4_H1_R3_H2_R1.H1 := by
  classical
  intro W D I t ht
  induction W using Finset.strongInduction generalizing D with
  | H W ih =>
    by_cases hall : ∀ p ∈ W, t ≤ ((D.filter fun u => I u p).card : ℝ)
    · refine ⟨W, subset_rfl, D, subset_rfl, ?_, fun u _ p hp _ => hp, hall⟩
      have : (0 : ℝ) ≤ t * W.card := by positivity
      linarith
    · push_neg at hall
      obtain ⟨p0, hp0, hlow⟩ := hall
      obtain ⟨V, hV, E, hE, hcard, hclose, hdeg⟩ :=
        ih (W.erase p0) (Finset.erase_ssubset hp0) (D.filter fun u => ¬ I u p0)
      refine ⟨V, hV.trans (Finset.erase_subset _ _), E, hE.trans (Finset.filter_subset _ _), ?_, ?_,
        hdeg⟩
      · have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun u => I u p0)
        have hW := Finset.card_erase_of_mem hp0
        have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨p0, hp0⟩
        have h1 : (D.card : ℝ) = ((D.filter (fun u => I u p0)).card : ℝ) +
            ((D.filter fun u => ¬ I u p0).card : ℝ) := by exact_mod_cast hsplit.symm
        have h2 : ((W.erase p0).card : ℝ) = (W.card : ℝ) - 1 := by
          rw [hW, Nat.cast_sub hWpos, Nat.cast_one]
        rw [h2] at hcard
        nlinarith
      · intro u hu p hp hI
        by_cases hpp : p = p0
        · subst hpp
          exact absurd hI (Finset.mem_filter.1 (hE hu)).2
        · exact hclose u hu p (Finset.mem_erase.2 ⟨hpp, hp⟩) hI
