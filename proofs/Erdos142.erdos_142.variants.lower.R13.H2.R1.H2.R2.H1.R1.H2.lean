import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1
def _oma_src_stmt : Prop := ∀ N q : ℕ, ∀ c : ℕ → Fin q, ∃ t : Fin q,
    N ≤ q * ((Finset.Icc 1 N).filter (fun x => c x = t)).card




/-! A largest color class contains at least the average share of the interval. -/

theorem oma_aux_481771467f : _oma_src_stmt := by
  intro N q c
  let count (t : Fin q) := ((Finset.Icc 1 N).filter (fun x => c x = t)).card
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ count
    ⟨c 0, Finset.mem_univ _⟩
  refine ⟨t, ?_⟩
  calc
    N = (Finset.Icc 1 N).card := by simp
    _ = ∑ u : Fin q, count u :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _u : Fin q, count t := Finset.sum_le_sum ht
    _ = q * count t := by simp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1.H2]
  intros
  have aux2 := oma_aux_481771467f
  dsimp only [_oma_src_stmt] at aux2
  apply aux2
  all_goals assumption
