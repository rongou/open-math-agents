import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3
-- Credit: @Oceanswave

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H1_R3.H2 := by
  intro δ hδ S T hTS _ F I hIcard hI
  refine ⟨I.image Prod.snd, ?_, ?_⟩
  · have hfib : ∀ L ∈ I.image Prod.snd, (I.filter (fun e => e.2 = L)).card ≤ 4 := by
      intro L hL
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp hL
      have hL4 : e₀.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) := (hI e₀ he₀).2.2.1
      have hS4 : (S.filter (fun x => x ∈ e₀.2)).card = 4 := by
        have he : ((S.filter (fun x => x ∈ e₀.2) : Finset ℝ²) : Set ℝ²) = (e₀.2 : Set ℝ²) ∩ S := by
          ext x; simp [and_comm]
        rw [← Set.ncard_coe_finset, he]
        exact hL4.2
      rw [← hS4]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro e he
        obtain ⟨heI, heL⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨hTS (hI e heI).1, heL ▸ (hI e heI).2.1⟩
      · intro e₁ he₁ e₂ he₂ hf
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        exact Prod.ext hf (h1.trans h2.symm)
    have hI_le : I.card ≤ 4 * (I.image Prod.snd).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun e he => Finset.mem_image_of_mem Prod.snd he)]
      calc ∑ L ∈ I.image Prod.snd, (I.filter (fun e => e.2 = L)).card
          ≤ ∑ _L ∈ I.image Prod.snd, 4 := Finset.sum_le_sum hfib
        _ = 4 * (I.image Prod.snd).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hI_real : (I.card : ℝ) ≤ 4 * ((I.image Prod.snd).card : ℝ) := by exact_mod_cast hI_le
    linarith
  · intro L hL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨he1, he2, hL4, hF2⟩ := hI e he
    exact ⟨hL4, hF2, e.1, he1, he2⟩
