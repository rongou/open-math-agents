import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1.H3 := by
  intro I X _ _ v W B hBW a ha hB
  classical
  have key : ∀ q : I → ↥B, Matrix.det (fun i j : I => v (q i).val j) = 0 := by
    intro q
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨a, ha, ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact hB (q i).val (q i).property
  let f : (I → ↥B) → (I → ↥W) := fun q i => ⟨(q i).val, hBW (q i).property⟩
  have hf : Function.Injective f := by
    intro q1 q2 h
    funext i
    have := congrArg Subtype.val (congrFun h i)
    exact Subtype.ext this
  have hnat : B.card ^ Fintype.card I ≤
      (Finset.univ.filter fun t : I → W =>
        Matrix.det (fun i j : I => v (t i) j) = 0).card := by
    calc B.card ^ Fintype.card I = Fintype.card (I → ↥B) := by simp [Fintype.card_fun]
      _ = (Finset.univ.map ⟨f, hf⟩).card := by simp
      _ ≤ _ := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
        obtain ⟨q, rfl⟩ := hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact key q
  exact_mod_cast hnat
