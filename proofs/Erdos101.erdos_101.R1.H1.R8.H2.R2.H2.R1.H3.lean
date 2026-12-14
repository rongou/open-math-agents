import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2_H2_R1.H3 := by
  intro I _ _ V U v a hUV ha hU
  classical
  have key : ∀ q : I → ↥U, Matrix.det (fun i => v (q i).val : Matrix I I ℝ) = 0 := by
    intro q
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨a, ha, ?_⟩
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← hU (q i).val (q i).property]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  let f : (I → ↥U) → (I → ↥V) := fun q i => ⟨(q i).val, hUV (q i).property⟩
  have hf : Function.Injective f := by
    intro q1 q2 h
    funext i
    have := congrArg Subtype.val (congrFun h i)
    exact Subtype.ext this
  calc U.card ^ Fintype.card I = Fintype.card (I → ↥U) := by simp [Fintype.card_fun]
    _ = (Finset.univ.map ⟨f, hf⟩).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
      obtain ⟨q, rfl⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact key q
