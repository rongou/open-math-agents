import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R1

open Manifold OMA.S_wp_quantum_unique_ergodicity_conjecture
open scoped ContDiff Manifold

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R1.H2 := by
  intro d e M _ _ _ _ _ embed hemb a ha ε hε
  let A : Subalgebra ℝ C(M, ℝ) :=
    { carrier := {f : C(M, ℝ) | ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ f}
      mul_mem' := fun {f g} hf hg => by
        change ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ (fun x => f x * g x)
        exact hf.mul hg
      one_mem' := by
        change ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ (fun _ => (1 : ℝ))
        exact contMDiff_const
      add_mem' := fun {f g} hf hg => by
        change ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ (fun x => f x + g x)
        exact hf.add hg
      zero_mem' := by
        change ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ (fun _ => (0 : ℝ))
        exact contMDiff_const
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        change ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ (fun _ => r • (1 : ℝ))
        exact contMDiff_const }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let L : Ambient e →L[ℝ] ℝ := innerSL ℝ (embed x - embed y)
    have hL : ContMDiff (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, ℝ)) ∞ (fun z => L (embed z)) :=
      L.contDiff.contMDiff.comp hemb.contMDiff
    let g : C(M, ℝ) := ⟨fun z => L (embed z), hL.continuous⟩
    refine ⟨(g : M → ℝ), ⟨g, hL, rfl⟩, ?_⟩
    intro heq
    have hsub : inner ℝ (embed x - embed y) (embed x - embed y) = 0 := by
      rw [inner_sub_right, sub_eq_zero]
      exact heq
    have hdiff : embed x - embed y = 0 := inner_self_eq_zero.mp hsub
    exact hxy (hemb.isEmbedding.injective (sub_eq_zero.mp hdiff))
  obtain ⟨⟨b, hb⟩, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep a ha ε hε
  refine ⟨b, hb, fun x => ?_⟩
  have hx := happrox x
  rw [Real.norm_eq_abs, abs_sub_comm] at hx
  exact hx
