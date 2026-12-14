import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2.R1.H1`

Closed embeddings into a compact Hausdorff space inherit `T2Space` and `CompactSpace`, homotopy
equivalences into a simply connected space inherit `SimplyConnectedSpace`, and any product
homeomorphism `Ψ : W ≃ₜ A × I` sending `range i` onto `A × {0}` induces a continuous bijection
`g a = (Ψ (i a)).1` from compact `A` onto Hausdorff `A`, hence a self-homeomorphism `h : A ≃ₜ A`
whose inverse normalizes `Φ := Ψ.trans (h.symm.prodCongr (Homeomorph.refl I))`.
-/

open Set Topology
open scoped ContinuousMap unitInterval Topology

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1.H1 := by
  intro A B W _ _ _ _ _ _ i j hi hj ⟨ei, _⟩ ⟨ej, _⟩
  have hT2A : T2Space A := hi.isEmbedding.t2Space
  have hCmpA : CompactSpace A := hi.compactSpace
  have hSCA : SimplyConnectedSpace A := ei.simplyConnectedSpace
  have hT2B : T2Space B := hj.isEmbedding.t2Space
  have hCmpB : CompactSpace B := hj.compactSpace
  have hSCB : SimplyConnectedSpace B := ej.simplyConnectedSpace
  refine ⟨hT2A, hCmpA, hSCA, hT2B, hCmpB, hSCB, ?_⟩
  intro Ψ hΨi hΨj
  have hsnd : ∀ a : A, (Ψ (i a)).2 = 0 := by
    intro a
    have hmem : Ψ (i a) ∈ Ψ '' range i := ⟨i a, ⟨a, rfl⟩, rfl⟩
    rw [hΨi] at hmem
    exact hmem.2
  let g : A → A := fun a => (Ψ (i a)).1
  have hg_cont : Continuous g := continuous_fst.comp (Ψ.continuous.comp hi.continuous)
  have hg_inj : Function.Injective g := by
    intro a₁ a₂ h
    exact hi.injective (Ψ.injective (Prod.ext h ((hsnd a₁).trans (hsnd a₂).symm)))
  have hg_surj : Function.Surjective g := by
    intro a
    have hmem : ((a, 0) : A × I) ∈ Ψ '' range i := by
      rw [hΨi]
      exact ⟨mem_univ a, rfl⟩
    obtain ⟨w, ⟨a₀, rfl⟩, hw⟩ := hmem
    exact ⟨a₀, congrArg Prod.fst hw⟩
  let h : A ≃ₜ A :=
    @Continuous.homeoOfEquivCompactToT2 A A _ _ _ _ (Equiv.ofBijective g ⟨hg_inj, hg_surj⟩) hg_cont
  let Φ : W ≃ₜ A × I := Ψ.trans (h.symm.prodCongr (Homeomorph.refl I))
  refine ⟨Φ, ?_, ?_⟩
  · intro a
    show (h.symm (Ψ (i a)).1, (Ψ (i a)).2) = (a, 0)
    have hga : h a = (Ψ (i a)).1 := rfl
    rw [← hga, h.symm_apply_apply a, hsnd a]
  · ext ⟨a, t⟩
    simp only [mem_image, mem_range, mem_prod, mem_univ, mem_singleton_iff, true_and]
    constructor
    · rintro ⟨w, ⟨b, rfl⟩, hw⟩
      have hmem : Ψ (j b) ∈ Ψ '' range j := ⟨j b, ⟨b, rfl⟩, rfl⟩
      rw [hΨj] at hmem
      have ht : (Ψ (j b)).2 = 1 := hmem.2
      have h2 : (Ψ (j b)).2 = t := congrArg Prod.snd hw
      exact h2.symm.trans ht
    · intro ht
      subst ht
      have hmem : ((h a, 1) : A × I) ∈ Ψ '' range j := by
        rw [hΨj]
        exact ⟨mem_univ _, rfl⟩
      obtain ⟨w, ⟨b, rfl⟩, hw⟩ := hmem
      refine ⟨j b, ⟨b, rfl⟩, ?_⟩
      show (h.symm (Ψ (j b)).1, (Ψ (j b)).2) = (a, 1)
      rw [hw]
      exact Prod.ext (h.symm_apply_apply a) rfl
