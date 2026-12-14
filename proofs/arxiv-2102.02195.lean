import OMAStatements.S_arxiv_2102_02195

open OMA.S_arxiv_2102_02195

open Set Function
open scoped Manifold ContDiff

namespace OMA.P_arxiv_2102_02195

theorem key {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (g : M → M) (hg : Continuous g)
    (hd : Dense {x | IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω g x}) :
    ∀ k : ℕ, ∃ V : Set M, IsOpen V ∧ Dense V ∧
      ∀ x ∈ V, IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω (g^[k + 1]) x := by
  set L := {x | IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω g x} with hL
  have hLo : IsOpen L := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨Φ, hxs, heq⟩ := hx
    exact ⟨Φ.source, fun y hy => ⟨Φ, hy, heq⟩, Φ.open_source, hxs⟩
  intro k
  induction k with
  | zero => exact ⟨L, hLo, hd, fun x hx => by rw [Function.iterate_one]; exact hx⟩
  | succ k ih =>
    obtain ⟨V, hVo, hVd, hV⟩ := ih
    refine ⟨L ∩ g ⁻¹' V, hLo.inter (hVo.preimage hg), ?_, ?_⟩
    · rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨x0, hx0U, hx0L⟩ := dense_iff_inter_open.1 hd U hU hUne
      obtain ⟨Φ, hx0s, heq⟩ := hx0L
      have ho : IsOpen (Φ.toOpenPartialHomeomorph '' (Φ.toOpenPartialHomeomorph.source ∩ U)) :=
        Φ.toOpenPartialHomeomorph.isOpen_image_source_inter hU
      have hne : (Φ.toOpenPartialHomeomorph ''
          (Φ.toOpenPartialHomeomorph.source ∩ U)).Nonempty :=
        ⟨Φ.toOpenPartialHomeomorph x0, x0, ⟨hx0s, hx0U⟩, rfl⟩
      obtain ⟨y, ⟨z, ⟨hzs, hzU⟩, rfl⟩, hyV⟩ := dense_iff_inter_open.1 hVd _ ho hne
      refine ⟨z, hzU, ⟨Φ, hzs, heq⟩, ?_⟩
      show g z ∈ V
      rw [heq hzs]
      exact hyV
    · intro x ⟨hxL, hxV⟩
      have h1 : IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω g x := hxL
      have h2 := IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, E)) (P := M) h1 (hV (g x) hxV)
      rw [Function.iterate_succ]
      exact h2

end OMA.P_arxiv_2102_02195

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_02195.main := by
  intro E M _ _ _ _ _ _ g hg hd m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨V, hVo, hVd, hV⟩ := OMA.P_arxiv_2102_02195.key g hg.continuous hd k
  refine ⟨V, hVo, hVd, fun x hx => ?_⟩
  have hne : (ω : WithTop ℕ∞) ≠ 0 := by simp
  exact ((hV x hx).mfderivToContinuousLinearEquiv hne).bijective
