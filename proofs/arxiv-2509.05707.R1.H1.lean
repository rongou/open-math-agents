import OMAReductions.R_arxiv_2509_05707_R1

-- Credit: @bigdegenenergy

open OMA.S_arxiv_2509_05707 Set
open scoped Manifold ContDiff

theorem OMA.solution : OMA.R_arxiv_2509_05707_R1.H1 := by
  intro n X Y H _ _ _ _ _ _ _ π s a b equivariant hs
  obtain ⟨f, hf, hf_inj, hf_deriv, hf_range⟩ := hs
  have ha := a.mdifferentiable (by simp)
  have hf_fiber (h : H) : π (f h) = s := by
    have hm : f h ∈ range f := mem_range_self h
    rwa [hf_range] at hm
  refine ⟨a ∘ f, ha.comp hf, a.injective.comp hf_inj, ?_, ?_⟩
  · intro h
    rw [mfderiv_comp h (ha (f h)) (hf h)]
    exact (a.mfderivToContinuousLinearEquiv (by simp) (f h)).injective.comp (hf_deriv h)
  · apply Set.Subset.antisymm
    · rintro _ ⟨h, rfl⟩
      change π (a (f h)) = b s
      rw [equivariant, hf_fiber]
    · intro x hx
      obtain ⟨u, rfl⟩ := a.surjective x
      change π (a u) = b s at hx
      have hu : π u = s := b.injective ((equivariant u).symm.trans hx)
      have hm : u ∈ π ⁻¹' {s} := hu
      rw [← hf_range] at hm
      obtain ⟨h, rfl⟩ := hm
      exact ⟨h, rfl⟩
