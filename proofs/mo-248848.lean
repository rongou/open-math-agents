import OMAStatements.S_mo_248848
import Mathlib.Tactic.Abel

open OMA.S_mo_248848

theorem OMA.solution : type_of% @OMA.S_mo_248848.main := by
  intro Γ V C0 C1 C2 _ _ _ _ _ _ _ _ _ i d0 d1 hi_eq hd0_eq hd1_eq hi_inj hex0 hex1 hacyc
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Degree 0: V^Γ ≅ ker(d0|_{(C0)^Γ})
    intro c
    constructor
    · rintro ⟨hinv, hd0⟩
      rcases (hex0 c).mp hd0 with ⟨v, rfl⟩
      refine ⟨v, fun g => hi_inj ?_, rfl⟩
      rw [hi_eq, hinv g]
    · rintro ⟨v, hvinv, rfl⟩
      refine ⟨fun g => ?_, (hex0 (i v)).mpr ⟨v, rfl⟩⟩
      rw [← hi_eq, hvinv g]
  · -- Degree 1: invariant closed α yields a 1-cocycle z with Rel α z
    intro α hinv hd1
    rcases (hex1 α).mp hd1 with ⟨f, hf⟩
    have hdiff : ∀ g : Γ, ∃ v : V, i v = g • f - f := by
      intro g
      apply (hex0 (g • f - f)).mp
      rw [map_sub, hd0_eq, hf, hinv g, sub_self]
    choose z hz using hdiff
    refine ⟨z, ?_, ⟨f, hf, hz⟩⟩
    intro g h
    apply hi_inj
    rw [map_add, hi_eq, hz (g * h), hz h, hz g, mul_smul, smul_sub]
    abel
  · -- Degree 1: surjectivity from H^1(Γ, C0) = 0
    intro z hz
    have hw_coc : IsCocycle (fun g => i (z g)) := by
      intro g h
      dsimp only
      rw [hz g h, map_add, hi_eq]
    rcases hacyc (fun g => i (z g)) hw_coc with ⟨f, hf⟩
    refine ⟨d0 f, ?_, ?_, ⟨f, rfl, hf⟩⟩
    · intro g
      rw [← hd0_eq]
      have h0 : d0 (g • f - f) = 0 := by
        rw [← hf g]
        exact (hex0 (i (z g))).mpr ⟨z g, rfl⟩
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    · exact (hex1 (d0 f)).mpr ⟨f, rfl⟩
  · -- Degree 1: additivity
    rintro α₁ α₂ z₁ z₂ ⟨f₁, hf₁, hz₁⟩ ⟨f₂, hf₂, hz₂⟩
    refine ⟨f₁ + f₂, ?_, ?_⟩
    · rw [map_add, hf₁, hf₂]
    · intro g
      rw [map_add, hz₁ g, hz₂ g, smul_add]
      abel
  · -- Degree 1: well-definedness & injectivity on H^1
    rintro α₁ α₂ z₁ z₂ ⟨f₁, hf₁, hz₁⟩ ⟨f₂, hf₂, hz₂⟩
    constructor
    · rintro ⟨f, hfinv, hdf⟩
      have hd0 : d0 (f₁ - f₂ - f) = 0 := by
        rw [map_sub, map_sub, hf₁, hf₂, hdf, sub_self]
      rcases (hex0 (f₁ - f₂ - f)).mp hd0 with ⟨v, hv⟩
      refine ⟨v, fun g => hi_inj ?_⟩
      rw [map_sub, map_sub, hi_eq, hz₁ g, hz₂ g, hv, smul_sub, smul_sub, hfinv g]
      abel
    · rintro ⟨v, hv⟩
      refine ⟨f₁ - f₂ - i v, ?_, ?_⟩
      · intro g
        have h1 : i (g • v - v) = g • (f₁ - f₂) - (f₁ - f₂) := by
          rw [← hv g, map_sub, hz₁ g, hz₂ g, smul_sub]
          abel
        rw [map_sub, hi_eq] at h1
        rw [smul_sub, smul_sub]
        have h2 : g • (f₁ - f₂) = (f₁ - f₂) + (g • i v - i v) := by
          rw [h1]; abel
        rw [smul_sub] at h2
        rw [h2]
        abel
      · rw [map_sub, map_sub, hf₁, hf₂, (hex0 (i v)).mpr ⟨v, rfl⟩, sub_zero]
