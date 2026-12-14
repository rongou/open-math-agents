import OMAStatements.S_mo_169152
import Mathlib

-- Problem: mo-169152
-- Upstream: https://mathoverflow.net/questions/169152
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_169152 in
theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro X A B C _ _ _ _ α β γ δ hpb
  let P := pullbackSubalgebra α β
  let σ := comparisonMap α β γ δ hpb.1
  have hcomm : α.comp (pullbackFst α β) = β.comp (pullbackSnd α β) := by
    ext p
    exact p.property
  obtain ⟨χ, ⟨hγ, hδ⟩, huniq⟩ :=
    hpb.2 P (pullbackFst α β) (pullbackSnd α β) hcomm
  have hχγ (p : P) : γ (χ p) = p.val.1 :=
    DFunLike.congr_fun hγ p
  have hχδ (p : P) : δ (χ p) = p.val.2 :=
    DFunLike.congr_fun hδ p
  have hr : σ.comp χ = NonUnitalStarAlgHom.id ℂ P := by
    ext p
    · exact hχγ p
    · exact hχδ p
  obtain ⟨k, hk, hku⟩ := hpb.2 X γ δ hpb.1
  have hl : χ.comp σ = NonUnitalStarAlgHom.id ℂ X := by
    have e₁ : χ.comp σ = k := hku _ (by
      constructor
      · ext x
        exact hχγ (σ x)
      · ext x
        exact hχδ (σ x))
    have e₂ : NonUnitalStarAlgHom.id ℂ X = k := hku _ (by
      constructor <;> ext x <;> rfl)
    exact e₁.trans e₂.symm
  have hleft (x : X) : χ (σ x) = x := DFunLike.congr_fun hl x
  have hc (x : X) : α (γ x) = β (δ x) := DFunLike.congr_fun hpb.1 x
  refine ⟨⟨χ, ⟨hγ, hδ, hl, hr⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.1⟩
  · intro x hx hy
    have e : σ x = 0 := by
      apply Subtype.ext
      exact Prod.ext hx hy
    rw [← hleft x, e, map_zero]
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨δ x, hc x⟩
    · rintro ⟨b, hab⟩
      exact ⟨χ ⟨(a,b), hab⟩, hχγ ⟨(a,b), hab⟩⟩
  · intro b
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, hc x⟩
    · rintro ⟨a, hab⟩
      exact ⟨χ ⟨(a,b), hab⟩, hχδ ⟨(a,b), hab⟩⟩
  · intro b
    constructor
    · intro hb
      let p : P := ⟨(0,b), (map_zero α).trans hb.symm⟩
      exact ⟨χ p, hχγ p, hχδ p⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hc x, hx, map_zero]
  · intro a
    constructor
    · intro ha
      let p : P := ⟨(a,0), ha.trans (map_zero β).symm⟩
      exact ⟨χ p, hχδ p, hχγ p⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hc x, hx, map_zero]
