import OMAStatements.S_mo_273758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, ⟨hd, hs⟩, huniq⟩
    have h2 : OMA.S_mo_273758.CyclicSeparating π.toAlgHom ((2:ℂ) • ξ) := by
      refine ⟨?_, ?_⟩
      · refine hd.mono ?_
        rintro _ ⟨a, rfl⟩
        refine ⟨(2:ℂ)⁻¹ • a, ?_⟩
        simp [smul_smul]
      · intro a ha
        apply hs
        have h3 : π.toAlgHom a ((2:ℂ) • ξ) = (2:ℂ) • π.toAlgHom a ξ := map_smul _ _ _
        rw [h3] at ha
        exact (smul_eq_zero.mp ha).resolve_left two_ne_zero
    have hξ : ξ = 0 := by
      have h4 := huniq _ h2
      rw [two_smul] at h4
      simpa using h4
    subst hξ
    constructor
    · refine ⟨fun a b => ?_⟩
      rw [hs a (by simp), hs b (by simp)]
    · have hsub : (Set.range fun a : A => π.toAlgHom a (0:H)) ⊆ {0} := by
        rintro _ ⟨a, rfl⟩
        simp
      have hx : ∀ z : H, z = 0 := fun z => by
        have h5 := closure_mono hsub (hd z)
        simpa using h5
      exact ⟨fun x y => by rw [hx x, hx y]⟩
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · intro x
      apply subset_closure
      exact ⟨0, Subsingleton.elim _ _⟩
    · intro a _
      exact Subsingleton.elim _ _
    · intro y _
      exact Subsingleton.elim _ _
