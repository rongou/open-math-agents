import OMAStatements.S_mo_383430

open OMA.S_mo_383430

namespace OMA.P_mo_383430

theorem memHol {L T : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup T]
    [Module ℝ T] (A : CovariantData L T) (p : L × L) :
    p ∈ holomorphicStab A ↔ A.D p.1 + A.J (A.D p.2) = 0 := by
  simp [holomorphicStab]

theorem memComp {L T : Type*} [LieRing L] [LieAlgebra ℝ L] [AddCommGroup T]
    [Module ℝ T] (A : CovariantData L T) (u : L) :
    u ∈ compactStab A ↔ A.D u = 0 := by
  simp [compactStab]

end OMA.P_mo_383430

open OMA.P_mo_383430 in
theorem OMA.solution : type_of% @OMA.S_mo_383430.main := by
  intro L T _ _ _ _ A hDf
  refine ⟨?_, ?_⟩
  · intro p
    rw [memHol, memHol, memComp, memComp]
    simp only [map_neg]
    constructor
    · rintro ⟨h1, h2⟩
      simp [h1, h2]
    · rintro ⟨h1, h2⟩
      have e1 : A.D p.1 = 0 := by
        have h3 : A.D p.1 + A.J (A.D p.2) + (A.D p.1 + -A.J (A.D p.2)) = (2:ℝ) • A.D p.1 := by
          rw [two_smul]; abel
        have h4 : (2:ℝ) • A.D p.1 = 0 := by rw [← h3, h1, h2, add_zero]
        exact (smul_eq_zero.mp h4).resolve_left two_ne_zero
      have e2 : A.J (A.D p.2) = 0 := by rw [e1, zero_add] at h1; exact h1
      refine ⟨e1, ?_⟩
      have := A.complex (A.D p.2)
      rw [e2, map_zero] at this
      exact neg_eq_zero.mp this.symm
  · intro b₀ b₁ hpos hdef hst
    have hDfu : ∀ u : L, A.D ⁅A.f, u⁆ = A.act A.f (A.D u) := by
      intro u; rw [A.leibniz, hDf, map_zero, sub_zero]
    refine ⟨?_, ?_⟩
    · intro p
      rw [memHol, memComp, memComp]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by simp [h1, h2], ?_, ?_⟩
        · rw [← A.curvature, h1, map_zero]
        · rw [← A.curvature, h2, map_zero]
      · rintro ⟨h, hf1, hf2⟩
        have hD1 : A.D p.1 = -A.J (A.D p.2) := eq_neg_of_add_eq_zero_left h
        have hz : b₁ (A.D p.1) (A.D p.1) = 0 := by
          nth_rw 2 [hD1]
          rw [map_neg, hst, A.curvature, hf2, map_zero, neg_zero]
        have e1 : A.D p.1 = 0 := hdef _ hz
        refine ⟨e1, ?_⟩
        rw [e1, eq_comm, neg_eq_zero] at hD1
        have := A.complex (A.D p.2)
        rw [hD1, map_zero] at this
        exact neg_eq_zero.mp this.symm
    · intro p hp
      rw [memHol] at hp
      have hD1 : A.D p.1 = -A.J (A.D p.2) := eq_neg_of_add_eq_zero_left hp
      have hJ1 : A.J (A.D p.1) = A.D p.2 := by
        rw [hD1, map_neg, A.complex, neg_neg]
      refine ⟨?_, ?_⟩
      · rw [memHol]
        simp only [map_neg]
        rw [hDfu, hDfu, ← A.equivariant, hJ1, neg_add_cancel]
      · have a1 : b₀ p.2 ⁅A.f, p.1⁆ = b₁ (A.D p.2) (A.D p.2) := by
          rw [← A.curvature, ← hst, hJ1]
        have a2 : b₀ p.1 (-⁅A.f, p.2⁆) = b₁ (A.D p.1) (A.D p.1) := by
          rw [map_neg, ← A.curvature, ← hst]
          nth_rw 3 [hD1]
          rw [map_neg]
        rw [a1, a2]
