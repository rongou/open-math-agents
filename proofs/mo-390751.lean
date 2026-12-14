import OMAStatements.S_mo_390751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s _
  let r : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) := EuclideanGeometry.reflection s
  have rr : ∀ p, r (r p) = p := fun p => EuclideanGeometry.reflection_reflection s p
  have rinv : r⁻¹ = r := by
    refine AffineIsometryEquiv.ext fun p => ?_
    show r.symm p = r p
    rw [EuclideanGeometry.reflection_symm]
  have rmem : ∀ p, r p = p ↔ p ∈ s := fun p => EuclideanGeometry.reflection_eq_self_iff p
  refine ⟨MulAut.conj r, ?_, ?_⟩
  · intro g
    simp only [MulAut.conj_apply, rinv]
    refine AffineIsometryEquiv.ext fun p => ?_
    show r (r (g (r (r p)))) = g p
    rw [rr, rr]
  · -- key lemma
    have key : ∀ g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n),
        r * g * r⁻¹ = g → ∀ p ∈ s, g p ∈ s := by
      intro g hg p hp
      have h1 : (r * g * r⁻¹) p = g p := by rw [hg]
      rw [rinv] at h1
      change r (g (r p)) = g p at h1
      rw [(rmem p).2 hp] at h1
      exact (rmem _).1 h1
    intro g
    simp only [MulAut.conj_apply]
    constructor
    · intro hg
      have hg' : r * g⁻¹ * r⁻¹ = g⁻¹ := by
        calc r * g⁻¹ * r⁻¹ = (r * g * r⁻¹)⁻¹ := by group
          _ = g⁻¹ := by rw [hg]
      apply le_antisymm
      · rintro _ ⟨p, hp, rfl⟩
        exact key g hg p hp
      · intro p hp
        refine ⟨g⁻¹ p, key g⁻¹ hg' p hp, ?_⟩
        show g (g.symm p) = p
        simp
    · intro hs
      have comm : ∀ q, r (g q) = g (r q) := by
        intro q
        have := EuclideanGeometry.reflection_map s g.toAffineIsometry q
        have hs' : s = AffineSubspace.map g.toAffineIsometry.toAffineMap s := hs.symm
        exact (EuclideanGeometry.eq_reflection_of_eq_subspace hs' (g q)).trans this
      rw [rinv]
      refine AffineIsometryEquiv.ext fun p => ?_
      show r (g (r p)) = g p
      rw [comm, rr]

