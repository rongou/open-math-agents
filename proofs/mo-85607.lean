import OMAStatements.S_mo_85607

open OMA.S_mo_85607
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_85607.main := by
  intro A K L B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p P _ _ _
  letI := Ideal.Quotient.field p
  letI := Ideal.Quotient.field P
  letI := IsIntegralClosure.MulSemiringAction A K L B
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  have : IsGaloisGroup (L ≃ₐ[K] L) A B := IsGaloisGroup.of_isFractionRing _ _ _ K L
  have hinj : Function.Injective (algebraMap A B) := by
    apply Function.Injective.of_comp (f := algebraMap B L)
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A K L,
      RingHom.coe_comp]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : Module.Flat A B := inferInstance
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p B (L ≃ₐ[K] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (L ≃ₐ[K] L),
    Ideal.inertiaDegIn_eq_inertiaDeg p P (L ≃ₐ[K] L), Ideal.inertiaDeg_eq_of_isMaximal p P] at hfund
  have horb : (p.primesOver B).ncard * Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) P) =
      Nat.card (L ≃ₐ[K] L) := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver A B (L ≃ₐ[K] L) p P]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (L ≃ₐ[K] L) P)
  have hstab : Nat.card (MulAction.stabilizer (L ≃ₐ[K] L) P) =
      Nat.card (P.inertia (L ≃ₐ[K] L)) * Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) := by
    have : Subgroup.index _ = _ :=
      Nat.card_congr (Ideal.Quotient.stabilizerQuotientInertiaEquiv (L ≃ₐ[K] L) p P).toEquiv
    rw [← this, ← ((P.inertia (L ≃ₐ[K] L)).subgroupOf
        (MulAction.stabilizer (L ≃ₐ[K] L) P)).card_mul_index,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (Ideal.inertia_le_stabilizer (M := L ≃ₐ[K] L) P)).toEquiv,
      AddSubgroup.subgroupOf_inertia]
  have : Normal (A ⧸ p) (B ⧸ P) := Ideal.Quotient.normal (L ≃ₐ[K] L) p P
  have : Module.Finite (A ⧸ p) (B ⧸ P) := inferInstance
  have haut : Nat.card ((B ⧸ P) ≃ₐ[A ⧸ p] (B ⧸ P)) = Field.finSepDegree (A ⧸ p) (B ⧸ P) := by
    rw [Field.finSepDegree_eq_of_adjoin_splits (A ⧸ p) (B ⧸ P) (B ⧸ P)
      (IntermediateField.adjoin_univ _ _)
      (fun s _ => ⟨Algebra.IsIntegral.isIntegral s, Normal.splits inferInstance s⟩)]
    exact Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom _ _).toEquiv
  have hsep := Field.finSepDegree_mul_finInsepDegree (A ⧸ p) (B ⧸ P)
  have hg : 0 < (p.primesOver B).ncard := by
    rcases Nat.eq_zero_or_pos (p.primesOver B).ncard with h | h
    · rw [h, zero_mul] at horb
      exact absurd horb.symm Nat.card_pos.ne'
    · exact h
  have hs : 0 < Field.finSepDegree (A ⧸ p) (B ⧸ P) := Nat.card_pos
  have he : 0 < P.ramificationIdx A := Ideal.ramificationIdx_pos P A
  have key : Nat.card (P.inertia (L ≃ₐ[K] L)) =
      P.ramificationIdx A * Field.finInsepDegree (A ⧸ p) (B ⧸ P) := by
    rw [← horb, hstab, haut, ← hsep] at hfund
    have h1 := Nat.eq_of_mul_eq_mul_left hg hfund
    apply Nat.eq_of_mul_eq_mul_right hs
    rw [← h1]
    ring
  refine ⟨key, ?_⟩
  rw [key, isSeparable_iff_finInsepDegree_eq_one]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left he (h.trans (mul_one _).symm)
  · intro h
    rw [h, mul_one]
