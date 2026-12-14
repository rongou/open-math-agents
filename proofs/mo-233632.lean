import OMAStatements.S_mo_233632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233632.main := by
  intro n A T hA
  classical
  let N : Submodule ℤ (Fin n → ℤ) := LinearMap.range (Matrix.mulVecLin A)
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_of_det_ne_zero hA
  let e : (Fin n → ℤ) ≃ₗ[ℤ] N := LinearEquiv.ofInjective _ hinj
  have hcard : Nat.card ((Fin n → ℤ) ⧸ N) = A.det.natAbs := by
    rw [← Submodule.natAbs_det_equiv N e]
    have : (N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : (Fin n → ℤ) →+ N)) =
        Matrix.toLin' A := by
      ext x : 1
      rfl
    rw [this, LinearMap.det_toLin']
  have hfin : Finite ((Fin n → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.mpr hA)
  have memN : ∀ x, x ∈ Set.range A.mulVec ↔ x ∈ N := fun x => by simp [N]
  let f : T → (Fin n → ℤ) ⧸ N := fun u => Submodule.Quotient.mk (u : Fin n → ℤ)
  have hfinj : Function.Injective f ↔
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec := by
    refine ⟨fun h u hu v hv huv hmem => huv (congrArg Subtype.val (@h ⟨u, hu⟩ ⟨v, hv⟩
        ((Submodule.Quotient.eq N).mpr ((memN _).mp hmem)))), fun h a b hab => Subtype.ext ?_⟩
    by_contra hne
    exact h a a.2 b b.2 hne ((memN _).mpr ((Submodule.Quotient.eq N).mp hab))
  unfold OMA.S_mo_233632.IsTile
  constructor
  · rintro ⟨hdis, hcov⟩
    have hi : Function.Injective f := by
      rw [hfinj]
      intro u hu v hv huv hmem
      have := hdis 0 ⟨0, by simp⟩ (u - v) hmem (by
        intro h0; exact huv (sub_eq_zero.mp h0.symm)) u hu v hv
      exact this (by abel)
    have hs : Function.Surjective f := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H z =>
        obtain ⟨u, hu, l, hl, rfl⟩ := hcov z
        refine ⟨⟨u, hu⟩, ?_⟩
        simp only [f]
        apply (Submodule.Quotient.eq N).mpr
        rw [sub_add_cancel_left, Submodule.neg_mem_iff]
        exact (memN l).mp hl
    have := Nat.card_eq_of_bijective f ⟨hi, hs⟩
    refine ⟨?_, hfinj.mp hi⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, this, hcard]
  · rintro ⟨hc, hd⟩
    have hi : Function.Injective f := hfinj.mpr hd
    have hb := hi.bijective_of_nat_card_le (by rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe, hc])
    refine ⟨?_, ?_⟩
    · intro l₁ hl₁ l₂ hl₂ hne u hu v hv heq
      by_cases huv : u = v
      · subst huv
        exact hne (add_left_cancel heq)
      · apply hd u hu v hv huv
        rw [memN]
        have : u - v = l₂ - l₁ := by
          rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
        rw [this]
        exact N.sub_mem ((memN _).mp hl₂) ((memN _).mp hl₁)
    · intro z
      obtain ⟨⟨u, hu⟩, hfu⟩ := hb.2 (Submodule.Quotient.mk z)
      have : z - u ∈ N := by
        rw [← Submodule.neg_mem_iff, neg_sub]
        exact (Submodule.Quotient.eq N).mp hfu
      exact ⟨u, hu, z - u, (memN _).mpr this, by abel⟩
