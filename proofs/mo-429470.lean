import OMAStatements.S_mo_429470
import Mathlib

open Classical in
private lemma card_eq_mul_of_fiber_equiv {α β F : Type*} (f : α → β)
    (hfib : ∀ y : β, Nonempty (F ≃ {x : α // f x = y})) :
    Nat.card α = Nat.card β * Nat.card F := by
  have e1 : (Σ y : β, {x : α // f x = y}) ≃ α := Equiv.sigmaFiberEquiv f
  have e2 : (β × F) ≃ (Σ y : β, {x : α // f x = y}) :=
    (Equiv.sigmaEquivProd β F).symm.trans (Equiv.sigmaCongrRight fun y => Classical.choice (hfib y))
  rw [← Nat.card_congr (e2.trans e1), Nat.card_prod]

theorem OMA.solution : type_of% @OMA.S_mo_429470.main := by
  intro G _ _ P u
  let S := {g : G // g⁻¹ * u * g ∈ P}
  have h1 : Nat.card S = Nat.card (OMA.S_mo_429470.springerFibre P u) * Nat.card P := by
    let f : S → OMA.S_mo_429470.springerFibre P u :=
      fun s => ⟨(s.1 : G ⧸ P), s.1, rfl, s.2⟩
    apply card_eq_mul_of_fiber_equiv f
    rintro ⟨q, g0, rfl, hg0⟩
    refine ⟨{
      toFun := fun p => ⟨⟨g0 * p.1, by
        have h : (g0 * p.1)⁻¹ * u * (g0 * p.1) = p.1⁻¹ * (g0⁻¹ * u * g0) * p.1 := by group
        rw [h]
        exact P.mul_mem (P.mul_mem (P.inv_mem p.2) hg0) p.2⟩, by
        apply Subtype.ext
        exact (QuotientGroup.eq.mpr (by simpa using p.2)).symm⟩
      invFun := fun ⟨⟨g, hg⟩, hfg⟩ => ⟨g0⁻¹ * g, by
        have hq : (g : G ⧸ P) = (g0 : G ⧸ P) := congrArg Subtype.val hfg
        exact QuotientGroup.eq.mp hq.symm⟩
      left_inv := fun p => by ext; simp
      right_inv := fun ⟨⟨g, hg⟩, hfg⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        simp
    }⟩
  have h2 : Nat.card S =
      Nat.card (OMA.S_mo_429470.conjInSubgroup P u) *
        Nat.card (Subgroup.centralizer ({u} : Set G)) := by
    let φ : S → OMA.S_mo_429470.conjInSubgroup P u :=
      fun s => ⟨s.1⁻¹ * u * s.1, s.2, s.1, rfl⟩
    apply card_eq_mul_of_fiber_equiv φ
    rintro ⟨x, hxP, g0, rfl⟩
    refine ⟨{
      toFun := fun c => ⟨⟨c.1 * g0, by
        have hc : u * c.1 = c.1 * u := c.2 u (Set.mem_singleton u)
        have h : (c.1 * g0)⁻¹ * u * (c.1 * g0) = g0⁻¹ * u * g0 := by
          calc (c.1 * g0)⁻¹ * u * (c.1 * g0)
              = g0⁻¹ * (c.1⁻¹ * (u * c.1)) * g0 := by group
            _ = g0⁻¹ * (c.1⁻¹ * (c.1 * u)) * g0 := by rw [hc]
            _ = g0⁻¹ * u * g0 := by group
        rw [h]
        exact hxP⟩, by
        apply Subtype.ext
        have hc : u * c.1 = c.1 * u := c.2 u (Set.mem_singleton u)
        calc (c.1 * g0)⁻¹ * u * (c.1 * g0)
            = g0⁻¹ * (c.1⁻¹ * (u * c.1)) * g0 := by group
          _ = g0⁻¹ * (c.1⁻¹ * (c.1 * u)) * g0 := by rw [hc]
          _ = g0⁻¹ * u * g0 := by group⟩
      invFun := fun ⟨⟨g, hg⟩, hφg⟩ => ⟨g * g0⁻¹, by
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        have heq : g⁻¹ * u * g = g0⁻¹ * u * g0 := congrArg Subtype.val hφg
        calc u * (g * g0⁻¹) = g * (g⁻¹ * u * g) * g0⁻¹ := by group
          _ = g * (g0⁻¹ * u * g0) * g0⁻¹ := by rw [heq]
          _ = g * g0⁻¹ * u := by group⟩
      left_inv := fun c => by ext; simp
      right_inv := fun ⟨⟨g, hg⟩, hφg⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        simp
    }⟩
  rw [← h1, h2, mul_comm]
