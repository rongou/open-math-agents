import OMAReductions.R_arxiv_2007_00967_R1

-- Step arxiv-2007.00967.R1.H1: hypothesis H1 of reduction arxiv-2007.00967.R1
-- With a unique Sylow p-subgroup the right-hand side is 1 ^ (1 - 1/p) = 1, and the elements of
-- a Sylow p-subgroup P are p-elements, so the number of p-elements is at least |P|, which is the
-- p-part of |G|.

namespace OMA.W12PElements

open OMA.S_arxiv_2007_00967

theorem solution : OMA.R_arxiv_2007_00967_R1.H1 := by
  intro p hp G _ _ h1
  have : Fact p.Prime := ⟨hp⟩
  rw [h1, Nat.cast_one, Real.one_rpow]
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hcard : Nat.card P = sylowOrder p G := by
    rw [Sylow.card_eq_multiplicity]; rfl
  have hpos : (0 : ℝ) < (sylowOrder p G : ℝ) := by
    have : 0 < sylowOrder p G := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
    exact_mod_cast this
  have hpg : ∀ g : ↥(P : Subgroup G), ∃ k : ℕ, orderOf g = p ^ k :=
    IsPGroup.iff_orderOf.mp P.isPGroup'
  let f : ↥(P : Subgroup G) → {g : G // ∃ k : ℕ, orderOf g = p ^ k} := fun g =>
    ⟨(g : G), by
      obtain ⟨k, hk⟩ := hpg g
      exact ⟨k, by rw [Subgroup.orderOf_coe]; exact hk⟩⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  have hle : Nat.card (P : Subgroup G) ≤ numPElements p G := Nat.card_le_card_of_injective f hf
  rw [hcard] at hle
  rw [ge_iff_le, le_div_iff₀ hpos, one_mul]
  exact_mod_cast hle

end OMA.W12PElements

theorem OMA.solution : OMA.R_arxiv_2007_00967_R1.H1 := OMA.W12PElements.solution
