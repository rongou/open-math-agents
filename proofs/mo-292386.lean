import OMAStatements.S_mo_292386
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hinj hsum
  have key : ∀ g : G, g ≠ 1 → g * g = 1 → ((ρ g : Module.End K V)) = -1 := by
    intro g hg1 hgg
    obtain ⟨c, k, hk⟩ := hsum g 1
    have hA : ((ρ g : Module.End K V)) * (ρ g : Module.End K V) = 1 := by
      rw [← Units.val_mul, ← map_mul, hgg, map_one, Units.val_one]
    rw [map_one, Units.val_one] at hk
    by_cases hc : c = 0
    · rw [hc, zero_smul] at hk
      exact eq_neg_of_add_eq_zero_left hk
    · exfalso
      have h0 : ((ρ g : Module.End K V) + 1) * ((ρ g : Module.End K V) - 1) = 0 := by
        rw [add_mul, mul_sub, mul_one, one_mul, hA]
        abel
      rw [hk] at h0
      have h1 : (ρ g : Module.End K V) - 1 = 0 := by
        calc (ρ g : Module.End K V) - 1
            = (c⁻¹ • (((ρ k)⁻¹ : (Module.End K V)ˣ) : Module.End K V))
                * ((c • (ρ k : Module.End K V)) * ((ρ g : Module.End K V) - 1)) := by
              rw [← mul_assoc, smul_mul_smul_comm, inv_mul_cancel₀ hc, Units.inv_mul, one_smul,
                one_mul]
          _ = 0 := by rw [h0, mul_zero]
      have h2 : ρ g = ρ 1 := by
        rw [map_one]
        exact Units.ext (sub_eq_zero.mp h1)
      exact hg1 (hinj h2)
  intro g h hg hh hgg hhh
  exact hinj (Units.ext ((key g hg hgg).trans (key h hh hhh).symm))
