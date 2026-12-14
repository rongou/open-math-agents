import OMAStatements.S_mo_77153

open OMA.S_mo_77153

namespace OMA.P_mo_77153

open Polynomial

theorem cases4 : ∀ e : ZMod 4, e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by decide

instance fact4 : Fact (1 < 4) := ⟨by norm_num⟩

instance loc4 : IsLocalRing (ZMod 4) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self (by
    intro a
    rcases cases4 a with rfl | rfl | rfl | rfl
    · right; simp
    · left; exact isUnit_one
    · right; exact isUnit_iff_exists_inv.mpr ⟨(1 : ZMod 4) - 2, by decide⟩
    · left; exact isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 4), by decide⟩)

theorem sq_zero_of_mem (e : ZMod 4) (he : e ∈ IsLocalRing.maximalIdeal (ZMod 4)) :
    e ^ 2 = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at he
  rcases cases4 e with rfl | rfl | rfl | rfl
  · decide
  · exact absurd isUnit_one he
  · decide
  · exact absurd (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 4), by decide⟩) he

instance hen4 : HenselianLocalRing (ZMod 4) where
  is_henselian := by
    intro f _ a₀ h₁ h₂
    obtain ⟨u, hu⟩ := h₂
    have hm : -(f.eval a₀ * ↑u⁻¹) ∈ IsLocalRing.maximalIdeal (ZMod 4) :=
      neg_mem (Ideal.mul_mem_right _ _ h₁)
    refine ⟨a₀ + -(f.eval a₀ * ↑u⁻¹), ?_, ?_⟩
    · obtain ⟨k, hk⟩ := binomExpansion f a₀ (-(f.eval a₀ * ↑u⁻¹))
      rw [IsRoot, hk, sq_zero_of_mem _ hm, ← hu]
      have : (u : ZMod 4) * ↑u⁻¹ = 1 := Units.mul_inv u
      linear_combination (-(eval a₀ f)) * this
    · simpa using hm

end OMA.P_mo_77153

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77153.main) := by
  intro h
  obtain ⟨s, -⟩ := h (ZMod 4) (ZMod 4)
  have h2 : (2 : ZMod 4 ⧸ nilradical (ZMod 4)) = 0 := by
    have : (2 : ZMod 4 ⧸ nilradical (ZMod 4)) = Ideal.Quotient.mk _ 2 := (map_ofNat _ 2).symm
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_nilradical.mpr ⟨2, by decide⟩
  have h3 := congrArg s h2
  rw [map_ofNat, map_zero] at h3
  exact absurd h3 (by decide)
