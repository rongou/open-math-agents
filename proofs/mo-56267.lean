import OMAStatements.S_mo_56267
import Mathlib
-- Credit: @pankajarm

theorem OMA.helper_56267_card {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A]
    (f : A →+ B) : Nat.card A = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem OMA.solution : type_of% @OMA.S_mo_56267.main := by
  refine ⟨?_, ?_⟩
  · intro A₀ A₁ A₂ A₃ A₄ A₅ _ _ _ _ _ _ _ _ _ _ _ _ f₀ f₁ f₂ f₃ f₄ f₅ e0 e1 e2 e3 e4 e5
    rw [OMA.helper_56267_card f₀, OMA.helper_56267_card f₁, OMA.helper_56267_card f₂,
      OMA.helper_56267_card f₃, OMA.helper_56267_card f₄, OMA.helper_56267_card f₅,
      ← e0, ← e1, ← e2, ← e3, ← e4, ← e5]
    ring
  · intro k _ V₀ V₁ V₂ V₃ V₄ V₅ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅
      e0 e1 e2 e3 e4 e5
    have h0 := LinearMap.finrank_range_add_finrank_ker g₀
    have h1 := LinearMap.finrank_range_add_finrank_ker g₁
    have h2 := LinearMap.finrank_range_add_finrank_ker g₂
    have h3 := LinearMap.finrank_range_add_finrank_ker g₃
    have h4 := LinearMap.finrank_range_add_finrank_ker g₄
    have h5 := LinearMap.finrank_range_add_finrank_ker g₅
    rw [← e0] at h1
    rw [← e1] at h2
    rw [← e2] at h3
    rw [← e3] at h4
    rw [← e4] at h5
    rw [← e5] at h0
    omega
