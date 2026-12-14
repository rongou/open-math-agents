import OMAStatements.S_mo_333899
import Mathlib
open OMA.S_mo_333899

theorem OMA.solution : type_of% @OMA.S_mo_333899.main := by
  intro G A B C V _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e _ _ _ σ hσ ht ω hω hclosed
  obtain ⟨τ, hτ, hone⟩ := ht
  dsimp only
  refine ⟨?_, ?_, not_congr ⟨?_, ?_⟩⟩
  · intro g x
    simp [hω g x, smul_comm g, hσ]
  · ext x
    have hx := DFunLike.congr_fun hclosed x
    change ω (e x) = 0 at hx
    change ω (e x) • σ = 0
    rw [hx, zero_smul]
  · rintro ⟨h, hh, he⟩
    refine ⟨τ.comp h, fun g a => ?_, ?_⟩
    · simp [hh g a, hτ g]
    · ext x
      have hx := DFunLike.congr_fun he x
      change h (d x) = ω x • σ at hx
      change τ (h (d x)) = ω x
      simp [hx, hone]
  · rintro ⟨h, hh, he⟩
    refine ⟨h.smulRight σ, ?_, ?_⟩
    · intro g x
      simp [hh g x, smul_comm g, hσ]
    · ext x
      have hx := DFunLike.congr_fun he x
      change h (d x) = ω x at hx
      change h (d x) • σ = ω x • σ
      rw [hx]
