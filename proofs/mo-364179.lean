import OMAStatements.S_mo_364179
import Mathlib
open OMA.S_mo_364179
theorem OMA.solution : type_of% @OMA.S_mo_364179.main := by
  constructor
  · intro B₀ B₁ Em E₀ E₁ F₀ F₁ _ _ _ _ _ _ _ _ db dem de df p₀ p₁ j₀ j₁ hc hp hj hz i hi v w a b hv ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    let x := (2 : ℤ)^(k+1) • a - p₀ v
    let s₀ := (2 : ℤ)^k • a - p₀ v
    have h₀ : x - p₀ v = (2 : ℤ) • s₀ := by simp [x, s₀, pow_succ', mul_zsmul, smul_sub]; abel
    have hx : de x = (2 : ℤ)^(k+1+1) • b := by
      simp only [x, map_sub, map_zsmul, hp, hv, ha, smul_add, pow_succ (2:ℤ) (k+1), mul_zsmul]; abel
    have natural (z : E₁) (h : PageEq (k+1) de z b) : PageEq (k+1) df (j₁ z) (j₁ b) := by
      obtain ⟨s,c,t,h₁,h₂⟩ := h
      refine ⟨j₁ s, j₁ c, j₀ t, ?_, ?_⟩
      · simpa using congrArg j₁ h₁
      · rw [hj, h₂, map_zsmul]
    refine ⟨x,b,⟨s₀,h₀⟩,hx,?_,?_,natural⟩
    · rw [hj, ha, map_add, hz, zero_add, map_zsmul]
    · intro x' y' hrep hx'
      obtain ⟨s,c,t,ht,hct⟩ := hrep
      simp [one_zsmul] at hct
      have hd : x' - x = (2 : ℤ) • (s - s₀) + dem t := calc
        _ = (x' - p₀ v) - (x - p₀ v) := by abel
        _ = _ := by rw [ht,h₀,hct,smul_sub]; dsimp [s₀]; abel
      have he := congrArg de hd
      simp [map_zsmul, hc, hx', hx] at he
      apply natural
      refine ⟨0,y'-b,s-s₀,by simp,?_⟩
      apply smul_right_injective E₁ (by decide : (2:ℤ) ≠ 0)
      simpa [smul_smul, ← pow_succ', smul_sub] using he.symm
  · constructor
    · exact ⟨0, 1, 1, by norm_num, by norm_num [zsmulAddGroupHom]⟩
    · rintro ⟨s,b,t,h₁,h₂⟩
      norm_num [zsmulAddGroupHom] at h₁ h₂
      omega
