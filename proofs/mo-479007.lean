import OMAStatements.S_mo_479007
import Mathlib
open OMA.S_mo_479007
private theorem gap (a : K) (h : ‖a‖ < 1) : ‖a‖ ≤ 1/3 := by
  by_cases ha : a = 0
  · simp [ha] 
  rw [Padic.norm_eq_zpow_neg_valuation ha] at h ⊢
  norm_num at h ⊢
  have ht : -a.valuation < 0 := by
    by_contra! hh
    have := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 3) hh
    norm_num at this
    linarith
  have hh := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show -a.valuation ≤ -1 by omega)
  norm_num at hh ⊢
  exact hh
private theorem core (p : ℕ) (hp : p = 1 ∨ p = 2) : TransitiveSphere p := by
  let e : V := (1,0)
  have reduce : ∀ x : V, length p x = 1 → ∃ g : V ≃ₗ[K] V, (∀ v, length p (g v) = length p v) ∧ g e = x := by
    rintro ⟨a,b⟩ hx
    have hs : ‖a‖ ^ p + ‖b‖ ^ p = 1 := by
      unfold length at hx
      rcases hp with rfl|rfl
      · simpa using hx
      · by_contra h
        have hpos : 0 < (1 / ((2 : ℕ) : ℝ)) := by norm_num
        apply h
        apply (Real.rpow_left_inj (by positivity) zero_le_one hpos.ne').mp
        simpa using hx
    have axes : (‖a‖ = 1 ∧ b = 0) ∨ (a = 0 ∧ ‖b‖ = 1) := by
      have ha := norm_nonneg a
      have hb := norm_nonneg b
      by_cases h : ‖a‖ < 1
      · by_cases k : ‖b‖ < 1
        · have A := gap a h
          have B := gap b k
          rcases hp with rfl|rfl <;> norm_num at hs <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr h.le), mul_nonneg hb (sub_nonneg.mpr k.le)]
        · right; constructor
          · apply norm_eq_zero.mp; rcases hp with rfl|rfl <;> norm_num at hs <;> nlinarith [sq_nonneg (‖b‖-1)]
          · rcases hp with rfl|rfl <;> norm_num at hs <;> nlinarith [sq_nonneg ‖a‖, sq_nonneg (‖b‖-1)]
      · left; constructor
        · rcases hp with rfl|rfl <;> norm_num at hs <;> nlinarith [sq_nonneg ‖b‖, sq_nonneg (‖a‖-1)]
        · apply norm_eq_zero.mp; rcases hp with rfl|rfl <;> norm_num at hs <;> nlinarith [sq_nonneg (‖a‖-1)]
    have diag (c : K) (hc : ‖c‖ = 1) : ∃ g : V ≃ₗ[K] V, (∀ v, length p (g v) = length p v) ∧ g e = (c,0) := by
      have hn : c ≠ 0 := by intro h; simp [h] at hc
      let g := (LinearEquiv.smulOfUnit (R := K) (M := K) (Units.mk0 c hn)).prodCongr (LinearEquiv.refl K K)
      refine ⟨g, ?_, ?_⟩
      · intro v; change (‖c * v.1‖ ^ p + ‖v.2‖ ^ p) ^ _ = _; simp [length,norm_mul,hc]
      · change (c * 1, (0:K)) = _; simp
    rcases axes with ⟨ha,rfl⟩|⟨rfl,hb⟩
    · exact diag a ha
    · obtain ⟨g,hg,he⟩ := diag b hb
      refine ⟨g.trans (LinearEquiv.prodComm K K K), ?_, ?_⟩
      · intro v; rw [← hg v]; simp [length,add_comm]
      · simp [he]
  intro x y hx hy
  obtain ⟨f,hf,he⟩ := reduce x hx
  obtain ⟨g,hg,hg'⟩ := reduce y hy
  exact ⟨f.symm.trans g, fun v => (hg _).trans (by simpa using (hf (f.symm v)).symm), by simp [← he,hg']⟩
theorem OMA.solution : type_of% @OMA.S_mo_479007.main := by
  exact ⟨core 1 (Or.inl rfl), core 2 (Or.inr rfl)⟩
