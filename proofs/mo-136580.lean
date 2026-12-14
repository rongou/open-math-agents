import OMAStatements.S_mo_136580
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_136580

theorem x200w6_T_add (a b : ℤ →₀ ℕ) : totalChips (a + b) = totalChips a + totalChips b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem x200w6_T_single (y : ℤ) (n : ℕ) : totalChips (Finsupp.single y n) = n :=
  Finsupp.sum_single_index rfl

theorem x200w6_M_add (a b : ℤ →₀ ℕ) :
    secondMoment (a + b) = secondMoment a + secondMoment b :=
  Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

theorem x200w6_M_single (y : ℤ) (n : ℕ) :
    secondMoment (Finsupp.single y n) = (n : ℤ) * y ^ 2 :=
  Finsupp.sum_single_index (by simp)

theorem x200w6_split (c : ℤ →₀ ℕ) (x : ℤ) (h : 2 ≤ c x) :
    c = (c - Finsupp.single x 2) + Finsupp.single x 2 := by
  refine (tsub_add_cancel_of_le ?_).symm
  intro y
  rw [Finsupp.single_apply]
  split_ifs with hy
  · subst hy
    exact h
  · exact Nat.zero_le _

theorem x200w6_step (c : ℤ →₀ ℕ) (x : ℤ) (h : 2 ≤ c x) (s₁ s₂ : ℤ)
    (h1 : s₁ = -1 ∨ s₁ = 1) (h2 : s₂ = -1 ∨ s₂ = 1) :
    totalChips (fire c x s₁ s₂) = totalChips c ∧
      secondMoment (fire c x s₁ s₂) = secondMoment c + 2 + 2 * (s₁ + s₂) * x := by
  have hc := x200w6_split c x h
  have e1 : s₁ ^ 2 = 1 := by rcases h1 with rfl | rfl <;> norm_num
  have e2 : s₂ ^ 2 = 1 := by rcases h2 with rfl | rfl <;> norm_num
  constructor
  · unfold fire
    conv_rhs => rw [hc]
    rw [x200w6_T_add, x200w6_T_add, x200w6_T_add, x200w6_T_single, x200w6_T_single,
      x200w6_T_single]
  · unfold fire
    conv_rhs => rw [hc]
    rw [x200w6_M_add, x200w6_M_add, x200w6_M_add, x200w6_M_single, x200w6_M_single,
      x200w6_M_single]
    push_cast
    linear_combination e1 + e2

theorem x200w6_sol : type_of% @main := by
  intro c x h
  refine ⟨fun s₁ s₂ h1 h2 => x200w6_step c x h s₁ s₂ h1 h2, ?_⟩
  rw [(x200w6_step c x h (-1) (-1) (Or.inl rfl) (Or.inl rfl)).2,
    (x200w6_step c x h (-1) 1 (Or.inl rfl) (Or.inr rfl)).2,
    (x200w6_step c x h 1 (-1) (Or.inr rfl) (Or.inl rfl)).2,
    (x200w6_step c x h 1 1 (Or.inr rfl) (Or.inr rfl)).2]
  ring

end OMA.S_mo_136580

theorem OMA.solution : type_of% @OMA.S_mo_136580.main := OMA.S_mo_136580.x200w6_sol
