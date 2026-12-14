import OMAStatements.S_mo_169010
import Mathlib

/-!
The payoff of a policy `p` against the revelation `b` is `p b`. The point mass at `b` is a policy
with payoff `1`, which is optimal because `p b ≤ ∑ a, p a = 1`. A policy optimal for every
revelation would satisfy `p b ≥ 1` for all `b`, so its total mass would be at least the number
of actions, which is at least `2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_169010.main := by
  intro A _ _ hA
  have hpay : ∀ (p : A → ℝ) (b : A), OMA.S_mo_169010.payoff p b = p b := by
    intro p b
    unfold OMA.S_mo_169010.payoff
    simp
  have hq : ∀ b : A, OMA.S_mo_169010.IsPolicy (fun a => if a = b then (1 : ℝ) else 0) := by
    intro b
    refine ⟨fun a => ?_, ?_⟩
    · show (0 : ℝ) ≤ if a = b then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · simp
  constructor
  · intro b
    refine ⟨fun a => if a = b then (1 : ℝ) else 0, hq b, ?_, ?_⟩
    · simp [hpay]
    · intro p hp
      have h1 : p b ≤ ∑ a, p a := Finset.single_le_sum (fun a _ => hp.1 a) (Finset.mem_univ b)
      rw [hp.2] at h1
      simp [hpay, h1]
  · rintro ⟨p, hp, h⟩
    have h1 : ∀ b, 1 ≤ p b := by
      intro b
      have h2 := h b _ (hq b)
      simp only [hpay, if_true] at h2
      exact h2
    have h2 : (Fintype.card A : ℝ) ≤ ∑ a, p a := by
      calc (Fintype.card A : ℝ) = ∑ _a : A, (1 : ℝ) := by simp
        _ ≤ ∑ a, p a := Finset.sum_le_sum fun a _ => h1 a
    rw [hp.2] at h2
    have h3 : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
    linarith
