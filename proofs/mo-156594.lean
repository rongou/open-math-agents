import OMAStatements.S_mo_156594
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_156594.main := by
  refine ⟨fun u p₀ p₁ p₂ y₀ y₁ hu hp => ?_, fun u p₀ p₁ p₂ hp => ?_, ?_⟩
  · simp only [mul_pow]
    linear_combination y₀ ^ 5 * hp + y₁ ^ 5 * hu
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h4 := congrFun h 4
    simp at h0 h1 h2 h4
    refine Prod.ext ?_ h4
    by_cases hp0 : p₀ = 0
    · by_cases hp1 : p₁ = 0
      · have hp2 : p₂ ≠ 0 := fun h' => hp (by simp [hp0, hp1, h'])
        exact h2.resolve_right hp2
      · exact h1.resolve_right hp1
    · exact h0.resolve_right hp0
  · have hc : ∀ t : ℂ, ∃ c : ℂ, c ^ 5 = -(1 + t ^ 5) := fun t =>
      IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
    choose c hc using hc
    refine Set.infinite_of_injective_forall_mem (f := fun t : ℂ => (t, c t)) ?_ ?_
    · intro s t h
      exact congrArg Prod.fst h
    · intro t
      show 1 + t ^ 5 + c t ^ 5 = 0
      linear_combination hc t
