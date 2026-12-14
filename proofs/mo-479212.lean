import OMAStatements.S_mo_479212

open OMA.S_mo_479212

theorem OMA.solution : type_of% @OMA.S_mo_479212.main := by
  intro d f _ _
  constructor
  · rintro ⟨v, K, F, hv, h0, h1, hd⟩
    refine ⟨F, K, h0, h1, ?_, fun x => (hd 0 x).differentiableAt, ?_⟩
    · intro s t x
      have key : ∀ s', (fun s => F (s + t) x) s' = (fun s => F s (F t x)) s' := by
        intro s'
        have hmem : s' ∈ Set.Ioo (-(|s'| + 1)) (|s'| + 1) := by
          constructor
          · have := neg_abs_le s'
            linarith
          · have := le_abs_self s'
            linarith
        have h0mem : (0:ℝ) ∈ Set.Ioo (-(|s'| + 1)) (|s'| + 1) := by
          constructor
          · have := abs_nonneg s'
            linarith
          · have := abs_nonneg s'
            linarith
        refine ODE_solution_unique_of_mem_Ioo (v := fun _ => v) (s := fun _ => Set.univ)
          (K := K) (f := fun s => F (s + t) x) (g := fun s => F s (F t x))
          (fun _ _ => hv.lipschitzOnWith) h0mem ?_ ?_ ?_ hmem
        · intro r _
          exact ⟨HasDerivAt.comp_add_const r t (hd (r + t) x), Set.mem_univ _⟩
        · intro r _
          exact ⟨hd r (F t x), Set.mem_univ _⟩
        · simp [h0]
      exact key s
    · have : (fun x => deriv (fun t => F t x) 0) = v := by
        funext x
        rw [(hd 0 x).deriv, h0]
        rfl
      rw [this]
      exact hv
  · rintro ⟨F, K, h0, h1, hgrp, hdiff, hlip⟩
    refine ⟨fun x => deriv (fun t => F t x) 0, K, F, hlip, h0, h1, ?_⟩
    intro t x
    have h1' : HasDerivAt (fun h => F h (F t x)) (deriv (fun t' => F t' (F t x)) 0) (t - t) := by
      rw [sub_self]
      exact (hdiff (F t x)).hasDerivAt
    have h2 := HasDerivAt.comp_sub_const t t h1'
    have hfun : (fun s => F s x) = (fun s => F (s - t) (F t x)) := by
      funext s
      rw [← hgrp, sub_add_cancel]
    rw [hfun]
    exact h2
