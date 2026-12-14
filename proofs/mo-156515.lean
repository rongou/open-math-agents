import OMAStatements.S_mo_156515

-- Credit: @Oceanswave

open OMA.S_mo_156515

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156515.main) := by
  intro hmain
  have hminA : ∀ α β : ℝ, 0 < α → 2 * α ≤ β →
      IsLeast (Set.range fun t => α * edgeCost (1 - t) + β * edgeCost t) (11 / 10 * α) := by
    intro α β hα hβ
    refine ⟨⟨0, by simp [edgeCost]; ring⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only [edgeCost]
    have h1 : 1 - t ≤ |1 - t| := le_abs_self (1 - t)
    have h2 : t ≤ |t| := le_abs_self t
    have h3 : 0 ≤ |t| := abs_nonneg t
    have h4 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  have hminB : ∀ α β : ℝ, 0 < α → 2 * α ≤ β →
      IsLeast (Set.range fun t => β * edgeCost (1 - t) + α * edgeCost t) (11 / 10 * α) := by
    intro α β hα hβ
    refine ⟨⟨1, by simp [edgeCost]; ring⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h := (hminA α β hα hβ).2 ⟨1 - t, rfl⟩
    simpa [sub_sub_cancel, add_comm] using h
  have hcost : ∀ a : ℝ, 4 ≤ a → CostData a 1 1 (11 / 10 * (1 + 1)) (11 / 10 * 1) (11 / 10 * 1) := by
    intro a ha
    refine ⟨hminB (1 + 1) a (by norm_num) (by linarith),
      hminA 1 (a + 1) (by norm_num) (by linarith),
      hminB 1 (a + 1) (by norm_num) (by linarith)⟩
  have heq := hmain 10 1 1 20 1 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ⟨11 / 10 * (1 + 1), 11 / 10 * 1, 11 / 10 * 1, hcost 10 (by norm_num), hcost 20 (by norm_num)⟩
  have h10 : (10 : ℝ) = 20 := congrArg Prod.fst heq
  norm_num at h10
