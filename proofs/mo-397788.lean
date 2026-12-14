import OMAStatements.S_mo_397788

-- Problem: L^p-convergence of submartingale (MathOverflow 397788)
-- Upstream: formal-conjectures statements/mo-397788.lean (declaration OMA.S_mo_397788.main)
-- Credit: @yhay81
-- (⇒) Lp convergence gives uniform integrability (Vitali) and a uniform Lp bound (the tail is
-- within 1 of the limit, the first N terms are finite). (⇐) A uniformly integrable family is
-- bounded in Lp, hence in L¹, so the submartingale converges a.e. (Doob) to its limit process,
-- which is in Lp; Vitali's theorem turns a.e. convergence into Lp convergence.

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_397788.main := by
  intro Ω m0 μ _ ℱ X p hp hp' hsub hX
  constructor
  · rintro ⟨Y, hY, hT⟩
    refine ⟨fun k => (hX k).1, unifIntegrable_of_tendsto_Lp hp hp' hX hY hT, ?_⟩
    have hb : ∀ k, eLpNorm (X k) p μ ≤ eLpNorm (X k - Y) p μ + eLpNorm Y p μ := by
      intro k
      calc eLpNorm (X k) p μ = eLpNorm ((X k - Y) + Y) p μ := by simp
        _ ≤ _ := eLpNorm_add_le ((hX k).1.sub hY.1) hY.1 hp
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 hT) 1 one_pos
    refine ⟨(∑ k ∈ Finset.range N, (eLpNorm (X k) p μ).toNNReal) + 1 +
      (eLpNorm Y p μ).toNNReal, fun k => ?_⟩
    push_cast
    rw [ENNReal.coe_toNNReal hY.2.ne]
    by_cases hk : k < N
    · have h1 : eLpNorm (X k) p μ ≤ ∑ j ∈ Finset.range N, ((eLpNorm (X j) p μ).toNNReal : ENNReal) := by
        rw [← ENNReal.coe_toNNReal (hX k).2.ne]
        exact Finset.single_le_sum (f := fun j => ((eLpNorm (X j) p μ).toNNReal : ENNReal))
          (fun _ _ => zero_le) (Finset.mem_range.2 hk)
      calc eLpNorm (X k) p μ ≤ _ := h1
        _ ≤ _ := le_add_right (le_add_right le_rfl)
    · push Not at hk
      calc eLpNorm (X k) p μ ≤ 1 + eLpNorm Y p μ := (hb k).trans (add_le_add (hN k hk) le_rfl)
        _ ≤ _ := by rw [add_assoc]; exact le_add_left le_rfl
  · intro hUI
    obtain ⟨C, hC⟩ := hUI.2.2
    have hbdd : ∀ n, eLpNorm (X n) 1 μ ≤ C := fun n =>
      (eLpNorm_le_eLpNorm_of_exponent_le hp (hX n).1).trans (hC n)
    have ae := hsub.ae_tendsto_limitProcess hbdd
    have hY : MemLp (ℱ.limitProcess X μ) p μ := hUI.memLp_of_ae_tendsto ae
    exact ⟨_, hY, tendsto_Lp_finite_of_tendstoInMeasure hp hp' (fun n => hUI.1 n) hY hUI.2.1
      (tendstoInMeasure_of_tendsto_ae (fun n => hUI.1 n) ae)⟩
