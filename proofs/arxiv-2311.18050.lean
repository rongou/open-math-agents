import OMAStatements.S_arxiv_2311_18050

-- Problem: Refined Harder-Narasimhan filtrations in moduli theory
-- Upstream: formal-conjectures statements/arxiv-2311.18050.lean:0 (declaration OMA.S_arxiv_2311_18050.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _hsym hpos S hne γ hγ
  obtain ⟨x0, hx0⟩ := hne
  have hγ0 : γ ≠ 0 := by
    intro h
    have := hγ x0 hx0
    rw [h] at this
    simp at this
  have hq : B γ γ ≠ 0 := (hpos γ hγ0).ne'
  have hqpos : 0 < B γ γ := hpos γ hγ0
  rw [convexHull_vadd, Set.mem_vadd_set_iff_neg_vadd_mem, Finset.mem_convexHull']
  have e : -(-(B γ γ)⁻¹ • γ) +ᵥ (0 : N) = (B γ γ)⁻¹ • γ := by
    simp [vadd_eq_add]
  rw [e]
  constructor
  · rintro ⟨w, hw0, hw1, hw⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hqpos.le (hw0 x hx), ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hw, smul_smul, mul_inv_cancel₀ hq, one_smul]
  · rintro ⟨c, hc0, hc⟩
    have hsum : B γ γ = ∑ x ∈ S, c x := by
      have h1 : B γ γ = B γ (∑ x ∈ S, c x • x) := by rw [hc]
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, hγ x hx, smul_eq_mul, mul_one]
    refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.mpr hqpos.le) (hc0 x hx), ?_, ?_⟩
    · rw [← Finset.mul_sum, ← hsum, inv_mul_cancel₀ hq]
    · simp only [mul_smul]
      rw [← Finset.smul_sum, hc]
