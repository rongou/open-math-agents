import OMAStatements.S_arxiv_2601_04872

-- Proof against a statement another account has sent (pull request 139348); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2601_04872.main)`.

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04872.main := by
  intro Γ _ H J hs
  have hsup : H ⊔ J = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨h, hh⟩ := hs (g : Γ ⧸ J)
    have h1 : (h : Γ)⁻¹ * g ∈ J := QuotientGroup.eq.mp hh
    have h2 : g = (h : Γ) * ((h : Γ)⁻¹ * g) := by group
    rw [h2]
    exact Subgroup.mul_mem_sup h.2 h1
  rw [Subgroup.inf_relIndex_right, ← Subgroup.relIndex_sup_left J H, hsup,
    Subgroup.relIndex_top_right]
