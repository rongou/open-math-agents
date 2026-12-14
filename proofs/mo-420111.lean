import OMAStatements.S_mo_420111

/-!
Write `Δ = d δ + δ d`. Since `d² = 0` and `δ² = 0`, `Δ` commutes with `d` and `δ`, so both preserve
the eigenspace `E`. On `E`, `x = μ⁻¹ • Δ x = d (μ⁻¹ • δ x) + μ⁻¹ • δ (d x)`, which gives (c), and
when `d x = 0` it shows `x = d (μ⁻¹ • δ x)` with `μ⁻¹ • δ x ∈ E`.
-/

-- One refine over the four claims after unfolding eigenspace membership; the two claims that
-- μ⁻¹ • δ x lies in E share one simpa applied to δ of the eigen-equation.
theorem OMA.solution : type_of% @OMA.S_mo_420111.main := fun d δ hd hδ μ hμ => by
  simp only [Module.End.mem_eigenspace_iff]
  refine ⟨fun x h => by simpa [hd] using congrArg d h, fun x h => ?_, fun x h => by simp_all [← smul_add],
    fun x h => ⟨fun h0 => ⟨μ⁻¹ • δ x, ?_, by simp_all⟩, fun ⟨y, _, e⟩ => e ▸ hd y⟩⟩ <;>
  simpa [hδ, hμ] using congrArg (μ⁻¹ • δ ·) h
