import OMAStatements.S_arxiv_2209_06757

open scoped Matrix Matrix.Norms.L2Operator
open OMA.S_arxiv_2209_06757

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757.main := by
  intro n A₀ Aτ τ _hτ root ⟨v, hv, heig⟩
  let M := characteristicMatrix A₀ Aτ τ root
  let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    exact congrArg WithLp.ofLp h0
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hle : ‖M.toEuclideanLin w‖ ≤ ‖M‖ * ‖w‖ := by
    rw [Matrix.l2_opNorm_def]
    exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm w
  have hmul : M.toEuclideanLin w = root • w := by
    change WithLp.toLp 2 (M *ᵥ v) = root • WithLp.toLp 2 v
    rw [heig]
    rfl
  rw [hmul, norm_smul] at hle
  exact le_of_mul_le_mul_right hle hwpos
