import OMAStatements.S_mo_473010

open OMA.S_mo_473010

namespace OMA.P_mo_473010

open TensorProduct

theorem contraction_eq_trace {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) (f : V →ₗ[k] V) :
    contraction b f = LinearMap.trace k V f := by
  classical
  rw [LinearMap.trace_eq_matrix_trace k b f, contraction]
  simp only [map_sum, TensorProduct.map_tmul, TensorProduct.comm_tmul, contractLeft_apply,
    LinearMap.id_apply, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

end OMA.P_mo_473010

theorem OMA.solution : type_of% @OMA.S_mo_473010.main := by
  intro k V _ _ _ G W _ _ _ _ _ _ ι κ _ _ b c ρ
  refine ⟨fun g => ?_, ?_, fun f h => ?_, fun a => ?_⟩
  · rw [OMA.P_mo_473010.contraction_eq_trace]
    rfl
  · rw [OMA.P_mo_473010.contraction_eq_trace, map_one, LinearMap.trace_one]
  · rw [OMA.P_mo_473010.contraction_eq_trace, OMA.P_mo_473010.contraction_eq_trace,
      OMA.P_mo_473010.contraction_eq_trace, LinearMap.trace_tensorProduct']
  · rw [OMA.P_mo_473010.contraction_eq_trace, map_smul, LinearMap.trace_id,
      Module.finrank_self]
    simp
