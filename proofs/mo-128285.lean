import OMAStatements.S_mo_128285
import Mathlib
open Filter Topology
open scoped Matrix.Norms.Operator
theorem OMA.solution : type_of% @OMA.S_mo_128285.main := by
  intro d inst M hM
  exact spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (M.map Complex.ofRealHom)
