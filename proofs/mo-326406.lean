import OMAStatements.S_mo_326406

open DihedralGroup

namespace OMA.X_mo_326406

abbrev G := DihedralGroup 4 × Multiplicative (ZMod 2)

def D : Finset G :=
  {(r 0, Multiplicative.ofAdd 0), (r 0, Multiplicative.ofAdd 1),
    (r 1, Multiplicative.ofAdd 0), (r 3, Multiplicative.ofAdd 0),
    (sr 0, Multiplicative.ofAdd 0), (sr 2, Multiplicative.ofAdd 1)}

end OMA.X_mo_326406

open OMA.X_mo_326406

set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, D, 2, by decide,
    by decide +kernel, by decide +kernel, ?_, by decide +kernel, ?_⟩
  · decide +kernel
  · refine ⟨(r 1, 1), (sr 0, 1), ?_⟩
    decide +kernel
