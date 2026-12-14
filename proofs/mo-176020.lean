import OMAStatements.S_mo_176020
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_, ?_⟩, fun u t => ?_, fun x y z => ⟨(z - y) / 2, x - z, (z + y) / 2, by ring, by ring, by ring⟩⟩
  · ext i
    fin_cases i <;> simp [OMA.S_mo_176020.F]
  · simpa [OMA.S_mo_176020.F] using hasDerivAt_id' (0 : ℂ)
  · simpa [OMA.S_mo_176020.F] using (hasDerivAt_id' (0 : ℂ)).mul_const t
  · simpa [OMA.S_mo_176020.F] using (hasDerivAt_id' (0 : ℂ)).mul_const (t ^ 2)
  · simp [OMA.S_mo_176020.F]
    ring
