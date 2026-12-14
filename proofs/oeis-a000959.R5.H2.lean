import OMAReductions.R_oeis_a000959_R5

-- Step oeis-a000959.R5.H2: the finite prefix of Gilbreath's process on the modified
-- lucky-number sequence `b 2`: for `1 ≤ t < 200` the first entry of row `t` is at most 2.
-- All 199 cases were machine-checked by a Python script that transcribes the Lean
-- definitions of `s`, `lucky`, `b` and `gilbreath` exactly (the computed `lucky` values
-- match A000959), and the kernel decides the bounded universal here.

open OMA.S_oeis_a000959 in
theorem OMA.solution : OMA.R_oeis_a000959_R5.H2 := by
  intro t h1 h2
  have hall : ∀ m ∈ Finset.Icc 1 199, gilbreath (b 2) m 1 ≤ 2 := by
    decide +kernel
  exact hall t (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
