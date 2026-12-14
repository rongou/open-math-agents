import OMAStatements.S_mo_497105

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf5cdebc379c9e9f10a96054ce5a196d9adb24a4/proofs/mo-497105.lean#L15-L22 (via LTS Wiki)
-- Use the published witness and normalize both powers directly in its residue ring.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497105.main) := by
  intro h
  have d : (1040942311 : ℤ) ∣ ((1 : ℕ) : ℤ) := by
    rw [← h 591403862 (by decide)]
    apply Int.dvd_coe_gcd <;>
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1040942311).mp <;>
      push_cast <;> reduce_mod_char
  norm_num at d
