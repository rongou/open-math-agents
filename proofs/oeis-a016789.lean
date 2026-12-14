import OMAStatements.S_oeis_a016789

open OMA.S_oeis_a016789

-- Original proof by @JamesSlash. Previous shortening by @andres-aguilar-dev.
-- Fermat approach previously used by @kyka776.
theorem OMA.solution : type_of% @OMA.S_oeis_a016789.main := by
  intro y
  have h := (ZMod.intCast_eq_intCast_iff' ((y : ℤ) ^ 3) y 3).1 (by simp)
  simp only [a]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(y : ℤ) ^ 3 / 3, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨y / 3, by omega⟩
