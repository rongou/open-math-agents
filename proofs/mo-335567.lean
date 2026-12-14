import OMAStatements.S_mo_335567

open OMA.S_mo_335567

theorem OMA.solution : type_of% @OMA.S_mo_335567.main := by
  intro G _ N₁ M₁ N M K hM nested iwasawa X₁ X _ _ restrict χ₁ χ
    restriction unipotent H₁ H height₁ height x
  obtain ⟨n, hn, m, hm, k, hk, hx⟩ := iwasawa x
  obtain ⟨a, ha, u, hu, huM, hnu⟩ := nested n hn
  ext c
  change H₁ x (restrict c) = H x c
  subst x
  rw [height₁ n hn m hm k hk, restriction c m hm]
  rw [hnu, mul_assoc a u m]
  rw [height a ha (u * m) (M.mul_mem huM (hM hm)) k hk]
  change Multiplicative.toAdd (χ c ⟨m, hM hm⟩) =
    Multiplicative.toAdd (χ c (⟨u, huM⟩ * ⟨m, hM hm⟩))
  rw [map_mul, unipotent c u huM hu, one_mul]
