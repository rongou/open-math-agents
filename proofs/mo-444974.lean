import OMAStatements.S_mo_444974

open OMA.S_mo_444974

private theorem noHigherRank {K L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [Archimedean L] (v : K → L) : ¬ HigherRank v := by
  rintro ⟨x, y, hx, _, hy⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v y) hx
  exact hn.not_gt (hy n)

private theorem ordinaryAbs (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    OrderedAbsoluteValue (abs : K → K) ∧ ¬ Ultrametric (abs : K → K) := by
  refine ⟨⟨abs_nonneg, fun _ => abs_eq_zero, abs_one, abs_mul, abs_add_le⟩, ?_⟩
  intro h
  have h' := h (1 : K) 1
  have hp : (0 : K) ≤ 1 + 1 := by positivity
  rw [abs_of_nonneg hp, abs_one, max_self] at h'
  linarith

private theorem hyperrealHigherRank : HigherRank (abs : Hyperreal → Hyperreal) := by
  have h2 : (1 : Hyperreal) < 2 := one_lt_two
  refine ⟨2, Hyperreal.omega, ?_, ?_, ?_⟩
  · simpa only [abs_of_pos (zero_lt_one.trans h2)] using h2
  · simpa only [Hyperreal.abs_omega] using (by exact_mod_cast Hyperreal.coe_lt_omega 1 : (1 : Hyperreal) < Hyperreal.omega)
  · intro n
    rw [abs_of_pos (zero_lt_one.trans h2), Hyperreal.abs_omega]
    exact_mod_cast Hyperreal.coe_lt_omega ((2 : ℝ) ^ n)

theorem OMA.solution : type_of% @OMA.S_mo_444974.main := by
  exact ⟨fun K L _ _ _ _ v => noHigherRank v, fun K _ _ _ => ordinaryAbs K, hyperrealHigherRank⟩

