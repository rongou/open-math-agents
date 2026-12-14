import OMAStatements.S_mo_443018

-- Problem: Passage N → Z → Q → R (MathOverflow 443018)
-- Proves the universal properties of ℕ (free AddMonoid), ℤ (group completion of ℕ),
-- ℚ (fraction field of ℤ), and divisibility + essentiality of ℤ ↪ ℚ.

theorem OMA.solution : type_of% @OMA.S_mo_443018.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _
    constructor
    · intro f g hfg
      ext
      exact hfg
    · intro m
      refine ⟨{ toFun := fun n => n • m
                map_zero' := zero_nsmul m
                map_add' := fun a b => add_nsmul m a b }, ?_⟩
      exact one_nsmul m
  · intro G _
    constructor
    · intro f g hfg
      ext
      exact congrArg (fun h : ℕ →+ G => h 1) hfg
    · intro h
      let f : ℤ →+ G :=
        { toFun := fun z => z • h 1
          map_zero' := zero_zsmul (h 1)
          map_add' := fun a b => add_zsmul (h 1) a b }
      refine ⟨f, ?_⟩
      ext
      simp [f]
  · intro K _ f hf
    have hchar : CharZero K := by
      refine ⟨fun a b hab => ?_⟩
      have h1 : f (a : ℤ) = f (b : ℤ) := by
        simpa only [map_natCast] using hab
      exact Int.ofNat.inj (hf h1)
    refine ⟨Rat.castHom K, ?_, ?_⟩
    · ext z
      simp
    · intro g _
      ext q
      rw [← Rat.num_div_den q, map_div₀, map_div₀]
      simp
  · intro n hn q
    refine ⟨q / (n : ℚ), ?_⟩
    rw [zsmul_eq_mul]
    have hn' : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
    exact mul_div_cancel₀ q hn'
  · intro H ⟨q, hqH, hq0⟩
    refine ⟨q.num, Rat.num_ne_zero.mpr hq0, ?_⟩
    have hmem : q.den • q ∈ H := H.nsmul_mem hqH q.den
    have heq : q.den • q = (q.num : ℚ) := by
      rw [nsmul_eq_mul]
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      calc
        (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [Rat.num_div_den]
        _ = (q.num : ℚ) := mul_div_cancel₀ (q.num : ℚ) hden
    rwa [heq] at hmem
