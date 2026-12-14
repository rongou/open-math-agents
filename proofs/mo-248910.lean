import OMAStatements.S_mo_248910

open Filter Topology Real

theorem OMA.solution : type_of% @OMA.S_mo_248910.main := by
  intro a b r s C δ hC hδ ha hr h
  let D := C + 1
  have hD : 0 < D := by dsimp [D]; linarith
  let u : ℝ := 1 / (2 * D)
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨4 * D, min δ (u ^ 2), by positivity, lt_min hδ (by positivity), ?_⟩
  intro η hη hε
  have hηδ := hε.trans_le (min_le_left _ _)
  have hηu := hε.trans_le (min_le_right _ _)
  have hsq := sq_sqrt hη.le
  have hpos := sqrt_pos.2 hη
  have hsu : sqrt η < u := by
    by_contra! hh
    nlinarith
  have hhalf : D * η ≤ sqrt η / 2 := by
    have huD : u * D = 1 / 2 := by dsimp [u]; field_simp
    nlinarith
  have hsmall : ∀ᶠ N in atTop, |r η N| < η := by
    have he := (hr η hη).eventually (Ioo_mem_nhds (neg_lt_zero.mpr hη) hη)
    filter_upwards [he] with N hN
    exact abs_lt.mpr hN
  filter_upwards [h η hη hηδ, hsmall] with N hN hR
  have habs : |a η N| ≤ D * η := by
    rw [ha]
    calc
      |r η N + s η N| ≤ |r η N| + |s η N| := abs_add_le _ _
      _ ≤ D * η := by dsimp [D]; linarith [hN.2]
  have hb : sqrt η / 4 ≤ b η N := by
    linarith [hN.1, le_abs_self (a η N)]
  have hbpos : 0 < b η N := by linarith
  refine ⟨hbpos, ?_⟩
  rw [abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos]
  calc
    |a η N| ≤ D * η := habs
    _ = (4 * D * sqrt η) * (sqrt η / 4) := by
      calc
        D * η = D * (sqrt η) ^ 2 := by rw [hsq]
        _ = _ := by ring
    _ ≤ (4 * D * sqrt η) * b η N := by gcongr
