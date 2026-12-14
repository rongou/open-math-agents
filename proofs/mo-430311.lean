import OMAStatements.S_mo_430311

/-!
# Proof of mo-430311

Part 1: If `f` is universal in the strip `1/2 < Re s < 1` and `g` tends to zero within
`1/2 ≤ Re z ≤ 1` as `Im z → +∞`, then `f + g` is universal. Given compact `K`, bound
`‖s‖ ≤ R` on `K` so `Im s ≥ -R`, choose `Tg` so `‖g z‖ < ε / 2` for `Im z ≥ Tg`, and
pick a shift `t ≥ max T (Tg + R)` making `‖f (s + t * I) - h s‖ < ε / 2` on `K`. The
triangle inequality gives `‖(f + g) (s + t * I) - h s‖ < ε`.

Part 2: For `g z = 1 / (z ^ 2 + 1)`, taking `T = 1 / ε + 2` gives `‖z‖ ≥ Im z ≥ T`,
so `‖z ^ 2 + 1‖ ≥ ‖z‖ ^ 2 - 1 > 1 / ε` and hence `‖1 / (z ^ 2 + 1)‖ < ε`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430311.main := by
  constructor
  · intro f g hf hg K hK hKstrip h hhcont hhdiff hhnz ε hε T
    obtain ⟨Tg, hTg⟩ := hg (ε / 2) (half_pos hε)
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨t, ht, hft⟩ := hf K hK hKstrip h hhcont hhdiff hhnz (ε / 2) (half_pos hε)
      (max T (Tg + R))
    refine ⟨t, le_trans (le_max_left _ _) ht, ?_⟩
    intro s hs
    have hsR : ‖s‖ ≤ R := mem_closedBall_zero_iff.mp (hR hs)
    have hsim : -s.im ≤ R := ((neg_le_abs s.im).trans (Complex.abs_im_le_norm s)).trans hsR
    have hstrip := hKstrip s hs
    have htTg : Tg + R ≤ t := le_trans (le_max_right _ _) ht
    set z : ℂ := s + (t : ℂ) * Complex.I
    have hzre : z.re = s.re := by simp [z]
    have hzim : z.im = s.im + t := by simp [z]
    have hgz : ‖g z‖ < ε / 2 := hTg z (by linarith) (by linarith) (by linarith)
    have hfs : ‖f z - h s‖ < ε / 2 := hft s hs
    have heq : (f + g) z - h s = (f z - h s) + g z := by
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · intro ε hε
    refine ⟨1 / ε + 2, ?_⟩
    intro z _ _ hzT
    have hεpos : 0 < 1 / ε := one_div_pos.mpr hε
    have hr : 1 / ε + 2 ≤ ‖z‖ :=
      hzT.trans ((le_abs_self z.im).trans (Complex.abs_im_le_norm z))
    have hsub : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 + 1‖ := by
      have htri := norm_sub_le (z ^ 2 + 1) (1 : ℂ)
      rw [add_sub_cancel_right, norm_pow, norm_one] at htri
      linarith
    have hgt : 1 / ε < ‖z ^ 2 + 1‖ := by nlinarith
    have hpos : 0 < ‖z ^ 2 + 1‖ := hεpos.trans hgt
    rw [norm_div, norm_one, div_lt_iff₀ hpos]
    have hmul : 1 < ‖z ^ 2 + 1‖ * ε := (div_lt_iff₀ hε).mp hgt
    linarith
