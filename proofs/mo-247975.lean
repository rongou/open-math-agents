import OMAStatements.S_mo_247975

open OMA.S_mo_247975
open Set

theorem OMA.solution : type_of% @OMA.S_mo_247975.main := by
  rintro ⟨Φ, f, g, hf, hg, _, h⟩
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hfne : f 1 ≠ f 0 := by
    intro he
    have ha := h 1 h1 1 h1
    have hb := h 0 h0 1 h1
    rw [he] at ha
    linarith
  have hgne : g 1 ≠ g 0 := by
    intro he
    have ha := h 1 h1 1 h1
    have hb := h 1 h1 0 h0
    rw [he] at ha
    linarith
  have hiv (k : ℝ → ℝ) (hk : ContinuousOn k (Icc 0 1)) :
      uIcc (k 0) (k 1) ⊆ k '' Icc 0 1 := by
    have hm : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le (by norm_num)
    rw [← hm]
    exact intermediate_value_uIcc (hm.symm ▸ hk)
  let d := min |f 1 - f 0| (|g 1 - g 0| / 4)
  have hd : 0 < d := by
    apply lt_min (abs_pos.mpr (sub_ne_zero.mpr hfne))
    exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hgne)) (by norm_num)
  have hdf : d ≤ |f 1 - f 0| := min_le_left _ _
  have hdg : d ≤ |g 1 - g 0| / 4 := min_le_right _ _
  let t := if f 0 ≤ f 1 then d else -d
  have htne : t ≠ 0 := by
    dsimp [t]
    split <;> linarith
  have htlow : -d ≤ t := by
    dsimp [t]
    split <;> linarith
  have hthigh : t ≤ d := by
    dsimp [t]
    split <;> linarith
  have hxmem : f 0 + t ∈ uIcc (f 0) (f 1) := by
    by_cases he : f 0 ≤ f 1
    · rw [uIcc_of_le he]
      rw [abs_of_nonneg (sub_nonneg.mpr he)] at hdf
      simp only [t, if_pos he]
      constructor <;> linarith
    · have he' : f 1 ≤ f 0 := le_of_not_ge he
      rw [uIcc_of_ge he']
      rw [abs_of_nonpos (sub_nonpos.mpr he')] at hdf
      simp only [t, if_neg he]
      constructor <;> linarith
  obtain ⟨x, hx, hfx⟩ := hiv f hf hxmem
  have hxpos : 0 < x := by
    by_contra! he
    have hx0 : x = 0 := le_antisymm he hx.1
    rw [hx0] at hfx
    exact htne (by linarith)
  let m := (g 0 + g 1) / 2
  have hymem : m ∈ uIcc (g 0) (g 1) := by
    rcases le_total (g 0) (g 1) with he | he
    · rw [uIcc_of_le he]
      dsimp [m]
      constructor <;> linarith
    · rw [uIcc_of_ge he]
      dsimp [m]
      constructor <;> linarith
  have hzmem : m + t ∈ uIcc (g 0) (g 1) := by
    rcases le_total (g 0) (g 1) with he | he
    · rw [uIcc_of_le he]
      rw [abs_of_nonneg (sub_nonneg.mpr he)] at hdg
      dsimp [m]
      constructor <;> linarith
    · rw [uIcc_of_ge he]
      rw [abs_of_nonpos (sub_nonpos.mpr he)] at hdg
      dsimp [m]
      constructor <;> linarith
  obtain ⟨y, hy, hgy⟩ := hiv g hg hymem
  obtain ⟨z, hz, hgz⟩ := hiv g hg hzmem
  have hypos : 0 < y := by
    by_contra! he
    have hy0 : y = 0 := le_antisymm he hy.1
    rw [hy0] at hgy
    dsimp [m] at hgy
    exact hgne (by linarith)
  have heq : f x + g y = f 0 + g z := by
    rw [hfx, hgy, hgz]
    ring
  have ha := h x hx y hy
  have hb := h 0 h0 z hz
  rw [heq] at ha
  have hp := mul_pos hxpos hypos
  linarith
