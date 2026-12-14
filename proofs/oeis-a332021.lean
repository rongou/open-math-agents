import OMAStatements.S_oeis_a332021

open OMA.S_oeis_a332021

theorem OMA.solution : type_of% @OMA.S_oeis_a332021.main := by
  classical
  intro hres
  have hnon (m : ℕ) : nonresidue m ↔ ¬ residue m := by
    refine ⟨And.right, fun hn ↦ ⟨fun hz ↦ hn ?_, hn⟩⟩
    change IsSquare (m : ZMod (primeAt m))
    rw [hz]
    exact ⟨0, by simp⟩
  have hcount (x : ℝ) : residueCount x + nonresidueCount x = ⌊x⌋₊ := by
    unfold residueCount nonresidueCount
    have hfilter :
        (Finset.Icc 1 ⌊x⌋₊).filter nonresidue =
          (Finset.Icc 1 ⌊x⌋₊).filter (fun m ↦ ¬ residue m) := by
      ext m
      simp only [Finset.mem_filter, hnon]
    rw [hfilter, Finset.card_filter_add_card_filter_not]
    simp
  have hfloor :
      Filter.Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop
  rw [← show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  refine (hfloor.sub hres).congr fun x ↦ ?_
  have hcast : (residueCount x : ℝ) + (nonresidueCount x : ℝ) = (⌊x⌋₊ : ℝ) := by
    exact_mod_cast hcount x
  change (⌊x⌋₊ : ℝ) / x - (residueCount x : ℝ) / x = (nonresidueCount x : ℝ) / x
  rw [← hcast, add_div, add_sub_cancel_left]
