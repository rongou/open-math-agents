import OMAStatements.S_arxiv_2111_11970

open Set Filter MeasureTheory OMA.S_arxiv_2111_11970
open scoped ENNReal Pointwise symmDiff

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, ‖v₀‖ = 1 := exists_norm_eq V zero_le_one
  let φ : G → ℝ := fun g => ‖inner ℂ (π g v₀) v₀‖ ^ 2
  have hφ : Continuous φ := ((hcont v₀).inner (𝕜 := ℂ) continuous_const).norm.pow 2
  have hφone : φ 1 = 1 := by
    simp [φ, inner_self_eq_norm_sq_to_K, hv₀]
  let U : Set G := F 0 ∩ {g | (1 / 2 : ℝ) < φ g}
  have hU : IsOpen U := (hopen 0).inter (isOpen_lt continuous_const hφ)
  have hUone : (1 : G) ∈ U := ⟨hone, by change (1 / 2 : ℝ) < φ 1; rw [hφone]; norm_num⟩
  have hUpos : 0 < μ U := hU.measure_pos μ ⟨1, hUone⟩
  have hlower : ENNReal.ofReal (1 / 2) * μ U ≤ mass μ π v₀ v₀ U := by
    rw [mass, withDensity_apply _ hU.measurableSet]
    calc
      _ = ∫⁻ _ in U, ENNReal.ofReal (1 / 2) ∂μ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ _ := setLIntegral_mono' hU.measurableSet fun g hg =>
        ENNReal.ofReal_le_ofReal (show (1 / 2 : ℝ) ≤ φ g from hg.2.le)
  let d := mass μ π v₀ v₀ (F 0)
  have hd0 : d ≠ 0 := by
    have hpos : 0 < ENNReal.ofReal (1 / 2) * μ U :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hUpos.ne'
    exact (hpos.trans_le (hlower.trans (measure_mono inter_subset_left))).ne'
  have hdtop : d ≠ ∞ := ne_top_of_le_ne_top (hsq v₀ v₀) (measure_mono (subset_univ _))
  have hden (n : ℕ) : d ≤ mass μ π v₀ v₀ (F n) := measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hv₀, ?_, ?_⟩
  · intro v w
    refine ⟨mass μ π v w univ / d, ENNReal.div_ne_top (hsq v w) hd0, fun n => ?_⟩
    calc
      _ ≤ mass μ π v w (F n) / d := ENNReal.div_le_div_left (hden n) _
      _ ≤ _ := ENNReal.div_le_div_right (measure_mono (subset_univ _)) d
  · intro v w K hK ε hε
    let ν := mass μ π v w
    have hFc : Antitone (fun n => (F n)ᶜ) := fun _ _ h => compl_subset_compl.mpr (hmono h)
    have htail : (⨅ n, ν (F n)ᶜ) = 0 := by
      rw [← hFc.measure_iInter (μ := ν) (fun n => (hopen n).measurableSet.compl.nullMeasurableSet)
        ⟨0, ne_top_of_le_ne_top (hsq v w) (measure_mono (subset_univ _))⟩,
        ← compl_iUnion, hcover, compl_univ, measure_empty]
    obtain ⟨L, hL⟩ : ∃ L, ν (F L)ᶜ < ε * d := by
      apply iInf_lt_iff.mp
      rw [htail]
      exact ENNReal.mul_pos hε.ne' hd0
    have hprod : IsCompact (K * closure (F L) * K⁻¹) := (hK.mul (hcompact L)).mul hK.inv
    obtain ⟨N, hN⟩ := hprod.elim_directed_cover F hopen (hcover ▸ subset_univ _)
      (fun i j => ⟨max i j, hmono (le_max_left i j), hmono (le_max_right i j)⟩)
    refine eventually_atTop.2 ⟨max L N, ?_⟩
    intro n hn a ha b hb
    have hsymm : F n ∆ shifted (F n) a b ⊆ (F L)ᶜ := by
      intro g hg hgL
      have hgn : g ∈ F n := hmono ((le_max_left L N).trans hn) hgL
      have hgs : g ∈ shifted (F n) a b :=
        hmono ((le_max_right L N).trans hn) (hN (mul_mem_mul
          (mul_mem_mul hb (subset_closure hgL)) (mem_inv.mpr (by simpa using ha))))
      rcases mem_symmDiff.mp hg with h | h
      · exact h.2 hgs
      · exact h.2 hgn
    calc
      _ ≤ ν (F n ∆ shifted (F n) a b) / d := ENNReal.div_le_div_left (hden n) _
      _ ≤ ε := (ENNReal.div_le_iff hd0 hdtop).mpr ((measure_mono hsymm).trans hL.le)
