import OMAStatements.S_mo_272031

-- Credit: @bigdegenenergy

open Set MeasureTheory OMA.S_mo_272031
open scoped ContDiff Manifold Topology

namespace OMA.R_mo_272031_R1

/-- For a compact acting group, the reciprocal of its Haar mass is itself a cut-off.
This special case needs no smoothness or prior cut-off existence. -/
def H1 : Prop :=
  ∀ {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [TopologicalSpace M]
    [MulAction G M] [ContinuousSMul G M]
    (μ : Measure G) [Measure.IsHaarMeasure μ],
    IsCutOff μ (fun _ : M => (μ.real univ)⁻¹)

/-- The remaining analytic estimate for the translation example: compact smooth
probability densities on the line have a uniform weighted derivative lower bound. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ → ℝ,
    ContDiff ℝ ∞ u → HasCompactSupport u → (∀ x, 0 ≤ u x) →
    (∫ x : ℝ, u x) = 1 → ∃ x : ℝ, δ ≤ Real.exp (x ^ 2) * |deriv u x|

/-- For noncompact groups, the remaining construction is to arrange compact positive
superlevel sets while preserving smoothness and the orbit normalization. -/
def H3 : Prop :=
  ∀ {G M E H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [NoncompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [IsManifold I ∞ M] [MulAction G M] [ProperSMul G M]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ],
    (∀ g : G, ContMDiff I I ∞ (fun x : M => g • x)) →
    (∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ IsCutOff μ u) →
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ IsCutOff μ f ∧
      ∀ ε > (0 : ℝ), IsCompact {x : M | ε ≤ f x}

/-- The quotient map is closed, and its fibers are continuous images of the compact group. -/
theorem compact_group_cutoff : H1 := by
  intro G M _ _ _ _ _ _ _ _ μ _
  have hp : IsProperMap (orbitProjection (G := G) (M := M)) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨continuous_quotient_mk', MulAction.isClosedMap_quotient, ?_⟩
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    have heq : orbitProjection (G := G) ⁻¹' {orbitProjection (G := G) x} =
        range (fun g : G => g • x) := by
      ext y
      change (orbitProjection (G := G) y = orbitProjection (G := G) x) ↔
        ∃ g : G, g • x = y
      exact Quotient.eq'
    change IsCompact (orbitProjection (G := G) ⁻¹' {orbitProjection (G := G) x})
    rw [heq]
    exact isCompact_range (continuous_id.smul continuous_const)
  have hm : 0 < μ.real univ := measureReal_univ_pos
  refine ⟨fun _ => inv_nonneg.mpr hm.le, ⟨_, fun _ => le_rfl⟩, ?_, ?_⟩
  · intro K hK
    rw [inter_comm]
    exact (hp.isCompact_preimage hK).inter_right (isClosed_tsupport _)
  · intro x
    rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hm.ne']

private theorem translation_proper : IsProperMap translationGraph := by
  let r : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (p.1.1 - p.2.1, p.2)
  have hr : Continuous r := (continuous_fst.fst.sub continuous_snd.fst).prodMk continuous_snd
  have hrg : Function.LeftInverse r translationGraph := by
    rintro ⟨a, x, y⟩
    simp [r, translationGraph]
  have hg : Continuous translationGraph := by
    unfold translationGraph
    exact ((continuous_fst.add continuous_snd.fst).prodMk continuous_snd.snd).prodMk
      continuous_snd
  exact (hrg.isClosedEmbedding hr hg).isProperMap

private theorem no_fading_of_slice_bound (h : H2) :
    ¬ ∃ f : ℝ × ℝ → ℝ, TranslationCutOff f ∧ GaussianFades f := by
  rintro ⟨f, ⟨hs, hnonneg, _, hsupp, hmass⟩, hfade⟩
  obtain ⟨δ, hδ, hbound⟩ := h
  obtain ⟨K, hK, hsmall⟩ := hfade δ hδ
  obtain ⟨b, hb⟩ := (hK.image continuous_snd).bddAbove
  let y : ℝ := b + 1
  have hy : ∀ x : ℝ, (x, y) ∉ K := by
    intro x hx
    have hby : y ≤ b := hb (mem_image_of_mem Prod.snd hx)
    dsimp [y] at hby
    linarith
  let j : ℝ → ℝ × ℝ := fun t => (t, y)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  have hji : Function.LeftInverse Prod.fst j := fun _ => rfl
  have hc : IsCompact (j ⁻¹' (tsupport f ∩ Prod.snd ⁻¹' {y})) :=
    (hji.isClosedEmbedding continuous_fst hj).isProperMap.isCompact_preimage
      (hsupp {y} isCompact_singleton)
  have hcs : HasCompactSupport (fun t => f (t, y)) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro t ht
    exact ⟨subset_tsupport f ht, rfl⟩
  obtain ⟨x, hx⟩ := hbound (fun t => f (t, y))
    (hs.comp (contDiff_id.prodMk contDiff_const)) hcs (fun t => hnonneg (t, y)) (hmass y)
  have hn : Real.exp (x ^ 2) * |deriv (fun t => f (t, y)) x| ≤
      GaussianDifferentialNorm f x y := by
    rw [← abs_of_pos (Real.exp_pos (x ^ 2)), ← abs_mul]
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  exact (not_lt_of_ge (hx.trans hn)) (hsmall x y (hy x))

/-- Truncate on the value axis, using a smooth multiplier which is zero up to
`ε / 2` and one from `ε` onwards. The truncated function need not be normalized. -/
private theorem approximate_superlevels {M E H : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hn : ∀ x, 0 ≤ f x)
    (hc : ∀ ε > (0 : ℝ), IsCompact {x : M | ε ≤ f x})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧ HasCompactSupport v ∧
      ∀ x, |f x - v x| < ε := by
  have hsub : Ici ε ⊆ Ioi (ε / 2) := fun x hx =>
    (half_lt_self hε).trans_le (mem_Ici.mp hx)
  obtain ⟨b, hbs, hbr, hbSupp, hbOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ) (n := ⊤)
      isOpen_Ioi isClosed_Ici hsub
  refine ⟨fun x => f x * b (f x), hf.mul (hbs.comp hf), ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (hc (ε / 2) (half_pos hε))
    intro x hx
    have hb : b (f x) ≠ 0 := by
      intro hz
      exact hx (by simp [hz])
    have hmem : f x ∈ Ioi (ε / 2) := hbSupp ▸ (show f x ∈ Function.support b from hb)
    exact le_of_lt (mem_Ioi.mp hmem)
  · intro x
    change |f x - f x * b (f x)| < ε
    by_cases hx : ε ≤ f x
    · rw [(hbOne (f x)).mp hx, mul_one, sub_self, abs_zero]
      exact hε
    · have hb : b (f x) ∈ Icc (0 : ℝ) 1 := hbr (mem_range_self _)
      have hp := mul_nonneg (hn x) hb.1
      have hu : f x * b (f x) ≤ f x := mul_le_of_le_one_right (hn x) hb.2
      rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      exact (sub_le_self _ hp).trans_lt (lt_of_not_ge hx)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_272031.main := by
  intro h1 h2 h3
  refine ⟨translation_proper, no_fading_of_slice_bound h2, ?_⟩
  intro G M E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _ _ μ _ _ haction hex
  by_cases hg : CompactSpace G
  · let _ : CompactSpace G := hg
    let a : ℝ := (μ.real univ)⁻¹
    exact ⟨fun _ => a, contMDiff_const, h1 μ, fun ε hε =>
      ⟨fun _ => a, contMDiff_const, Or.inl ⟨a, fun _ => rfl⟩,
        fun _ => by simpa only [sub_self, abs_zero] using hε⟩⟩
  · let _ : NoncompactSpace G := not_compactSpace_iff.mp hg
    obtain ⟨f, hf, hcut, hc⟩ := h3 I μ haction hex
    refine ⟨f, hf, hcut, fun ε hε => ?_⟩
    obtain ⟨v, hv, hvSupp, hvClose⟩ := approximate_superlevels I hf hcut.1 hc hε
    exact ⟨v, hv, Or.inr hvSupp, hvClose⟩

end OMA.R_mo_272031_R1
