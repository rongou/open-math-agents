import OMAStatements.S_mo_272031

open Set MeasureTheory Filter OMA.S_mo_272031
open scoped ContDiff Manifold Topology Pointwise BigOperators

private theorem translation_proper : IsProperMap translationGraph := by
  let recover : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × (ℝ × ℝ) := fun p => (p.1.1 - p.2.1, p.2)
  have hrecover : Function.LeftInverse recover translationGraph := by
    rintro ⟨t, x, y⟩
    simp [recover, translationGraph]
  have hr : Set.range translationGraph = {p | p.1.2 = p.2.2} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      rfl
    · intro hp
      change p.1.2 = p.2.2 at hp
      exact ⟨recover p, by ext <;> simp [recover, translationGraph, hp.symm]⟩
  have h₁ : Continuous translationGraph := by unfold translationGraph; fun_prop
  have h₂ : Continuous recover := by fun_prop
  have hc : IsClosed (Set.range translationGraph) := by
    rw [hr]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  exact (⟨hrecover.isEmbedding h₂ h₁, hc⟩ :
    Topology.IsClosedEmbedding translationGraph).isProperMap

-- Integrating the derivative of the horizontal coordinate times the cut-off detects its mass.
private theorem translation_obstruction :
    ¬ ∃ f : ℝ × ℝ → ℝ, TranslationCutOff f ∧ GaussianFades f := by
  rintro ⟨f, ⟨hf, hn, _, hs, hi⟩, hfade⟩
  let w : ℝ → ℝ := fun x => |x * Real.exp (-1 * x ^ 2)|
  have hw : Integrable w := by
    simpa [w, Real.norm_eq_abs] using (integrable_mul_exp_neg_mul_sq (b := 1) one_pos).norm
  let A := ∫ x, w x
  have hA : 0 ≤ A := integral_nonneg (fun x => abs_nonneg _)
  let ε := 1 / (2 * (A + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨K, hK, hgrad⟩ := hfade ε hε
  obtain ⟨b, hb⟩ := (hK.image continuous_snd).bddAbove
  let y := b + 1
  have hout (x : ℝ) : (x, y) ∉ K := by
    intro hx
    have : y ≤ b := hb (mem_image_of_mem Prod.snd hx)
    dsimp [y] at this
    linarith
  let u : ℝ → ℝ := fun t => f (t, y)
  have hu : ContDiff ℝ ∞ u := hf.comp (by fun_prop)
  have hsu : HasCompactSupport u := by
    let S := tsupport f ∩ Prod.snd ⁻¹' {y}
    have hS : IsCompact S := hs _ isCompact_singleton
    apply (hS.image continuous_fst).of_isClosed_subset (isClosed_tsupport u)
    apply closure_minimal _ (hS.image continuous_fst).isClosed
    intro x hx
    exact ⟨(x, y), ⟨subset_closure hx, rfl⟩, rfl⟩
  let v : ℝ → ℝ := fun x => x * u x
  have hv : ContDiff ℝ 1 v := contDiff_id.mul (hu.of_le (by simp))
  have hsv : HasCompactSupport v :=
    hsu.of_isClosed_subset (isClosed_tsupport v) tsupport_mul_subset_right
  have hd (x : ℝ) : deriv v x = u x + x * deriv u x := by
    have hdu := (hu.differentiable (by simp) x).hasDerivAt
    change deriv (id * u) x = _
    simpa only [one_mul, id_eq] using ((hasDerivAt_id x).mul hdu).deriv
  have hiv : Integrable (deriv v) :=
    hv.continuous_deriv_one.integrable_of_hasCompactSupport hsv.deriv
  have hzero : (∫ x, deriv v x) = 0 := by
    rw [← integral_add_compl measurableSet_Iic hiv, compl_Iic,
      hsv.integral_Iic_deriv_eq hv 0, hsv.integral_Ioi_deriv_eq hv 0, add_neg_cancel]
  have hix : Integrable (fun x => x * deriv u x) := by
    exact (continuous_id.mul (hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv_one)
      |>.integrable_of_hasCompactSupport
        (hsu.deriv.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
  have hsplit : (∫ x, deriv v x) = 1 + ∫ x, x * deriv u x := by
    simp only [hd]
    rw [integral_add (hu.continuous.integrable_of_hasCompactSupport hsu) hix]
    rw [show (∫ x, u x) = 1 from hi y]
  have hpoint (x : ℝ) : -(x * deriv u x) ≤ ε * w x := by
    have hn : |Real.exp (x ^ 2) * deriv u x| ≤ GaussianDifferentialNorm f x y :=
      Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [abs_mul, Real.abs_exp, mul_comm] at hn
    have h := (le_div_iff₀ (Real.exp_pos (x ^ 2))).2 (hn.trans (hgrad x y (hout x)).le)
    rw [div_eq_mul_inv, ← Real.exp_neg] at h
    calc
      -(x * deriv u x) ≤ |x * deriv u x| := neg_le_abs _
      _ = |x| * |deriv u x| := abs_mul _ _
      _ ≤ |x| * (ε * Real.exp (-x ^ 2)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = ε * w x := by simp [w, abs_mul, Real.abs_exp]; ring
  have hbound := integral_mono hix.neg (hw.const_mul ε) hpoint
  change (∫ x, -(x * deriv u x)) ≤ ∫ x, ε * w x at hbound
  rw [integral_neg, integral_const_mul] at hbound
  change -(∫ x, x * deriv u x) ≤ ε * A at hbound
  rw [hzero] at hsplit
  have heq : ε * (2 * (A + 1)) = 1 := by
    dsimp [ε]
    field_simp
  nlinarith

section General

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [T2Space M] [MulAction G M] [ProperSMul G M]


private theorem projection_smul (g : G) (x : M) : (orbitProjection (G := G) (M := M)) (g • x) = (orbitProjection (G := G) (M := M)) x := by
  exact Quotient.sound' (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)

private theorem orbit_integrable (μ : Measure G) [Measure.IsHaarMeasure μ]
    {f : M → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (x : M) :
    Integrable (fun g : G => f (g⁻¹ • x)) μ := by
  apply (hf.comp (continuous_inv.smul continuous_const)).integrable_of_hasCompactSupport
  have hK := ProperSMul.isCompact_setOfPred_inter_nonempty (G := G)
    (isCompact_singleton (x := x)) hc
  have he : {g : G | (g • ({x} : Set M) ∩ tsupport f).Nonempty} =
      {g : G | g • x ∈ tsupport f} := by
    ext g
    simp [Set.Nonempty]
  rw [he] at hK
  have he' : {g : G | g⁻¹ • x ∈ tsupport f} =
      (Homeomorph.inv G) '' {g : G | g • x ∈ tsupport f} := by
    ext g
    constructor
    · exact fun hg => ⟨g⁻¹, hg, inv_inv g⟩
    · rintro ⟨h, hh, rfl⟩
      simpa using hh
  have hK' := he' ▸ hK.image (Homeomorph.inv G).continuous
  exact hK'.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal (fun g hg => subset_closure hg)
      ((isClosed_tsupport f).preimage (continuous_inv.smul continuous_const))

private theorem orbit_integral_translate (μ : Measure G) [Measure.IsHaarMeasure μ]
    [Measure.InnerRegular μ] {f : M → ℝ} (hf : Continuous f) (g : G) (x : M) :
    (∫ h : G, f (g⁻¹ • (h⁻¹ • x)) ∂μ) =
      ((Measure.modularCharacter (G := G)) g : ℝ) * ∫ h : G, f (h⁻¹ • x) ∂μ := by
  let F := fun h : G => f (h⁻¹ • x)
  have hF : Continuous F := hf.comp (continuous_inv.smul continuous_const)
  simp only [← mul_smul, ← mul_inv_rev]
  change (∫ h, F (h * g) ∂μ) = _
  rw [← integral_map (continuous_mul_const g).measurable.aemeasurable hF.aestronglyMeasurable,
    Measure.map_right_mul_eq_modularCharacterFun_smul, integral_smul_nnreal_measure]
  rfl

private theorem large_character_outside (hn : ¬ CompactSpace G) {S : Set G}
    (hS : IsCompact S) : ∃ g : G, g ∉ S ∧ 1 ≤ (Measure.modularCharacter (G := G)) g := by
  by_contra! h
  have hc : (Set.univ : Set G) ⊆ S ∪ (Homeomorph.inv G) '' S := by
    intro g _
    by_cases hg : g ∈ S
    · exact Or.inl hg
    by_cases hi : g⁻¹ ∈ S
    · exact Or.inr ⟨g⁻¹, hi, inv_inv g⟩
    have h₁ := h g hg
    have h₂ := h g⁻¹ hi
    have hmul : (Measure.modularCharacter (G := G)) g * (Measure.modularCharacter (G := G)) g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hlt : (Measure.modularCharacter (G := G)) g * (Measure.modularCharacter (G := G)) g⁻¹ < 1 := by
      simpa using mul_lt_mul h₁ (le_of_lt h₂)
        (Measure.modularCharacterFun_pos _) zero_le_one
    exact False.elim ((ne_of_lt hlt) hmul)
  exact hn ⟨(hS.union (hS.image (Homeomorph.inv G).continuous)).of_isClosed_subset isClosed_univ hc⟩

private theorem pack_translates (hn : ¬ CompactSpace G) {S : Set M} (hS : IsCompact S) (n : ℕ) :
    ∃ s : Finset G, s.card = n ∧ (∀ g ∈ s, 1 ≤ (Measure.modularCharacter (G := G)) g) ∧
      (s : Set G).Pairwise (fun g h => Disjoint (g • S) (h • S)) := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s, hcard, hδ, hdis⟩ := ih
    let F : Set G := (s : Set G) ∪ ⋃ h ∈ s, {g : G | (g • S ∩ h • S).Nonempty}
    have hF : IsCompact F := by
      apply s.finite_toSet.isCompact.union
      apply s.isCompact_biUnion
      intro h _
      exact ProperSMul.isCompact_setOfPred_inter_nonempty hS
        (hS.image (Homeomorph.smul h).continuous)
    obtain ⟨g, hg, hgδ⟩ := large_character_outside hn hF
    have hgs : g ∉ s := fun h => hg (Or.inl h)
    have hgdis (h : G) (hh : h ∈ s) : Disjoint (g • S) (h • S) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      intro h'
      exact hg (Or.inr (mem_iUnion₂.mpr ⟨h, hh, h'⟩))
    refine ⟨insert g s, by simp [hgs, hcard], ?_, ?_⟩
    · intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hgδ
      · exact hδ h hh
    · intro a ha b hb hab
      have ha' := Finset.mem_insert.mp (show a ∈ insert g s from ha)
      have hb' := Finset.mem_insert.mp (show b ∈ insert g s from hb)
      rcases ha' with rfl | ha'
      · rcases hb' with rfl | hb'
        · exact (hab rfl).elim
        · exact hgdis b hb'
      · rcases hb' with rfl | hb'
        · exact (hgdis a ha').symm
        · exact hdis ha' hb' hab

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

private theorem smooth_compact_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) (hc : ∀ i, HasCompactSupport (f i)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => ∑ i ∈ s, f i x) ∧
      HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contMDiff_const, by simp [HasCompactSupport, tsupport]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hf i).add ih.1, (hc i).add ih.2⟩

-- Disjoint translates preserve orbit integrals after rescaling by their total Haar factor.
private theorem shrink_piece (hact : ∀ g : G, ContMDiff I I ∞ (fun x : M => g • x))
    (μ : Measure G) [Measure.IsHaarMeasure μ] [Measure.InnerRegular μ]
    (hn : ¬ CompactSpace G) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hcu : HasCompactSupport u) (hnu : ∀ x, 0 ≤ u x) {B : ℝ}
    (hBu : ∀ x, u x ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧ HasCompactSupport v ∧
      (∀ x, 0 ≤ v x ∧ v x ≤ ε) ∧
      (∀ x, v x ≠ 0 → ∃ y, (orbitProjection (G := G) (M := M)) y = (orbitProjection (G := G) (M := M)) x ∧ u y ≠ 0) ∧
      ∀ x : M, (∫ g : G, v (g⁻¹ • x) ∂μ) = ∫ g : G, u (g⁻¹ • x) ∂μ := by
  classical
  obtain ⟨n, hBn⟩ := exists_nat_gt (max 0 (B / ε))
  have hnpos : (0 : ℝ) < n := (le_max_left _ _).trans_lt hBn
  obtain ⟨s, hs, hδ, hp⟩ := pack_translates hn hcu n
  let a : ℝ := ∑ g ∈ s, ((Measure.modularCharacter (G := G)) g : ℝ)
  have ha : (n : ℝ) ≤ a := by
    calc
      (n : ℝ) = ∑ _g ∈ s, (1 : ℝ) := by simp [hs]
      _ ≤ a := Finset.sum_le_sum (fun g hg => by exact_mod_cast hδ g hg)
  have hap := hnpos.trans_le ha
  let v : M → ℝ := fun x => a⁻¹ * ∑ g ∈ s, u (g⁻¹ • x)
  have hu' (g : G) : ContMDiff I 𝓘(ℝ) ∞ (fun x => u (g⁻¹ • x)) := hu.comp (hact g⁻¹)
  have hcu' (g : G) : HasCompactSupport (fun x => u (g⁻¹ • x)) :=
    hcu.comp_homeomorph (Homeomorph.smul g⁻¹)
  have hf := smooth_compact_sum s _ hu' hcu'
  refine ⟨v, contMDiff_const.mul hf.1, hf.2.of_isClosed_subset
    (isClosed_tsupport v) tsupport_mul_subset_right, ?_, ?_, ?_⟩
  · intro x
    refine ⟨mul_nonneg (inv_nonneg.mpr hap.le) (Finset.sum_nonneg fun g _ => hnu _), ?_⟩
    by_cases h : ∃ g ∈ s, u (g⁻¹ • x) ≠ 0
    · obtain ⟨g, hg, hgu⟩ := h
      have hsingle : ∑ j ∈ s, u (j⁻¹ • x) = u (g⁻¹ • x) := by
        apply Finset.sum_eq_single_of_mem g hg
        intro j hj hjg
        by_contra huj
        have hm (k : G) (hk : u (k⁻¹ • x) ≠ 0) : x ∈ k • tsupport u :=
          ⟨k⁻¹ • x, subset_closure hk, by simp⟩
        exact Set.disjoint_left.mp (hp hj hg hjg) (hm j huj) (hm g hgu)
      change a⁻¹ * (∑ g ∈ s, u (g⁻¹ • x)) ≤ ε
      rw [hsingle, inv_mul_eq_div]
      apply (div_le_iff₀ hap).2
      calc
        u (g⁻¹ • x) ≤ B := hBu _
        _ ≤ ε * n := by
          have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hBn)
          linarith
        _ ≤ ε * a := mul_le_mul_of_nonneg_left ha hε.le
    · have hz : ∀ g ∈ s, u (g⁻¹ • x) = 0 := by simpa using h
      simpa [v, Finset.sum_eq_zero hz] using hε.le
  · intro x hx
    by_contra! h
    have hz : ∀ g ∈ s, u (g⁻¹ • x) = 0 :=
      fun g _ => h _ (projection_smul _ _)
    exact hx (by simp [v, Finset.sum_eq_zero hz])
  · intro x
    dsimp [v]
    rw [integral_const_mul, integral_finsetSum]
    · simp only [orbit_integral_translate μ hu.continuous, ← Finset.sum_mul]
      change a⁻¹ * (a * ∫ g : G, u (g⁻¹ • x) ∂μ) = _
      rw [← mul_assoc, inv_mul_cancel₀ hap.ne', one_mul]
    · exact fun g _ => orbit_integrable μ (hu' g).continuous (hcu' g) x

private theorem compact_group_cutoff (μ : Measure G) [Measure.IsHaarMeasure μ]
    [CompactSpace G] {u : M → ℝ} (hu : IsCutOff μ u) :
    IsCutOff μ (fun _ : M => (μ.real univ)⁻¹) := by
  have hpos : 0 < μ.real univ :=
    ENNReal.toReal_pos (ne_of_gt (isOpen_univ.measure_pos μ univ_nonempty)) (measure_ne_top _ _)
  refine ⟨fun _ => inv_nonneg.mpr hpos.le, ⟨_, fun _ => le_rfl⟩, ?_, ?_⟩
  · intro C hC
    let S := tsupport u ∩ (orbitProjection (G := G) (M := M)) ⁻¹' C
    have hS := hu.2.2.1 C hC
    have hclosed : IsClosed (tsupport (fun _ : M => (μ.real univ)⁻¹) ∩ (orbitProjection (G := G) (M := M)) ⁻¹' C) :=
      (isClosed_tsupport _).inter (hC.isClosed.preimage
        MulAction.isOpenQuotientMap_quotientMk.continuous)
    apply ((isCompact_univ : IsCompact (univ : Set G)).smul_set hS).of_isClosed_subset hclosed
    rintro x ⟨_, hx⟩
    have hx' : ∃ g : G, u (g⁻¹ • x) ≠ 0 := by
      by_contra! h
      have := hu.2.2.2 x
      simp [h] at this
    obtain ⟨g, hg⟩ := hx'
    exact ⟨g, mem_univ _, g⁻¹ • x, ⟨subset_closure hg, by
      simpa only [mem_preimage, projection_smul] using hx⟩, by simp⟩
  · intro x
    rw [integral_const, smul_eq_mul, mul_inv_cancel₀ hpos.ne']

variable [SigmaCompactSpace M] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private theorem smooth_approximation (μ : Measure G) [Measure.IsHaarMeasure μ]
    [Measure.InnerRegular μ] (hact : ∀ g : G, ContMDiff I I ∞ (fun x : M => g • x)) :
    SmoothApproximation (M := M) I μ := by
  classical
  rintro ⟨u, hu, hnu, ⟨B, hB⟩, hsu, hnorm⟩
  by_cases hG : CompactSpace G
  · letI := hG
    refine ⟨fun _ => (μ.real univ)⁻¹, contMDiff_const,
      compact_group_cutoff μ ⟨hnu, ⟨B, hB⟩, hsu, hnorm⟩, ?_⟩
    exact fun ε hε => ⟨fun _ => (μ.real univ)⁻¹, contMDiff_const, Or.inl ⟨_, fun _ => rfl⟩, fun _ => by simpa using hε⟩
  let Q := Quotient (MulAction.orbitRel G M)
  have hπ : IsOpenQuotientMap (orbitProjection (G := G) (M := M)) := MulAction.isOpenQuotientMap_quotientMk
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  letI : LocallyCompactSpace Q := hπ.locallyCompactSpace
  let K := CompactExhaustion.choice M
  have hθ (n : ℕ) := exists_contMDiffMap_one_nhds_of_subset_interior I
    (K.isCompact n).isClosed (K.subset_interior_succ n) (n := ⊤)
  choose θ hθone hθzero hθbounds using hθ
  let q : ℕ → M → ℝ
    | 0 => fun _ => 0
    | n + 1 => θ n
  have hq (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (q n) := by
    cases n with
    | zero => exact contMDiff_const
    | succ n => exact (θ n).contMDiff
  have hqone (n : ℕ) {x : M} (hx : x ∈ K n) : q (n+1) x = 1 :=
    (hθone n).self_of_nhdsSet x hx
  have hqzero (n : ℕ) {x : M} (hx : x ∉ K (n+1)) : q (n+1) x = 0 :=
    hθzero n x hx
  have hqbounds (n : ℕ) (x : M) : q n x ∈ Icc (0 : ℝ) 1 := by
    cases n with
    | zero => exact ⟨le_rfl, zero_le_one⟩
    | succ n => exact hθbounds n x
  have hqmono (n : ℕ) (x : M) : q n x ≤ q (n+1) x := by
    cases n with
    | zero => exact (hqbounds 1 x).1
    | succ n =>
      by_cases hx : x ∈ K (n+1)
      · rw [hqone (n+1) hx]
        exact (hqbounds (n+1) x).2
      · rw [hqzero n hx]
        exact (hqbounds (n+2) x).1
  let d (n : ℕ) (x : M) := (q (n+1) x - q n x) * u x
  have hd (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (d n) := ((hq (n+1)).sub (hq n)).mul hu
  have hdc (n : ℕ) : HasCompactSupport (d n) := by
    apply (K.isCompact (n+1)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (K.isCompact (n+1)).isClosed
    intro x hx
    by_contra hx'
    have h₁ := hqzero n hx'
    have h₂ : q n x = 0 := le_antisymm (h₁ ▸ hqmono n x) (hqbounds _ _).1
    exact hx (by simp [d, h₁, h₂])
  have hdn (n : ℕ) (x : M) : 0 ≤ d n x := mul_nonneg (sub_nonneg.mpr (hqmono n x)) (hnu x)
  have hdB (n : ℕ) (x : M) : d n x ≤ B := by
    calc
      d n x ≤ 1 * u x :=
        mul_le_mul_of_nonneg_right (by linarith [(hqbounds (n+1) x).2, (hqbounds n x).1]) (hnu x)
      _ ≤ B := by simpa using hB x
  have htelescope (n : ℕ) (x : M) : ∑ i ∈ Finset.range n, d i x = q n x * u x := by
    induction n with
    | zero => simp [q]
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [d]; ring
  let b (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hbpos (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hsum : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  choose v hv hvc hvb hvs hvi using
    fun n => shrink_piece hact μ hG (hd n) (hdc n) (hdn n) (hdB n) (hbpos n)
  let P (n : ℕ) (x : M) := ∑ i ∈ Finset.range n, v i x
  let f (x : M) := ∑' i, v i x
  have hP (n : ℕ) := smooth_compact_sum (Finset.range n) v hv hvc
  have hs (x : M) : Summable (fun i => v i x) :=
    Summable.of_nonneg_of_le (fun i => (hvb i x).1) (fun i => (hvb i x).2) hsum
  have hsmall (C : Set Q) (hC : IsCompact C) :
      ∃ N : ℕ, ∀ x : M, (orbitProjection (G := G) (M := M)) x ∈ C → (∀ n ≥ N, v n x = 0) ∧ q N x * u x = u x := by
    obtain ⟨L, hL⟩ := K.exists_superset_of_isCompact (hsu C hC)
    refine ⟨L+1, fun x hx => ⟨?_, ?_⟩⟩
    · intro n hn
      by_contra hnv
      obtain ⟨y, hy, hyd⟩ := hvs n x hnv
      have hyu : u y ≠ 0 := fun he => hyd (by simp [d, he])
      have hyL := hL ⟨subset_closure hyu, by rwa [mem_preimage, hy]⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have h₀ := hqone k (K.subset (by omega : L ≤ k) hyL)
      have h₁ := hqone (k+1) (K.subset (by omega : L ≤ k+1) hyL)
      exact hyd (by simp [d, h₀, h₁])
    · by_cases he : u x = 0
      · simp [he]
      · have hxL := hL ⟨subset_closure he, hx⟩
        simp [hqone L hxL]
  -- Over a compact set of orbits, only finitely many terms can contribute.
  have hlocal (C : Set Q) (hC : IsCompact C) :
      ∃ N : ℕ, ∀ x : M, (orbitProjection (G := G) (M := M)) x ∈ C → f x = P N x ∧ q N x * u x = u x := by
    obtain ⟨N, hN⟩ := hsmall C hC
    refine ⟨N, fun x hx => ⟨?_, (hN x hx).2⟩⟩
    change (∑' i, v i x) = ∑ i ∈ Finset.range N, v i x
    apply tsum_eq_sum
    intro i hi
    exact (hN x hx).1 i (Nat.le_of_not_gt (by simpa using hi))
  refine ⟨f, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds ((orbitProjection (G := G) (M := M)) x)
    obtain ⟨N, hN⟩ := hlocal C hC
    have hEq : f =ᶠ[𝓝 x] P N :=
      Filter.Eventually.mono (hπ.continuous.continuousAt.preimage_mem_nhds hxC)
        (fun y hy => (hN y hy).1)
    exact (hP N).1.contMDiffAt.congr_of_eventuallyEq hEq
  · intro x
    exact tsum_nonneg (fun i => (hvb i x).1)
  · exact ⟨∑' i, b i, fun x => (hs x).tsum_le_tsum (fun i => (hvb i x).2) hsum⟩
  · intro C hC
    obtain ⟨C', hC', hCC'⟩ := exists_compact_superset hC
    obtain ⟨N, hN⟩ := hlocal C' hC'
    have hclosed : IsClosed (tsupport f ∩ (orbitProjection (G := G) (M := M)) ⁻¹' C) :=
      (isClosed_tsupport f).inter (hC.isClosed.preimage hπ.continuous)
    apply (hP N).2.of_isClosed_subset hclosed
    have hsub : tsupport f ⊆ tsupport (P N) ∪ (orbitProjection (G := G) (M := M)) ⁻¹' (interior C')ᶜ := by
      apply closure_minimal _ ((isClosed_tsupport _).union
        (isOpen_interior.isClosed_compl.preimage hπ.continuous))
      intro x hx
      by_cases h : (orbitProjection (G := G) (M := M)) x ∈ interior C'
      · exact Or.inl (subset_closure (fun he => hx ((hN x (interior_subset h)).1.trans he)))
      · exact Or.inr h
    exact fun x hx => (hsub hx.1).resolve_right (fun h => h (hCC' hx.2))
  · intro x
    obtain ⟨N, hN⟩ := hlocal {(orbitProjection (G := G) (M := M)) x} isCompact_singleton
    have hp (g : G) : (orbitProjection (G := G) (M := M)) (g⁻¹ • x) ∈ ({(orbitProjection (G := G) (M := M)) x} : Set Q) := by simp [projection_smul]
    calc
      (∫ g : G, f (g⁻¹ • x) ∂μ) = ∫ g : G, P N (g⁻¹ • x) ∂μ :=
        integral_congr_ae (ae_of_all _ fun g => (hN _ (hp g)).1)
      _ = ∑ i ∈ Finset.range N, ∫ g : G, v i (g⁻¹ • x) ∂μ :=
        integral_finsetSum _ (fun i _ => orbit_integrable μ (hv i).continuous (hvc i) x)
      _ = ∑ i ∈ Finset.range N, ∫ g : G, d i (g⁻¹ • x) ∂μ :=
        Finset.sum_congr rfl fun i _ => hvi i x
      _ = ∫ g : G, (∑ i ∈ Finset.range N, d i (g⁻¹ • x)) ∂μ :=
        (integral_finsetSum _ (fun i _ => orbit_integrable μ (hd i).continuous (hdc i) x)).symm
      _ = ∫ g : G, u (g⁻¹ • x) ∂μ := integral_congr_ae (ae_of_all _ fun g =>
        (htelescope N _).trans (hN _ (hp g)).2)
      _ = 1 := hnorm x
  · intro ε hε
    have hbT : Tendsto (fun n => 2 * b n) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
        (by norm_num : (1/2 : ℝ) < 1)
      simpa [b] using h.const_mul 2
    obtain ⟨N, hN⟩ := (hbT.eventually_lt_const hε).exists
    refine ⟨P N, (hP N).1, Or.inr (hP N).2, fun x => ?_⟩
    have ht : f x - P N x = ∑' i, v (i+N) x := by
      have hh := (hs x).sum_add_tsum_nat_add N
      change P N x + (∑' i, v (i+N) x) = f x at hh
      linarith
    have hbp : ∑' i, b (i+N) = 2 * b N := by
      simp only [b, pow_add, tsum_mul_right]
      rw [tsum_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)| < 1)]
      norm_num
    rw [ht, abs_of_nonneg (tsum_nonneg fun i => (hvb (i+N) x).1)]
    calc
      (∑' i, v (i+N) x) ≤ ∑' i, b (i+N) :=
        ((summable_nat_add_iff N).2 (hs x)).tsum_le_tsum
          (fun i => (hvb (i+N) x).2) ((summable_nat_add_iff N).2 hsum)
      _ = 2 * b N := hbp
      _ < ε := hN

end General

theorem OMA.solution : type_of% @OMA.S_mo_272031.main := by
  refine ⟨translation_proper, translation_obstruction, ?_⟩
  intro G M E H _ _ _ _ _ _ _ _ _ _ _ _ _ _ I _ _ _ _ μ _ _ hact
  exact smooth_approximation μ hact
