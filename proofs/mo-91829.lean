import OMAStatements.S_mo_91829
import Mathlib

open MeasureTheory Set Filter Topology

private lemma cdf_lim (μ : Measure ℝ) (t : ℝ) [IsFiniteMeasure μ] : Tendsto (fun u => μ.real (Iic u)) (𝓝[>] t) (𝓝 (μ.real (Iic t))) := by
  have h := tendsto_measure_biInter_gt (μ := μ) (s := Iic) (a := t) (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ h => Iic_subset_Iic.mpr h) ⟨t+1, by linarith, measure_ne_top _ _⟩
  have he : (⋂ r, ⋂ (_ : r > t), Iic r) = Iic t := by
    ext z
    simp only [mem_iInter, mem_Iic]
    constructor
    · intro hz
      by_contra! hzt
      obtain ⟨r, hr, hr'⟩ := exists_between hzt
      exact hr'.not_ge (hz r hr)
    · exact fun h r hr => h.trans hr.le
  rw [he] at h
  exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h

private lemma inv_spec {F : ℝ → ℝ} (hm : Monotone F) (hc : ∀ t, Tendsto F (𝓝[>] t) (𝓝 (F t))) {v : ℝ} (hne : {t | v ≤ F t}.Nonempty) (hb : BddBelow {t | v ≤ F t}) (t : ℝ) : sInf {u | v ≤ F u} ≤ t ↔ v ≤ F t := by
  constructor
  · intro h
    apply ge_of_tendsto (hc t)
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : sInf {w | v ≤ F w} < u := lt_of_le_of_lt h hu
    obtain ⟨w, hw, hwu⟩ := exists_lt_of_csInf_lt hne hu'
    exact hw.trans (hm hwu.le)
  · exact fun h => csInf_le hb h

private lemma make_inv {a b m M : ℝ} (hab : a < b) (hmM : m ≤ M) {F : ℝ → ℝ} (hm : Monotone F) (hc : ∀ t, Tendsto F (𝓝[>] t) (𝓝 (F t))) (hl : ∀ t < m, F t = 0) (hr : F M = b-a) : ∃ g : ℝ → ℝ, Monotone g ∧ g a = m ∧ g b = M ∧ ∀ x ∈ Ioo a b, ∀ t, g x ≤ t ↔ x-a ≤ F t := by
  let S := fun x : ℝ => {t | x-a ≤ F t}
  let q := fun x => sInf (S x)
  have hn (x : ℝ) (hx : x ≤ b) : (S x).Nonempty := ⟨M, by change x-a ≤ F M; rw [hr]; linarith⟩
  have hlow (x : ℝ) (hx : a < x) : m ∈ lowerBounds (S x) := by
    intro t ht
    change x-a ≤ F t at ht
    by_contra! h
    rw [hl t h] at ht
    linarith
  have hs (x : ℝ) (hx : x ∈ Ioo a b) (t : ℝ) : q x ≤ t ↔ x-a ≤ F t := inv_spec hm hc (hn x hx.2.le) ⟨m, hlow x hx.1⟩ t
  have hmq (x : ℝ) (hx : x ∈ Ioo a b) : m ≤ q x := le_csInf (hn x hx.2.le) (hlow x hx.1)
  have hqM (x : ℝ) (hx : x ∈ Ioo a b) : q x ≤ M := (hs x hx M).2 (by rw [hr]; linarith [hx.2])
  have hqq (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x ≤ y) : q x ≤ q y := (hs x hx _).2 ((sub_le_sub_right hxy a).trans ((hs y hy _).1 le_rfl))
  let g := fun x => if x ≤ a then m else if b ≤ x then M else q x
  refine ⟨g, ?_, by simp [g], by simp [g,hab.not_ge], ?_⟩
  · intro x y hxy
    dsimp [g]
    grind
  · intro x hx t
    simpa [g, hx.1.not_ge, hx.2.not_ge] using hs x hx t

private lemma final_integral {μ : Measure ℝ} {f g : ℝ → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (h : μ.map g = μ.map f) (s t : ℝ) : ∫ x, {x | s ≤ g x ∧ g x ≤ t}.indicator g x ∂μ = ∫ x, {x | s ≤ f x ∧ f x ≤ t}.indicator f x ∂μ := by
  let k := (Icc s t).indicator (id : ℝ → ℝ)
  have hk : Measurable k := measurable_id.indicator measurableSet_Icc
  have hg' := integral_map hg hk.aestronglyMeasurable
  have hf' := integral_map hf hk.aestronglyMeasurable
  rw [h] at hg'
  convert hg'.symm.trans hf' using 1 <;> apply integral_congr_ae <;> filter_upwards with x <;> simp [k,indicator_apply, mem_Icc]

theorem OMA.solution : type_of% @OMA.S_mo_91829.main := by
  intro a b hab f hf _
  let I := Icc a b
  let μ : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure μ := by dsimp [μ,I]; infer_instance
  have hfm : AEMeasurable f μ := hf.aemeasurable measurableSet_Icc
  let ν := μ.map f
  let F := fun t : ℝ => ν.real (Iic t)
  let m := sInf (f '' I)
  let M := sSup (f '' I)
  have hcompact := isCompact_Icc.image_of_continuousOn hf
  have hlo (x) (hx : x ∈ I) : m ≤ f x := csInf_le hcompact.bddBelow ⟨x,hx,rfl⟩
  have hhi (x) (hx : x ∈ I) : f x ≤ M := le_csSup hcompact.bddAbove ⟨x,hx,rfl⟩
  have ha : a ∈ I := ⟨le_rfl,hab.le⟩
  have hI : ∀ᵐ x ∂μ, x ∈ I := ae_restrict_mem measurableSet_Icc
  have hm : Monotone F := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have total : μ univ = ENNReal.ofReal (b-a) := by simp [μ,I,Real.volume_Icc]
  have low (t) (ht : t < m) : F t = 0 := by
    have he : (f ⁻¹' Iic t) =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [hI] with x hx
      change (f x ≤ t) = False
      simp [(ht.trans_le (hlo x hx)).not_ge]
    simp [F,Measure.real,ν,Measure.map_apply_of_aemeasurable hfm measurableSet_Iic,measure_congr he]
  have high : F M = b-a := by
    have he : (f ⁻¹' Iic M) =ᵐ[μ] (univ : Set ℝ) := by
      filter_upwards [hI] with x hx
      change (f x ≤ M) = True
      simp [hhi x hx]
    simp [F,Measure.real,ν,Measure.map_apply_of_aemeasurable hfm measurableSet_Iic,measure_congr he,total,hab.le]
  obtain ⟨g,hg,hga,hgb,hs⟩ := make_inv hab ((hlo a ha).trans (hhi a ha)) hm (fun t => cdf_lim ν t) low high
  refine ⟨g,hg.monotoneOn _,hga,hgb,fun s t => final_integral hfm hg.measurable.aemeasurable ?_ s t⟩
  have hJ : ∀ᵐ x ∂μ, x ∈ Ioo a b := by
    have hn (c : ℝ) : ∀ᵐ x ∂μ, x ≠ c := by
      apply ae_iff.mpr
      simpa using (measure_singleton (μ := μ) c)
    filter_upwards [hI, hn a, hn b] with x hx hxa hxb
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
  apply Measure.ext_of_Iic
  intro t
  have he : (g ⁻¹' Iic t) =ᵐ[μ] Iic (a + F t) := by
    filter_upwards [hJ] with x hx
    change (g x ≤ t) = (x ≤ a + F t)
    rw [hs x hx t]
    exact propext (by constructor <;> intro h <;> linarith)
  have ht : F t ≤ b-a := by
    have h := measureReal_mono (μ := ν) (subset_univ (Iic t))
    simpa [F,Measure.real,ν,Measure.map_apply_of_aemeasurable hfm MeasurableSet.univ,total,hab.le] using h
  rw [Measure.map_apply hg.measurable measurableSet_Iic, measure_congr he]
  change volume.restrict (Icc a b) (Iic (a + F t)) = _
  rw [Measure.restrict_apply measurableSet_Iic]
  have hset : Iic (a + F t) ∩ Icc a b = Icc a (a + F t) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    constructor
    · rintro ⟨h,h',_⟩; exact ⟨h',h⟩
    · rintro ⟨h,h'⟩; exact ⟨h',h,by linarith⟩
  rw [hset, Real.volume_Icc, add_sub_cancel_left]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)
