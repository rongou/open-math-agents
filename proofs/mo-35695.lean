import OMAStatements.S_mo_35695

open MeasureTheory Set Filter
open scoped Topology ENNReal
open OMA.S_mo_35695

namespace KyWork

noncomputable def cell (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

instance (a b : ℝ) : IsFiniteMeasure (cell a b) := by
  constructor
  simp [cell, Real.volume_Ioc]

lemma cell_open (a b : ℝ) : cell a b = volume.restrict (Ioo a b) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

lemma cell_mass {a b : ℝ} (h : a ≤ b) : (cell a b).real univ = b - a := by
  rw [cell, measureReal_restrict_apply_univ, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

lemma cdf_formula (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    ν.real (Iic t) = ν.real univ * ProbabilityTheory.cdf (↑(FiniteMeasure.normalize (⟨ν, inferInstance⟩ : FiniteMeasure ℝ))) t := by
  let F : FiniteMeasure ℝ := ⟨ν, inferInstance⟩
  rw [ProbabilityTheory.cdf_eq_real]
  change (F : Measure ℝ).real (Iic t) = (F : Measure ℝ).real univ * (F.normalize : Measure ℝ).real (Iic t)
  rw [FiniteMeasure.measureReal_eq_coe_coeFn, FiniteMeasure.measureReal_eq_coe_coeFn,
    ProbabilityMeasure.measureReal_eq_coe_coeFn]
  exact_mod_cast F.self_eq_mass_mul_normalize (Iic t)

lemma quantile (a b : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] (hm : ν.real univ = b - a) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Measure.map f (cell a b) = ν ∧
      ∀ x ∈ Ioo a b, ∀ t, f x ≤ t ↔ x - a ≤ ν.real (Iic t) := by
  classical
  let F : ℝ → ℝ := fun t => ν.real (Iic t)
  let P := FiniteMeasure.normalize (⟨ν, inferInstance⟩ : FiniteMeasure ℝ)
  let G := ProbabilityTheory.cdf (↑P : Measure ℝ)
  have hF : F = fun t => ν.real univ * G t := funext (cdf_formula ν)
  have hmono : Monotone F := fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h)
  have hright (t : ℝ) : ContinuousWithinAt F (Ici t) t := by
    rw [hF]
    exact continuousWithinAt_const.mul (G.right_continuous t)
  have hbot : Tendsto F atBot (𝓝 0) := by
    rw [hF]
    simpa [G] using (ProbabilityTheory.tendsto_cdf_atBot (↑P : Measure ℝ)).const_mul (ν.real univ)
  have htop : Tendsto F atTop (𝓝 (ν.real univ)) := by
    rw [hF]
    simpa [G] using (ProbabilityTheory.tendsto_cdf_atTop (↑P : Measure ℝ)).const_mul (ν.real univ)
  let f : ℝ → ℝ := fun x => if x ∈ Ioo a b then sInf {t | x - a ≤ F t} else 0
  have hf (x : ℝ) (hx : x ∈ Ioo a b) (t : ℝ) : f x ≤ t ↔ x - a ≤ F t := by
    have hn : {t | x - a ≤ F t}.Nonempty := by
      have he := ((tendsto_const_nhds (x := x - a)).eventually_lt htop (show x - a < ν.real univ by rw [hm]; exact sub_lt_sub_right hx.2 a)).exists
      exact he.imp fun y hy => hy.le
    have hb : BddBelow {t | x - a ≤ F t} := by
      obtain ⟨l, hl⟩ := (hbot.eventually_lt (tendsto_const_nhds (x := x - a)) (sub_pos.mpr hx.1)).exists
      refine ⟨l, fun y hy => le_of_not_ge fun h => ?_⟩
      exact (not_le_of_gt (lt_of_le_of_lt (hmono h) hl)) hy
    let u := sInf {t | x - a ≤ F t}
    have hmem : x - a ≤ F u := by
      have hh : {t | x - a ≤ F t} ⊆ Ici u := fun y hy => csInf_le hb hy
      have hc : u ∈ closure {t | x - a ≤ F t} := csInf_mem_closure hn hb
      have hclose : F u ∈ closure (F '' {t | x - a ≤ F t}) :=
        ((hright u).mono hh).mem_closure_image hc
      exact (closure_minimal (show F '' {t | x - a ≤ F t} ⊆ Ici (x-a) from by
        rintro _ ⟨y, hy, rfl⟩; exact hy) isClosed_Ici) hclose
    simp only [f, if_pos hx]
    exact ⟨fun h => hmem.trans (hmono h), fun h => csInf_le hb h⟩
  have hpre (t : ℝ) : f ⁻¹' Iic t ∩ Ioo a b = Ioo a b ∩ Iic (a + F t) := by
    ext x
    by_cases hx : x ∈ Ioo a b
    · simp [hx, hf x hx t, add_comm a]
    · simp [hx]
  have hmeas : Measurable f := by
    apply measurable_of_Iic
    intro t
    have he : f ⁻¹' Iic t = (Ioo a b ∩ Iic (a + F t)) ∪ (if 0 ≤ t then (Ioo a b)ᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ Ioo a b
      · simp [hx, hf x hx t, add_comm a]
      · have hh : f x = 0 := if_neg hx
        by_cases ht : 0 ≤ t <;> simp [hx, ht, hh]
    rw [he]
    exact (measurableSet_Ioo.inter measurableSet_Iic).union (by split_ifs <;> simp)
  refine ⟨f, hmeas, ?_, hf⟩
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hmeas measurableSet_Iic, cell_open,
    Measure.restrict_apply (hmeas measurableSet_Iic), hpre]
  have h₂ : a + F t ≤ b := by
    have hh := measureReal_mono (μ := ν) (subset_univ (Iic t))
    dsimp [F]
    linarith
  have hi : (Ioo a b ∩ Iic (a + F t) : Set ℝ) =ᵐ[(volume : Measure ℝ)] Ioc a (a + F t) := by
    rw [show (Ioc a (a + F t) : Set ℝ) = Ioc a b ∩ Iic (a + F t) by
      ext x; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; constructor
      · exact fun h => ⟨⟨h.1, h.2.trans h₂⟩, h.2⟩
      · exact fun h => ⟨h.1.1, h.2⟩]
    filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := a) (b := b)] with x hx
    exact propext (and_congr_left' (Iff.of_eq hx))
  rw [measure_congr hi, Real.volume_Ioc, add_sub_cancel_left]
  exact ofReal_measureReal (measure_ne_top ν _)

lemma cell_left (a b t : ℝ) : (cell a b).real (Iic t) ≤ max (t-a) 0 := by
  rw [cell, measureReal_restrict_apply measurableSet_Iic]
  have h : Iic t ∩ Ioc a b ⊆ Ioc a t := fun x hx => ⟨hx.2.1, hx.1⟩
  calc
    _ ≤ (volume : Measure ℝ).real (Ioc a t) := measureReal_mono h (by simp [Real.volume_Ioc])
    _ = _ := by simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']

lemma cell_right (a b t : ℝ) : (cell a b).real (Ioi t) ≤ max (b-t) 0 := by
  rw [cell, measureReal_restrict_apply measurableSet_Ioi]
  have h : Ioi t ∩ Ioc a b ⊆ Ioc t b := fun x hx => ⟨hx.1, hx.2.2⟩
  calc
    _ ≤ (volume : Measure ℝ).real (Ioc t b) := measureReal_mono h (by simp [Real.volume_Ioc])
    _ = _ := by simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal']

lemma cell_cut {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (cell a b).restrict (Iic c) = cell a c ∧ (cell a b).restrict (Iic c)ᶜ = cell c b := by
  constructor
  · rw [cell, Measure.restrict_restrict measurableSet_Iic, cell]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hcb⟩⟩
  · rw [cell, Measure.restrict_restrict measurableSet_Iic.compl, cell]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Iic, mem_Ioc, not_le]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hac.trans_lt h.1, h.2⟩⟩

def band (d : ℝ) : Set (ℝ × ℝ) := {p | |p.1 - p.2| ≤ d}
def good (d : ℝ) (f : ℝ → ℝ) : Set ℝ := {x | |x - f x| ≤ d}

lemma band_closed (d : ℝ) : IsClosed (band d) :=
  isClosed_le ((continuous_fst.sub continuous_snd).abs) continuous_const

lemma glue {a c b d : ℝ} {μ₁ μ₂ : Measure ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfm : Measure.map f (cell a c) = μ₁) (hgm : Measure.map g (cell c b) = μ₂) :
    ∃ u : ℝ → ℝ, Measurable u ∧ Measure.map u (cell a b) = μ₁ + μ₂ ∧
      (cell a b) (good d u) = (cell a c) (good d f) + (cell c b) (good d g) := by
  classical
  letI : DecidablePred (fun x : ℝ => x ∈ Iic c) := Classical.decPred _
  let u := (Iic c).piecewise f g
  have hu : Measurable u := hf.piecewise (s := Iic c) measurableSet_Iic hg
  have hcut := cell_cut hac hcb
  have hs : cell a c + cell c b = cell a b := by
    rw [← hcut.1, ← hcut.2, Measure.restrict_add_restrict_compl measurableSet_Iic]
  have h₁ : u =ᵐ[cell a c] f := by
    rw [← hcut.1]
    exact piecewise_ae_eq_restrict measurableSet_Iic
  have h₂ : u =ᵐ[cell c b] g := by
    rw [← hcut.2]
    exact piecewise_ae_eq_restrict_compl measurableSet_Iic
  refine ⟨u, hu, ?_, ?_⟩
  · rw [← hs, Measure.map_add _ _ hu, Measure.map_congr h₁, Measure.map_congr h₂, hfm, hgm]
  · rw [← hs, Measure.add_apply]
    congr 1
    · apply measure_congr
      filter_upwards [h₁] with x hx
      change (|x - u x| ≤ d) = (|x - f x| ≤ d)
      rw [hx]
    · apply measure_congr
      filter_upwards [h₂] with x hx
      change (|x - u x| ≤ d) = (|x - g x| ≤ d)
      rw [hx]

lemma target_bound {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π] {a b : ℝ}
    (hf : Measure.map Prod.fst π = cell a b) {S : Set (ℝ × ℝ)} {T U : Set ℝ}
    (ht : MeasurableSet T) (hu : MeasurableSet U)
    (h : ∀ p ∈ S, p.2 ∈ T → p.1 ∈ U) :
    (Measure.map Prod.snd (π.restrict S)).real T ≤ (cell a b).real U := by
  rw [map_measureReal_apply measurable_snd ht,
    measureReal_restrict_apply (measurable_snd ht), ← hf, map_measureReal_apply measurable_fst hu]
  exact measureReal_mono (fun p hp => h p hp.2 hp.1)

lemma cell_good_full {a b d : ℝ} {f : ℝ → ℝ} (h : ∀ x ∈ Ioo a b, x ∈ good d f) :
    (cell a b) (good d f) = (cell a b) univ := by
  rw [cell_open]
  apply measure_congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  exact propext (iff_true_intro (h x hx))

lemma match_cell {a b d : ℝ} (hab : a ≤ b) (hlen : b-a ≤ 2*d)
    (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    (hp : Measure.map Prod.fst π = cell a b) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Measure.map f (cell a b) = Measure.map Prod.snd π ∧
      π (band d) ≤ (cell a b) (good d f) := by
  classical
  let L : Set (ℝ × ℝ) := band d ∩ Prod.snd ⁻¹' Iic (a+d)
  let R : Set (ℝ × ℝ) := band d ∩ Prod.snd ⁻¹' Ioi (a+d)
  let B : Set (ℝ × ℝ) := (band d)ᶜ
  let νL := Measure.map Prod.snd (π.restrict L)
  let νR := Measure.map Prod.snd (π.restrict R)
  let νB := Measure.map Prod.snd (π.restrict B)
  have hsplit : π.restrict L + π.restrict R = π.restrict (band d) := by
    have hh := Measure.restrict_add_restrict_compl (μ := π.restrict (band d)) (measurable_snd measurableSet_Iic : MeasurableSet (Prod.snd ⁻¹' Iic (a+d)))
    rw [Measure.restrict_restrict (measurable_snd measurableSet_Iic),
        Measure.restrict_restrict (measurable_snd measurableSet_Iic).compl] at hh
    simpa only [L, R, inter_comm (band d), ← preimage_compl, compl_Iic] using hh
  have htot : π.restrict L + π.restrict R + π.restrict B = π := by
    rw [hsplit]
    exact Measure.restrict_add_restrict_compl (band_closed d).measurableSet
  have hmap : νL + νR + νB = Measure.map Prod.snd π := by
    rw [← htot, Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd]
  have hmass : (Measure.map Prod.snd π).real univ = b-a := by
    rw [map_measureReal_apply measurable_snd MeasurableSet.univ, preimage_univ]
    have h := congrArg (fun (μ : Measure ℝ) => μ.real univ) hp
    change (Measure.map Prod.fst π).real univ = (cell a b).real univ at h
    rwa [map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ, cell_mass hab] at h
  have hm : νL.real univ + νR.real univ + νB.real univ = b-a := by
    rw [← hmass, ← hmap, measureReal_add_apply, measureReal_add_apply]
  let c := a + νL.real univ
  let e := b - νR.real univ
  have hac : a ≤ c := by dsimp [c]; linarith [measureReal_nonneg (μ := νL) (s := univ)]
  have he : e ≤ b := by dsimp [e]; linarith [measureReal_nonneg (μ := νR) (s := univ)]
  have hce : c ≤ e := by dsimp [c,e]; linarith [measureReal_nonneg (μ := νB) (s := univ)]
  obtain ⟨fL, hfL, hmL, hqL⟩ := quantile a c νL (by dsimp [c]; ring)
  obtain ⟨fR, hfR, hmR, hqR⟩ := quantile e b νR (by dsimp [e]; ring)
  obtain ⟨fB, hfB, hmB, _⟩ := quantile c e νB (by dsimp [c,e]; linarith)
  have hgoodL : ∀ x ∈ Ioo a c, x ∈ good d fL := by
    intro x hx
    have hx₁ : a < x := hx.1
    have hlim : νL.real (Iic (a+d)) = νL.real univ := by
      dsimp only [νL]
      rw [map_measureReal_apply measurable_snd measurableSet_Iic,
        map_measureReal_apply measurable_snd MeasurableSet.univ, preimage_univ,
        measureReal_restrict_apply (measurable_snd measurableSet_Iic), measureReal_restrict_apply_univ,
        inter_eq_right.mpr (show L ⊆ Prod.snd ⁻¹' Iic (a+d) from inter_subset_right)]
    have hy : fL x ≤ a+d := by
      apply (hqL x hx (a+d)).mpr
      rw [hlim]
      have hxc : x < c := hx.2
      dsimp [c] at hxc
      linarith only [hxc]
    have hz : x-d ≤ fL x := by
      by_contra! hn
      have hbound : νL.real (Iic (fL x)) ≤ max (fL x+d-a) 0 :=
        (target_bound (S := L) hp measurableSet_Iic measurableSet_Iic (fun p h₁ h₂ => by
          have hband : |p.1-p.2| ≤ d := h₁.1
          have ht := (abs_le.mp hband).2
          change p.2 ≤ fL x at h₂
          change p.1 ≤ fL x+d
          linarith)).trans (cell_left a b (fL x+d))
      have hquant := (hqL x hx (fL x)).mp le_rfl
      have hh : max (fL x+d-a) 0 < x-a := max_lt (by linarith only [hn]) (sub_pos.mpr hx₁)
      exact (not_le_of_gt hh) (hquant.trans hbound)
    change |x - fL x| ≤ d
    rw [abs_le]
    exact ⟨by linarith only [hx₁, hy], by linarith only [hz]⟩
  have hgoodR : ∀ x ∈ Ioo e b, x ∈ good d fR := by
    intro x hx
    have hxb : x < b := hx.2
    have hlim : νR.real (Iic (a+d)) = 0 := by
      dsimp only [νR]
      rw [map_measureReal_apply measurable_snd measurableSet_Iic,
        measureReal_restrict_apply (measurable_snd measurableSet_Iic)]
      rw [show Prod.snd ⁻¹' Iic (a+d) ∩ R = ∅ by
        apply eq_empty_iff_forall_notMem.mpr
        intro p h
        have h₁ : p.2 ≤ a+d := h.1
        have h₂ : a+d < p.2 := h.2.2
        exact (not_lt_of_ge h₁) h₂, measureReal_empty]
    have hy : a+d < fR x := by
      apply lt_of_not_ge
      intro hn
      have hh := (hqR x hx (a+d)).mp hn
      rw [hlim] at hh
      exact (not_le_of_gt (sub_pos.mpr hx.1)) hh
    have hz : fR x ≤ x+d := by
      apply (hqR x hx (x+d)).mpr
      have hh : νR.real (Ioi (x+d)) ≤ max (b-x) 0 :=
        (target_bound (S := R) hp measurableSet_Ioi measurableSet_Ioi (fun p h₁ h₂ => by
          have hband : |p.1-p.2| ≤ d := h₁.1
          have ht := (abs_le.mp hband).1
          change x+d < p.2 at h₂
          change x < p.1
          linarith)).trans (cell_right a b x)
      rw [max_eq_left (sub_nonneg.mpr hxb.le)] at hh
      have hcomp := measureReal_add_measureReal_compl (μ := νR) (measurableSet_Iic (a := x+d))
      rw [compl_Iic] at hcomp
      dsimp only [e]
      linarith only [hh, hcomp]
    change |x - fR x| ≤ d
    rw [abs_le]
    exact ⟨by linarith only [hz], by linarith only [hxb, hlen, hy]⟩
  obtain ⟨g, hg, hmg, hgg⟩ := glue (d := d) hce he hfB hfR hmB hmR
  obtain ⟨f, hf, hmf, hgf⟩ := glue (d := d) hac (hce.trans he) hfL hg hmL hmg
  refine ⟨f, hf, hmf.trans (by rw [← hmap]; ac_rfl), ?_⟩
  have hLL : (cell a c) univ = π.restrict L univ := by
    have h := congrArg (fun (μ : Measure ℝ) => μ univ) hmL
    simpa [νL, Measure.map_apply hfL MeasurableSet.univ, Measure.map_apply measurable_snd MeasurableSet.univ] using h
  have hRR : (cell e b) univ = π.restrict R univ := by
    have h := congrArg (fun (μ : Measure ℝ) => μ univ) hmR
    simpa [νR, Measure.map_apply hfR MeasurableSet.univ, Measure.map_apply measurable_snd MeasurableSet.univ] using h
  rw [hgf, hgg, cell_good_full hgoodL, cell_good_full hgoodR, hLL, hRR,
    ← Measure.restrict_apply_univ (μ := π) (band d), ← hsplit, Measure.add_apply]
  exact add_le_add_right (le_add_of_nonneg_left zero_le) _

lemma match_ind {d : ℝ} (hd : 0 < d) (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hlen : b-a ≤ (n : ℝ)*(2*d)) (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π]
    (hp : Measure.map Prod.fst π = cell a b) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Measure.map f (cell a b) = Measure.map Prod.snd π ∧
      π (band d) ≤ (cell a b) (good d f) := by
  induction n generalizing a b π with
  | zero => exact match_cell hab (by simp at hlen; linarith) π hp
  | succ n ih =>
    by_cases h : b-a ≤ 2*d
    · exact match_cell hab h π hp
    let c := a+2*d
    have hac : a ≤ c := by dsimp [c]; linarith
    have hcb : c ≤ b := by dsimp [c]; linarith
    let S : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic c
    have hS : MeasurableSet S := measurable_fst measurableSet_Iic
    have hcut := cell_cut hac hcb
    have h₁ : Measure.map Prod.fst (π.restrict S) = cell a c := by
      rw [← Measure.restrict_map measurable_fst measurableSet_Iic, hp, hcut.1]
    have h₂ : Measure.map Prod.fst (π.restrict Sᶜ) = cell c b := by
      rw [← preimage_compl, ← Measure.restrict_map measurable_fst measurableSet_Iic.compl, hp, hcut.2]
    obtain ⟨f, hf, hmf, hgf⟩ := match_cell (d := d) hac (by dsimp [c]; linarith) _ h₁
    obtain ⟨g, hg, hmg, hgg⟩ := ih hcb (by push_cast at hlen; dsimp [c]; linarith) _ h₂
    obtain ⟨u, hu, hmu, hgu⟩ := glue (d := d) hac hcb hf hg hmf hmg
    have hsplit := Measure.restrict_add_restrict_compl (μ := π) hS
    refine ⟨u, hu, hmu.trans ?_, ?_⟩
    · rw [← Measure.map_add _ _ measurable_snd, hsplit]
    · rw [← hsplit, Measure.add_apply, hgu]
      exact add_le_add hgf hgg

lemma lam_cell : lam = cell 0 1 := (cell_open 0 1).symm

instance : IsProbabilityMeasure (cell 0 1) := by
  constructor
  rw [cell, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

instance : IsProbabilityMeasure lam := by rw [lam_cell]; infer_instance

lemma real_one {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] : μ.real univ = 1 := by
  simp [Measure.real]

lemma compact_plans (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsCompact {p : ProbabilityMeasure (ℝ × ℝ) |
      Measure.map Prod.fst (p : Measure (ℝ × ℝ)) = cell 0 1 ∧ Measure.map Prod.snd (p : Measure (ℝ × ℝ)) = μ} := by
  let S : Set (ProbabilityMeasure (ℝ × ℝ)) := {p |
    Measure.map Prod.fst (p : Measure (ℝ × ℝ)) = cell 0 1 ∧ Measure.map Prod.snd (p : Measure (ℝ × ℝ)) = μ}
  have hclosed : IsClosed S := by
    have h₁ : IsClosed {p : ProbabilityMeasure (ℝ × ℝ) | ProbabilityMeasure.map p measurable_fst.aemeasurable = (⟨cell 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)} :=
      isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
    have h₂ : IsClosed {p : ProbabilityMeasure (ℝ × ℝ) | ProbabilityMeasure.map p measurable_snd.aemeasurable = (⟨μ, inferInstance⟩ : ProbabilityMeasure ℝ)} :=
      isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const
    convert h₁.inter h₂ using 1
    ext x
    simp only [S, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · intro h
      exact ⟨congrArg (fun p : ProbabilityMeasure ℝ => p.val) h.1,
        congrArg (fun p : ProbabilityMeasure ℝ => p.val) h.2⟩
  have hcompact : IsCompact (closure S) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · apply isTightMeasureSet_singleton.subset (T := {cell 0 1})
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hp.1
    · apply isTightMeasureSet_singleton.subset (T := {μ})
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hp.2
  rwa [hclosed.closure_eq] at hcompact

lemma closed_mass (d : ℝ) (c : ℝ≥0∞) :
    IsClosed {p : ProbabilityMeasure (ℝ × ℝ) | c ≤ (p : Measure (ℝ × ℝ)) (band d)} := by
  let S : Set (ProbabilityMeasure (ℝ × ℝ)) := {p : ProbabilityMeasure (ℝ × ℝ) | c ≤ (p : Measure (ℝ × ℝ)) (band d)}
  apply isClosed_of_closure_subset
  intro p hp
  let : (𝓝[S] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (μs := id) (μ := p) (L := 𝓝[S] p) (tendsto_id'.mpr nhdsWithin_le_nhds) (band_closed d)
  have hs : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
  exact (le_limsup_of_frequently_le hs.frequently).trans h

lemma ky_as_real (Y : ℝ → ℝ) : kyFan id Y =
    sInf {ε : ℝ | 0 < ε ∧ lam.real {x | ε ≤ |x - Y x|} ≤ ε} := by
  unfold kyFan
  congr 1
  ext ε
  change (0 < ε ∧ lam {x | ε ≤ |x - Y x|} ≤ ENNReal.ofReal ε) ↔
    (0 < ε ∧ lam.real {x | ε ≤ |x - Y x|} ≤ ε)
  refine and_congr_right fun h => ?_
  rw [← ofReal_measureReal (measure_ne_top lam {x | ε ≤ |x - Y x|}), ENNReal.ofReal_le_ofReal_iff h.le]

lemma ky_nonneg (Y : ℝ → ℝ) : 0 ≤ kyFan id Y := by
  rw [ky_as_real]
  apply le_csInf
  · exact ⟨1, zero_lt_one, measureReal_le_one⟩
  · exact fun _ h => h.1.le

lemma ky_tail {Y : ℝ → ℝ} {t : ℝ} (ht : kyFan id Y < t) :
    lam.real {x | t ≤ |x - Y x|} ≤ t := by
  rw [ky_as_real] at ht
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (show {ε : ℝ | 0 < ε ∧ lam.real {x | ε ≤ |x - Y x|} ≤ ε}.Nonempty from
    ⟨1, zero_lt_one, measureReal_le_one⟩) ht
  exact (measureReal_mono (fun x hx => hst.le.trans hx)).trans (hs.2.trans hst.le)

lemma plan_at_inf (μ : Measure ℝ) [IsProbabilityMeasure μ] (d : ℝ)
    (h : ∀ t > d, ∃ Y : ℝ → ℝ, Measurable Y ∧ Measure.map Y lam = μ ∧ kyFan id Y < t) :
    ∃ π : ProbabilityMeasure (ℝ × ℝ), Measure.map Prod.fst (π : Measure (ℝ × ℝ)) = cell 0 1 ∧
      Measure.map Prod.snd (π : Measure (ℝ × ℝ)) = μ ∧ ENNReal.ofReal (1-d) ≤ (π : Measure (ℝ × ℝ)) (band d) := by
  let S : Set (ProbabilityMeasure (ℝ × ℝ)) := {p |
    Measure.map Prod.fst (p : Measure (ℝ × ℝ)) = cell 0 1 ∧ Measure.map Prod.snd (p : Measure (ℝ × ℝ)) = μ}
  let Q : Ioi d → Set (ProbabilityMeasure (ℝ × ℝ)) := fun t =>
    S ∩ {p | ENNReal.ofReal (1-(t : ℝ)) ≤ (p : Measure (ℝ × ℝ)) (band t)}
  have hclosed : ∀ t, IsClosed (Q t) := fun t => (compact_plans μ).isClosed.inter (closed_mass _ _)
  have hd : Directed (· ⊇ ·) Q := by
    intro s t
    let u : Ioi d := ⟨min (s : ℝ) (t : ℝ), lt_min (show d < (s : ℝ) from s.2) (show d < (t : ℝ) from t.2)⟩
    have hh (v : Ioi d) (hv : (u : ℝ) ≤ (v : ℝ)) : Q u ⊆ Q v := by
      intro p hp
      exact ⟨hp.1, (ENNReal.ofReal_le_ofReal (by linarith)).trans (hp.2.trans (measure_mono (fun x hx => le_trans hx hv)))⟩
    exact ⟨u, hh s (min_le_left ..), hh t (min_le_right ..)⟩
  have hn (t : Ioi d) : (Q t).Nonempty := by
    obtain ⟨Y, hY, hmap, hky⟩ := h t t.2
    let f : ℝ → ℝ × ℝ := fun x => (x, Y x)
    have hf : Measurable f := measurable_id.prodMk hY
    let p := ProbabilityMeasure.map (⟨lam, inferInstance⟩ : ProbabilityMeasure ℝ) hf.aemeasurable
    refine ⟨p, ⟨?_, ?_⟩, ?_⟩
    · change Measure.map Prod.fst (Measure.map f lam) = _
      rw [Measure.map_map measurable_fst hf]
      change Measure.map id lam = _
      rw [Measure.map_id, lam_cell]
    · change Measure.map Prod.snd (Measure.map f lam) = _
      rw [Measure.map_map measurable_snd hf]
      exact hmap
    · change ENNReal.ofReal (1-(t : ℝ)) ≤ Measure.map f lam (band t)
      rw [Measure.map_apply hf (band_closed _).measurableSet, ← ofReal_measureReal (measure_ne_top lam _)]
      apply ENNReal.ofReal_le_ofReal
      have he := measureReal_add_measureReal_compl (μ := lam) (hf (band_closed (t : ℝ)).measurableSet)
      have ht := ky_tail hky
      have hh : lam.real (f ⁻¹' band t)ᶜ ≤ lam.real {x | (t : ℝ) ≤ |x - Y x|} := by
        refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
        change ¬ |x - Y x| ≤ (t : ℝ) at hx
        exact (lt_of_not_ge hx).le
      rw [real_one] at he
      linarith
  let t₀ : Ioi d := ⟨d+1, by simp⟩
  have : Nonempty (Ioi d) := ⟨t₀⟩
  obtain ⟨π, hπ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Q hd hn
    (fun t => (compact_plans μ).inter_right (closed_mass _ _)) hclosed
  have hS : π ∈ S := (mem_iInter.mp hπ t₀).1
  refine ⟨π, hS.1, hS.2, ?_⟩
  have hh (t : ℝ) (ht : d < t) : ENNReal.ofReal (1-d) ≤ (π : Measure (ℝ × ℝ)) (band t) := by
    rw [← ofReal_measureReal (measure_ne_top (π : Measure (ℝ × ℝ)) (band t))]
    apply ENNReal.ofReal_le_ofReal
    by_contra! hn
    obtain ⟨u, hu, hu'⟩ := exists_between (show d < min t (1-(π : Measure (ℝ × ℝ)).real (band t)) by rw [lt_min_iff]; constructor <;> linarith)
    have huT := hu'.trans_le (min_le_left _ _)
    have huP := hu'.trans_le (min_le_right _ _)
    have H := (mem_iInter.mp hπ ⟨u, hu⟩).2
    have H' := H.trans (measure_mono (show band u ⊆ band t from fun x hx => le_trans hx huT.le))
    have H'' := ENNReal.toReal_mono (measure_ne_top (π : Measure (ℝ × ℝ)) _) H'
    rw [ENNReal.toReal_ofReal (by linarith [measureReal_nonneg (μ := (π : Measure (ℝ × ℝ))) (s := band t)])] at H''
    change 1-u ≤ (π : Measure (ℝ × ℝ)).real (band t) at H''
    linarith
  let u : ℕ → ℝ := fun n => d + 1 / ((n : ℝ)+1)
  have hu : ∀ n, d < u n := fun n => lt_add_of_pos_right _ (by positivity)
  have ha : Antitone (fun n => band (u n)) := by
    intro m n hmn p hp
    change |p.1-p.2| ≤ u m
    change |p.1-p.2| ≤ u n at hp
    apply hp.trans
    dsimp [u]
    apply add_le_add_right
    apply one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ)+1)
    exact add_le_add_left (by exact_mod_cast hmn) _
  have hi : (⋂ n, band (u n)) = band d := by
    ext p
    rw [mem_iInter]
    constructor
    · intro hp
      change |p.1-p.2| ≤ d
      by_contra! hn
      obtain ⟨n, h⟩ := exists_nat_gt (1 / (|p.1-p.2|-d))
      have hh' : 1 / ((n : ℝ)+1) < |p.1-p.2|-d := by
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
        have h' := (div_lt_iff₀ (sub_pos.mpr hn)).mp h
        nlinarith
      have h' := hp n
      change |p.1-p.2| ≤ u n at h'
      dsimp [u] at h'
      linarith
    · exact fun hp n => le_trans hp (hu n).le
  rw [← hi, ha.measure_iInter (fun n => (band_closed (u n)).measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n => hh (u n) (hu n)

lemma match_plan (d : ℝ) (hd : 0 ≤ d) (π : ProbabilityMeasure (ℝ × ℝ))
    (hπ : Measure.map Prod.fst (π : Measure (ℝ × ℝ)) = cell 0 1)
    (hb : ENNReal.ofReal (1-d) ≤ (π : Measure (ℝ × ℝ)) (band d)) :
    ∃ f : ℝ → ℝ, Measurable f ∧ Measure.map f (cell 0 1) = Measure.map Prod.snd (π : Measure (ℝ × ℝ)) ∧
      ENNReal.ofReal (1-d) ≤ (cell 0 1) (good d f) := by
  rcases eq_or_lt_of_le hd with rfl | hd
  · have hh : (π : Measure (ℝ × ℝ)) (band 0) = 1 := by simpa using hb
    have hz : (π : Measure (ℝ × ℝ)) (band 0)ᶜ = 0 := by
      rw [measure_compl (band_closed 0).measurableSet (measure_ne_top _ _), hh, measure_univ, tsub_self]
    have he : (Prod.fst : ℝ × ℝ → ℝ) =ᵐ[(π : Measure (ℝ × ℝ))] Prod.snd := by
      change ∀ᵐ p ∂(π : Measure (ℝ × ℝ)), p.1 = p.2
      rw [ae_iff]
      have heq : {p : ℝ × ℝ | ¬ p.1 = p.2} = (band 0)ᶜ := by
        ext p
        simp [band, abs_nonpos_iff, sub_eq_zero]
      rwa [heq]
    refine ⟨id, measurable_id, ?_, ?_⟩
    · rw [Measure.map_id, ← hπ, Measure.map_congr he]
    · have hh : good 0 id = univ := by ext x; simp [good]
      simp [hh]
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2*d))
    have hn' := (div_lt_iff₀ (show 0 < 2*d by positivity)).mp hn
    obtain ⟨f, hf, hm, hg⟩ := match_ind hd n (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith) (π : Measure (ℝ × ℝ)) hπ
    exact ⟨f, hf, hm, hb.trans hg⟩

lemma ky_from_good {d : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ} (hf : Measurable f)
    (h : ENNReal.ofReal (1-d) ≤ (cell 0 1) (good d f)) : kyFan id f ≤ d := by
  have hmeas : MeasurableSet (good d f) := measurableSet_le ((measurable_id.sub hf).abs) measurable_const
  have hbound : 1-d ≤ lam.real (good d f) := by
    rw [← lam_cell] at h
    have hm := ENNReal.toReal_mono (measure_ne_top _ _) h
    rw [ENNReal.toReal_ofReal'] at hm
    exact (le_max_left _ _).trans hm
  have hh := measureReal_add_measureReal_compl (μ := lam) hmeas
  rw [real_one] at hh
  rw [ky_as_real]
  by_contra! hn
  obtain ⟨t, hdt, ht⟩ := exists_between hn
  have hsub : {x : ℝ | t ≤ |x-f x|} ⊆ (good d f)ᶜ := by
    intro x hx hy
    exact (not_le_of_gt hdt) (le_trans hx hy)
  have hb := measureReal_mono (μ := lam) hsub
  have hky := csInf_le (show BddBelow {ε : ℝ | 0 < ε ∧ lam.real {x | ε ≤ |x - f x|} ≤ ε} from
    ⟨0, fun _ h => h.1.le⟩) (show t ∈ {ε : ℝ | 0 < ε ∧ lam.real {x | ε ≤ |x-f x|} ≤ ε} from
    ⟨hd.trans_lt hdt, by linarith⟩)
  exact (not_le_of_gt ht) hky

end KyWork

open KyWork

theorem OMA.solution : type_of% @OMA.S_mo_35695.main := by
  intro μ hμ
  letI : IsProbabilityMeasure μ := hμ
  let S : Set ℝ := {r | ∃ Z : ℝ → ℝ, Measurable Z ∧ Measure.map Z lam = μ ∧ r = kyFan id Z}
  have hbase : ∀ r ∈ S, 0 ≤ r := by
    rintro _ ⟨Z, _, _, rfl⟩
    exact ky_nonneg Z
  have hb : BddBelow S := ⟨0, hbase⟩
  have hn : S.Nonempty := by
    obtain ⟨f, hf, hm, _⟩ := quantile 0 1 μ (by rw [real_one, sub_zero])
    exact ⟨_, f, hf, by rwa [lam_cell], rfl⟩
  let d := sInf S
  have hd : 0 ≤ d := le_csInf hn hbase
  have hex (t : ℝ) (ht : d < t) : ∃ Z : ℝ → ℝ, Measurable Z ∧ Measure.map Z lam = μ ∧ kyFan id Z < t := by
    obtain ⟨r, ⟨Z, hZ, hm, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hn ht
    exact ⟨Z, hZ, hm, hr⟩
  obtain ⟨π, hp, hpm, hpg⟩ := plan_at_inf μ d hex
  obtain ⟨f, hf, hm, hg⟩ := match_plan d hd π hp hpg
  refine ⟨f, hf, by rw [lam_cell, hm, hpm], ?_⟩
  intro Z hZ hmZ
  exact (ky_from_good hd hf hg).trans (csInf_le hb ⟨Z, hZ, hmZ, rfl⟩)
