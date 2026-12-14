import OMAStatements.S_mo_440732

open Set

namespace OMA_Helpers

private def U : Set (ℝ × ℝ) := {p | |p.2| < 1}

private noncomputable def f (p : ℝ × ℝ) : ℝ × ℝ :=
  (if p.1 = 0 then p.2 else Real.sin (|p.1|⁻¹) + |p.1| * p.2, p.1)

private theorem small_level {y δ : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hδ : 0 < δ) :
    ∃ t > 0, t < δ ∧ Real.sin (t⁻¹) = y := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((δ⁻¹ - Real.arcsin y) / (2 * Real.pi))
  have hbound : δ⁻¹ < Real.arcsin y + n * (2 * Real.pi) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn]
  have hpos : 0 < Real.arcsin y + n * (2 * Real.pi) :=
    (inv_pos.mpr hδ).trans hbound
  refine ⟨_, inv_pos.mpr hpos, (inv_lt_comm₀ hpos hδ).mpr hbound, ?_⟩
  rw [inv_inv, Real.sin_periodic.nat_mul n (Real.arcsin y), Real.sin_arcsin' hy]
private theorem f_injective : Function.Injective f := by
  intro p q h
  have h₁ : p.1 = q.1 := congrArg Prod.snd h
  have h₂ := congrArg Prod.fst h
  apply Prod.ext h₁
  by_cases hp : p.1 = 0
  · simpa [f, hp, ← h₁] using h₂
  · simp only [f, ← h₁, if_neg hp] at h₂
    exact mul_left_cancel₀ (ne_of_gt (abs_pos.mpr hp)) (add_left_cancel h₂)

private theorem f_continuous : ContinuousOn f {p : ℝ × ℝ | 0 < |p.1|} := by
  have ha : Continuous (fun p : ℝ × ℝ => |p.1|) := continuous_fst.abs
  refine (((Real.continuous_sin.comp_continuousOn
    (ha.continuousOn.inv₀ (fun _ hx => ne_of_gt hx))).add
      (ha.mul continuous_snd).continuousOn).prodMk continuous_fst.continuousOn).congr ?_
  intro p hp
  have hp' : p.1 ≠ 0 := abs_pos.mp hp
  simp [f, hp', Function.comp_def]

private theorem f_connected {S : Set (ℝ × ℝ)} (hS : S ⊆ U) (hc : IsPreconnected S) :
    IsPreconnected (f '' S) := by
  by_cases hline : ∃ p ∈ S, p.1 = 0
  swap
  · exact hc.image f (f_continuous.mono (fun p hp => abs_pos.mpr (fun h => hline ⟨p, hp, h⟩)))
  by_cases hoff : ∃ q ∈ S, q.1 ≠ 0
  swap
  · apply hc.image f ((continuous_snd.prodMk continuous_fst).continuousOn.congr ?_)
    intro p hp
    have h : p.1 = 0 := not_ne_iff.mp (fun h => hoff ⟨p, hp, h⟩)
    simp [f, h]
  obtain ⟨p, hp, hp₀⟩ := hline
  obtain ⟨q, hq, hq₀⟩ := hoff
  intro a b ha hb hab hna hnb
  by_contra hn
  have cross {u v : Set (ℝ × ℝ)} (hu : IsOpen u) (hv : IsOpen v)
      (huv : f '' S ⊆ u ∪ v) (hd : ¬ (f '' S ∩ (u ∩ v)).Nonempty)
      {x z : ℝ × ℝ} (hx : x ∈ S) (hx₀ : x.1 = 0) (hxu : f x ∈ u)
      (hz : z ∈ S) (hz₀ : z.1 ≠ 0) (hzv : f z ∈ v) : False := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu (f x) hxu
    have hy : x.2 ∈ Icc (-1 : ℝ) 1 := by
      have hh : |x.2| < 1 := hS hx
      exact ⟨(abs_lt.mp hh).1.le, (abs_lt.mp hh).2.le⟩
    obtain ⟨t, ht, htmin, hsin⟩ := small_level hy (lt_min hε (abs_pos.mpr hz₀))
    have htε := lt_of_lt_of_le htmin (min_le_left _ _)
    have htz := lt_of_lt_of_le htmin (min_le_right _ _)
    have hslice {w : ℝ × ℝ} (hw : w ∈ S) (hwt : |w.1| = t) : f w ∈ u := by
      apply hball
      have hw₀ : w.1 ≠ 0 := abs_pos.mp (hwt ▸ ht)
      have hh : |w.2| < 1 := hS hw
      rw [Metric.mem_ball, Prod.dist_eq, f, f, if_neg hw₀, if_pos hx₀, hx₀]
      simp only [Real.dist_eq, hwt, hsin, add_sub_cancel_left,
        sub_zero, abs_mul, abs_of_pos ht, max_lt_iff]
      exact ⟨(mul_lt_of_lt_one_right ht hh).trans htε, htε⟩
    let L : Set (ℝ × ℝ) := {w | |w.1| < t} ∪ ({w | 0 < |w.1|} ∩ f ⁻¹' u)
    let R : Set (ℝ × ℝ) := {w | t < |w.1|} ∩ f ⁻¹' v
    have hL : IsOpen L := (isOpen_lt continuous_fst.abs continuous_const).union
      (f_continuous.isOpen_inter_preimage (isOpen_lt continuous_const continuous_fst.abs) hu)
    have hR : IsOpen R :=
      (f_continuous.mono (fun _ hw => ht.trans hw)).isOpen_inter_preimage
        (isOpen_lt continuous_const continuous_fst.abs) hv
    have hcLR : S ⊆ L ∪ R := by
      intro w hw
      rcases lt_trichotomy |w.1| t with hl | he | hr
      · exact Or.inl (Or.inl hl)
      · have hwpos : 0 < |w.1| := he ▸ ht
        exact Or.inl (Or.inr ⟨hwpos, hslice hw he⟩)
      · rcases huv (mem_image_of_mem f hw) with hwu | hwv
        · exact Or.inl (Or.inr ⟨ht.trans hr, hwu⟩)
        · exact Or.inr ⟨hr, hwv⟩
    obtain ⟨w, hw, hwL, hwR⟩ := hc L R hL hR hcLR
      ⟨x, hx, Or.inl (by change |x.1| < t; simpa [hx₀] using ht)⟩
      ⟨z, hz, htz, hzv⟩
    rcases hwL with hlt | hwu
    · exact (not_lt_of_gt (show t < |w.1| from hwR.1)) (show |w.1| < t from hlt)
    · exact hd ⟨f w, mem_image_of_mem f hw, hwu.2, hwR.2⟩
  have force {u v : Set (ℝ × ℝ)} (hu : IsOpen u) (hv : IsOpen v)
      (huv : f '' S ⊆ u ∪ v) (hd : ¬ (f '' S ∩ (u ∩ v)).Nonempty)
      (hpu : f p ∈ u) : ¬ (f '' S ∩ v).Nonempty := by
    have hqu : f q ∈ u := (huv (mem_image_of_mem f hq)).resolve_right
      (cross hu hv huv hd hp hp₀ hpu hq hq₀)
    rintro ⟨_, ⟨w, hw, rfl⟩, hwv⟩
    by_cases hw₀ : w.1 = 0
    · exact cross hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) hw hw₀ hwv hq hq₀ hqu
    · exact cross hu hv huv hd hp hp₀ hpu hw hw₀ hwv
  rcases hab (mem_image_of_mem f hp) with hpa | hpb
  · exact force ha hb hab hn hpa hnb
  · exact force hb ha (union_comm a b ▸ hab) (inter_comm a b ▸ hn) hpb hna

private theorem not_open_image : ¬ IsOpen (f '' U) := by
  intro ho
  have hz : (0, 0) ∈ f '' U := ⟨(0, 0), by norm_num [U], by simp [f]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho _ hz
  obtain ⟨t, ht, htmin, hsin⟩ := small_level (y := 1) (by simp) (lt_min hε zero_lt_one)
  have htε := lt_of_lt_of_le htmin (min_le_left _ _)
  have ht₁ := lt_of_lt_of_le htmin (min_le_right _ _)
  have hm : ((0 : ℝ), t) ∈ Metric.ball (0, 0) ε := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos ht, hε] using htε
  obtain ⟨w, hw, hwf⟩ := hball hm
  have hw₁ : w.1 = t := congrArg Prod.snd hwf
  have hh : |w.2| < 1 := hw
  have he : 1 + t * w.2 = 0 := by
    simpa [f, hw₁, ht.ne', abs_of_pos ht, hsin] using congrArg Prod.fst hwf
  have hsmall : t * |w.2| < t := mul_lt_of_lt_one_right ht hh
  have he' : |t * w.2| = 1 := by rw [show t * w.2 = -1 by linarith, abs_neg, abs_one]
  rw [abs_mul, abs_of_pos ht] at he'
  linarith

end OMA_Helpers

open OMA_Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_440732.main) := by
  intro h
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  let F := fun x => e.symm (f (e x))
  have hU : IsOpen (e ⁻¹' U) :=
    (isOpen_lt continuous_snd.abs continuous_const : IsOpen U).preimage e.continuous
  have hF : Function.Injective F := e.symm.injective.comp (f_injective.comp e.injective)
  have hD : OMA.S_mo_440732.IsDarbouxOn F (e ⁻¹' U) := by
    intro S hS hc
    have hh := f_connected (image_subset_iff.mpr hS) (hc.image e e.continuous.continuousOn)
    simpa only [Set.image_image] using hh.image e.symm e.symm.continuous.continuousOn
  have hO := e.isOpenMap _ (h 2 _ F hU hF.injOn hD _ Subset.rfl hU)
  apply not_open_image
  rwa [show e '' (F '' (e ⁻¹' U)) = f '' U by
    rw [Set.image_image]
    change (fun x => e (e.symm (f (e x)))) '' (e ⁻¹' U) = f '' U
    simp only [e.apply_symm_apply]
    rw [← Set.image_image, e.image_preimage]] at hO
