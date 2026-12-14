import OMAStatements.S_mo_265618
import Mathlib

open Set Filter OMA.S_mo_265618
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Set X}

private lemma widthPairs (hA : admissible A) : ∃ u v : ℕ → X, (∀ n, u n ∈ A ∧ v n ∈ A) ∧ Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (Metric.diam A)) := by
  have h (n : ℕ) : ∃ x ∈ A, ∃ y ∈ A, Metric.diam A - 1 / ((n:ℝ)+1) < dist x y := by
    by_contra! H
    obtain ⟨a, ha⟩ := hA.1
    have hz := H a ha a ha
    rw [dist_self] at hz
    have hh := Metric.diam_le_of_forall_dist_le hz H
    have : 0 < 1 / ((n:ℝ)+1) := by positivity
    linarith
  choose u hu v hv hd using h
  refine ⟨u,v,fun n => ⟨hu n,hv n⟩, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds (fun n => (hd n).le) (fun n => Metric.dist_le_diam_of_mem hA.2.1 (hu n) (hv n))
  simpa using (tendsto_const_nhds (x := Metric.diam A)).sub tendsto_one_div_add_atTop_nhds_zero_nat

private lemma widthCut (hA : admissible A) (hD : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    (u v : ℕ → X) (huv : ∀ n, u n ∈ A ∧ v n ∈ A) (hd : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (Metric.diam A)))
    (f : X →L[ℝ] ℝ) {a : ℝ} (hu : Tendsto (fun n => f (u n)) atTop (𝓝 a)) (hv : Tendsto (fun n => f (v n)) atTop (𝓝 a)) : ∀ x ∈ A, f x ≤ a := by
  intro x hx
  by_contra! h
  obtain ⟨b,hb,hbx⟩ := exists_between h
  let B := A ∩ {z | f z ≤ b}
  have he : ∀ᶠ n in atTop, u n ∈ B ∧ v n ∈ B := by
    filter_upwards [hu.eventually_lt_const hb,hv.eventually_lt_const hb] with n hn hm
    exact ⟨⟨(huv n).1, hn.le⟩, ⟨(huv n).2, hm.le⟩⟩
  obtain ⟨n,hn⟩ := he.exists
  have hB : admissible B := ⟨⟨_,hn.1⟩, hA.2.1.subset inter_subset_left, hA.2.2.1.inter (isClosed_le f.continuous continuous_const), hA.2.2.2.inter (convex_halfSpace_le (f := f) ⟨f.map_add, f.map_smul⟩ b)⟩
  have hlt := hD B hB (ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun eq => hbx.not_ge (show x ∈ B from eq.symm ▸ hx).2⟩)
  apply hlt.not_ge
  apply le_of_tendsto hd
  filter_upwards [he] with m hm
  exact Metric.dist_le_diam_of_mem hB.2.1 hm.1 hm.2

private lemma widthSubseq (hA : admissible A) (u v : ℕ → X) (hm : ∀ n, u n ∈ A ∧ v n ∈ A) (f : X →L[ℝ] ℝ) : ∃ (s : ℕ → ℕ) (a b : ℝ), StrictMono s ∧ Tendsto (fun n => f (u (s n))) atTop (𝓝 a) ∧ Tendsto (fun n => f (v (s n))) atTop (𝓝 b) := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:X)).mp hA.2.1
  let I := Icc (-(‖f‖*r)) (‖f‖*r)
  have hI x (hx : x ∈ A) : f x ∈ I := by
    have h := f.le_opNorm x
    have h' : ‖x‖ ≤ r := by simpa using hr hx
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp (h.trans (mul_le_mul_of_nonneg_left h' (norm_nonneg _)))
  obtain ⟨p,_,s,hs,hp⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).tendsto_subseq (x := fun n => (f (u n),f (v n))) (fun n => ⟨hI _ (hm n).1,hI _ (hm n).2⟩)
  exact ⟨s,p.1,p.2,hs,continuous_fst.continuousAt.tendsto.comp hp,continuous_snd.continuousAt.tendsto.comp hp⟩

private lemma widthConst (hA : admissible A) (hw : 0 < minimumWidth A) (f : X →L[ℝ] ℝ) {a : ℝ} (hc : ∀ x ∈ A, f x = a) : f = 0 := by
  by_contra hn
  have hpos := norm_pos_iff.mpr hn
  obtain ⟨x,hx⟩ := hA.1
  let g := ‖f‖⁻¹ • f
  have hg : ‖g‖ = 1 := by simp [g,norm_smul,hpos.ne']
  have hgap : supportingGap A g 0 := by
    refine ⟨x,hx,x,hx,fun z hz => ?_,by simp⟩
    simp [g,hc x hx,hc z hz]
  exact hw.not_ge (sInf_le (show (0:ENNReal) ∈ _ from ⟨g,0,hg,hgap,by simp⟩))

private lemma widthCollapse (hA : admissible A) (hw : 0 < minimumWidth A) (hD : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    (u v : ℕ → X) (hm : ∀ n, u n ∈ A ∧ v n ∈ A) (hd : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (Metric.diam A)))
    (f : X →L[ℝ] ℝ) {a : ℝ} (hu : Tendsto (fun n => f (u n)) atTop (𝓝 a)) (hv : Tendsto (fun n => f (v n)) atTop (𝓝 a)) : f = 0 := by
  apply widthConst hA hw f (a := a)
  intro x hx
  apply le_antisymm (widthCut hA hD u v hm hd f hu hv x hx)
  have h := widthCut hA hD u v hm hd (-f) hu.neg hv.neg x hx
  simpa using h

private lemma widthProp (hA : admissible A) (hw : 0 < minimumWidth A) (hD : ∀ B : Set X, admissible B → B ⊂ A → Metric.diam B < Metric.diam A)
    (f g : X →L[ℝ] ℝ) (hf : f ≠ 0) : ∃ k : ℝ, g = k • f := by
  obtain ⟨u,v,hm,hd⟩ := widthPairs hA
  obtain ⟨s,a,b,hs,ha,hb⟩ := widthSubseq hA u v hm f
  have hab : a ≠ b := by
    rintro rfl
    exact hf (widthCollapse hA hw hD (u ∘ s) (v ∘ s) (fun n => hm _) (hd.comp hs.tendsto_atTop) f ha hb)
  obtain ⟨t,c,d,ht,hc,he⟩ := widthSubseq hA (u ∘ s) (v ∘ s) (fun n => hm _) g
  let k := (c-d)/(a-b)
  have hke : c-k*a = d-k*b := by
    dsimp [k]; field_simp [sub_ne_zero.mpr hab]; ring
  have H := widthCollapse hA hw hD (u ∘ s ∘ t) (v ∘ s ∘ t) (fun n => hm _) ((hd.comp hs.tendsto_atTop).comp ht.tendsto_atTop) (g-k • f) (a := c-k*a) (hc.sub (tendsto_const_nhds.mul (ha.comp ht.tendsto_atTop))) (by rw [hke]; exact he.sub (tendsto_const_nhds.mul (hb.comp ht.tendsto_atTop)))
  exact ⟨k, sub_eq_zero.mp H⟩

theorem OMA.solution : type_of% @OMA.S_mo_265618.main := by
  intro X _ _ _ A hA hW hD
  classical
  obtain ⟨x,hx⟩ := hA.1
  by_cases hsing : A = {x}
  · subst A
    exact ⟨0,fun f _ => ⟨x,rfl,x,rfl,by simp,by simp⟩⟩
  have hWpos : 0 < minimumWidth A := lt_of_le_of_lt bot_le (hW {x} ⟨⟨x,rfl⟩,Bornology.isBounded_singleton,isClosed_singleton,convex_singleton x⟩ (ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hx,Ne.symm hsing⟩))
  by_cases hex : ∃ f : X →L[ℝ] ℝ, ‖f‖ = 1
  swap
  · exact ⟨0, fun f hf => (hex ⟨f,hf⟩).elim⟩
  obtain ⟨f,hf⟩ := hex
  have hf0 : f ≠ 0 := fun H => by simp [H] at hf
  have hsign (g : X →L[ℝ] ℝ) (hg : ‖g‖ = 1) : g = f ∨ g = -f := by
    obtain ⟨k,rfl⟩ := widthProp hA hWpos hD f g hf0
    rw [norm_smul, hf, mul_one, Real.norm_eq_abs] at hg
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hg with h|h
    · left; simpa [h]
    · right
      ext w
      change k * f w = -(f w)
      rw [h]; ring
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro y z
    by_cases hyz : y = z
    · simp [hyz]
    obtain ⟨g,hg,he⟩ := exists_dual_vector ℝ (y-z) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz))
    rw [dist_eq_norm,dist_eq_norm,←map_sub,Real.norm_eq_abs]
    rcases hsign g hg with rfl|H
    · simp [he]
    · rw [H] at he
      change -(f (y-z)) = ‖y-z‖ at he
      rw [abs_of_nonpos (by linarith [norm_nonneg (y-z)] : f (y-z) ≤ 0),he]
  have hclosed := hi.isClosedEmbedding.isClosedMap A hA.2.2.1
  have hbounded := f.lipschitz.isBounded_image hA.2.1
  have hcompact := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,hbounded⟩
  obtain ⟨a,⟨y,hy,rfl⟩,hmin⟩ := hcompact.exists_isMinOn (hA.1.image f) continuous_id.continuousOn
  obtain ⟨b,⟨z,hz,rfl⟩,hmax⟩ := hcompact.exists_isMaxOn (hA.1.image f) continuous_id.continuousOn
  refine ⟨f z - f y, fun g hg => ?_⟩
  rcases hsign g hg with rfl|rfl
  · exact ⟨y,hy,z,hz,fun w hw => ⟨hmin (mem_image_of_mem _ hw),hmax (mem_image_of_mem _ hw)⟩,rfl⟩
  · refine ⟨z,hz,y,hy,fun w hw => ⟨neg_le_neg (hmax (mem_image_of_mem _ hw)), neg_le_neg (hmin (mem_image_of_mem _ hw))⟩,?_⟩
    simp; ring
