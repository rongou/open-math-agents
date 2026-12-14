import OMAStatements.S_mo_325909

namespace OMA.Rect
open Set MeasureTheory
open scoped BigOperators ENNReal
variable {ι : Type*}

abbrev E (ι : Type*) := ι × Bool

def ord (x z : E ι → ℝ) : Prop := ∀ i j, x i ≤ x j → z i ≤ z j

def seg (x : E ι → ℝ) (i : ι) := Icc (x (i, false)) (x (i, true))

def rects (x y : E ι → ℝ) : Set (ℝ × ℝ) := ⋃ i, seg x i ×ˢ seg y i

noncomputable def ar (x y : E ι → ℝ) : ℝ := volume.real (rects x y)

def wid (w : ι → ℝ) (x : E ι → ℝ) := ∀ i, x (i,true) = x (i,false) + w i

def ends (w p : ι → ℝ) : E ι → ℝ := fun i => if i.2 then p i.1 else p i.1 - w i.1

noncomputable def clip (w r : ℝ) : ℝ := max 0 (min w r)

lemma clip_mem {w r : ℝ} (hw : 0 ≤ w) : clip w r ∈ Icc 0 w :=
  ⟨le_max_left _ _, max_le hw (min_le_left _ _)⟩

lemma clip_split {w r : ℝ} (hw : 0 ≤ w) :
    volume (Icc (r-w) r ∩ Iic 0) = volume (Icc (clip w r - w) 0) ∧
    volume (Icc (r-w) r ∩ Ioi 0) = volume (Ioc 0 (clip w r)) := by
  by_cases h : r ≤ 0
  · have h₁ : Icc (r-w) r ∩ Iic 0 = Icc (r-w) r := inter_eq_left.mpr fun z hz => hz.2.trans h
    have h₂ : Icc (r-w) r ∩ Ioi 0 = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_empty_iff_false, iff_false]
      exact fun H => (not_lt_of_ge (H.1.2.trans h)) H.2
    rw [h₁, h₂, clip, min_eq_right (h.trans hw), max_eq_left h]
    simp only [Real.volume_Icc, Real.volume_Ioc, measure_empty, sub_self, ENNReal.ofReal_zero, and_true]
    congr 1
    ring
  · by_cases h' : r ≤ w
    · have h₁ : Icc (r-w) r ∩ Iic 0 = Icc (r-w) 0 := by
        ext z
        simp only [mem_inter_iff, mem_Icc, mem_Iic]
        exact ⟨fun H => ⟨H.1.1,H.2⟩, fun H => ⟨⟨H.1,H.2.trans (le_of_not_ge h)⟩,H.2⟩⟩
      have h₂ : Icc (r-w) r ∩ Ioi 0 = Ioc 0 r := by
        ext z
        simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
        exact ⟨fun H => ⟨H.2,H.1.2⟩, fun H => ⟨⟨(sub_nonpos.mpr h').trans H.1.le,H.2⟩,H.1⟩⟩
      rw [h₁, h₂, clip, min_eq_right h', max_eq_right (le_of_not_ge h)]
      exact ⟨rfl,rfl⟩
    · have h₁ : Icc (r-w) r ∩ Iic 0 = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false, iff_false]
        exact fun H => (not_lt_of_ge (H.1.1.trans H.2)) (sub_pos.mpr (lt_of_not_ge h'))
      have h₂ : Icc (r-w) r ∩ Ioi 0 = Icc (r-w) r :=
        inter_eq_left.mpr fun z hz => (sub_pos.mpr (lt_of_not_ge h')).trans_le hz.1
      rw [h₁,h₂,clip,min_eq_left (le_of_not_ge h'),max_eq_right hw]
      simp only [Real.volume_Icc, Real.volume_Ioc, measure_empty, sub_self, sub_zero,
        ENNReal.ofReal_zero, true_and]
      congr 1
      ring

lemma meas_rects [Countable ι] (x y : E ι → ℝ) : MeasurableSet (rects x y) :=
  MeasurableSet.iUnion fun _ => measurableSet_Icc.prod measurableSet_Icc

lemma volume_ne [Finite ι] (x y : E ι → ℝ) : volume (rects x y) ≠ ∞ :=
  ((isCompact_iUnion fun i => isCompact_Icc.prod (t := seg y i) isCompact_Icc :
    IsCompact (rects x y)).measure_lt_top (μ := volume)).ne

lemma slice_le [Fintype ι] (w r : ι → ℝ) (y : E ι → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    volume ((fun u : ℝ => (u,t)) ⁻¹' rects (ends w (fun i => clip (w i) (r i))) y) ≤
    volume ((fun u : ℝ => (u,t)) ⁻¹' rects (ends w r) y) := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => t ∈ seg y i
  let A := (fun u : ℝ => (u,t)) ⁻¹' rects (ends w r) y
  let B := (fun u : ℝ => (u,t)) ⁻¹' rects (ends w (fun i => clip (w i) (r i))) y
  have hS : ∀ i, i ∈ S ↔ t ∈ seg y i := by intro i; simp [S]
  have hA : ∀ u, u ∈ A ↔ ∃ i ∈ S, u ∈ Icc (r i - w i) (r i) := by
    intro u
    simp only [A, mem_preimage, rects, mem_iUnion, mem_prod, seg, ends, Bool.false_eq_true,
      ↓reduceIte, hS]
    exact exists_congr fun _ => and_comm
  have hB : ∀ u, u ∈ B ↔ ∃ i ∈ S, u ∈ Icc (clip (w i) (r i) - w i) (clip (w i) (r i)) := by
    intro u
    simp only [B, mem_preimage, rects, mem_iUnion, mem_prod, seg, ends, Bool.false_eq_true,
      ↓reduceIte, hS]
    exact exists_congr fun _ => and_comm
  change volume B ≤ volume A
  by_cases h : S.Nonempty
  · obtain ⟨l, hl, hL⟩ := S.exists_min_image (fun i => clip (w i) (r i) - w i) h
    obtain ⟨j, hj, hR⟩ := S.exists_max_image (fun i => clip (w i) (r i)) h
    have hneg : B ∩ Iic 0 ⊆ Icc (clip (w l) (r l) - w l) 0 := by
      intro u hu
      obtain ⟨i,hi,hu'⟩ := (hB u).mp hu.1
      exact ⟨(hL i hi).trans hu'.1, hu.2⟩
    have hpos : B ∩ Ioi 0 ⊆ Ioc 0 (clip (w j) (r j)) := by
      intro u hu
      obtain ⟨i,hi,hu'⟩ := (hB u).mp hu.1
      exact ⟨hu.2, hu'.2.trans (hR i hi)⟩
    have split : ∀ C : Set ℝ, (C ∩ Iic 0) ∪ (C ∩ Ioi 0) = C := by
      intro C
      rw [← inter_union_distrib_left, Iic_union_Ioi, inter_univ]
    have hm : MeasurableSet (A ∩ Ioi 0) :=
      ((meas_rects _ _).preimage (measurable_id.prodMk measurable_const)).inter measurableSet_Ioi
    have hd : Disjoint (A ∩ Iic 0) (A ∩ Ioi 0) := by
      refine Set.disjoint_left.mpr fun u hu hv => ?_
      exact (not_lt_of_ge (show u ≤ (0 : ℝ) from hu.2)) (show 0 < u from hv.2)
    calc
      volume B ≤ volume (B ∩ Iic 0) + volume (B ∩ Ioi 0) := by
        simpa only [split] using (measure_union_le (μ := (volume : Measure ℝ)) (B ∩ Iic 0) (B ∩ Ioi 0))
      _ ≤ volume (A ∩ Iic 0) + volume (A ∩ Ioi 0) := by
        apply add_le_add
        · refine (measure_mono hneg).trans ?_
          rw [← (clip_split (r := r l) (hw l)).1]
          exact measure_mono fun u hu => ⟨(hA u).mpr ⟨l,hl,hu.1⟩,hu.2⟩
        · refine (measure_mono hpos).trans ?_
          rw [← (clip_split (r := r j) (hw j)).2]
          exact measure_mono fun u hu => ⟨(hA u).mpr ⟨j,hj,hu.1⟩,hu.2⟩
      _ = volume A := by rw [← measure_union hd hm, split]
  · have hb : B = ∅ := by
      ext u
      exact ⟨fun hu => by obtain ⟨i,hi,_⟩ := (hB u).mp hu; exact (h ⟨i,hi⟩).elim,
        fun hu => hu.elim⟩
    rw [hb, measure_empty]
    exact bot_le

lemma compress [Fintype ι] (w r : ι → ℝ) (y : E ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ar (ends w (fun i => clip (w i) (r i))) y ≤ ar (ends w r) y := by
  change (volume (rects _ _)).toReal ≤ (volume (rects _ _)).toReal
  apply (ENNReal.toReal_le_toReal (volume_ne _ _) (volume_ne _ _)).2
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (meas_rects _ _),
    Measure.prod_apply_symm (meas_rects _ _)]
  exact lintegral_mono (slice_le w r y hw)

noncomputable def wt (u : Finset ι) : ℝ := (-1) ^ (u.card + 1)

lemma inter_prod (x y : E ι → ℝ) (u : Finset ι) :
    (⋂ i ∈ u, seg x i ×ˢ seg y i) = (⋂ i ∈ u, seg x i) ×ˢ (⋂ i ∈ u, seg y i) := by
  ext z
  simp only [mem_iInter, mem_prod]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

lemma inter_seg (x : E ι → ℝ) (u : Finset ι) (l r : ι)
    (hl : l ∈ u) (hr : r ∈ u)
    (hL : ∀ i ∈ u, x (i, false) ≤ x (l, false))
    (hR : ∀ i ∈ u, x (r, true) ≤ x (i, true)) :
    (⋂ i ∈ u, seg x i) = Icc (x (l, false)) (x (r, true)) := by
  ext z
  simp only [mem_iInter, seg, mem_Icc]
  exact ⟨fun h => ⟨(h l hl).1, (h r hr).2⟩,
    fun h i hi => ⟨(hL i hi).trans h.1, h.2.trans (hR i hi)⟩⟩

lemma inter_line (x d : E ι → ℝ) (u : Finset ι) (hu : u.Nonempty) :
    ∃ m : ℝ, ∀ t : ℝ, ord x (fun i => x i + t * d i) →
      volume.real (⋂ i ∈ u, seg (fun j => x j + t * d j) i) =
        volume.real (⋂ i ∈ u, seg x i) + t * m := by
  obtain ⟨l, hl, hL⟩ := u.exists_max_image (fun i => x (i, false)) hu
  obtain ⟨r, hr, hR⟩ := u.exists_min_image (fun i => x (i, true)) hu
  by_cases h : x (l, false) ≤ x (r, true)
  · refine ⟨d (r, true) - d (l, false), fun t ht => ?_⟩
    rw [inter_seg _ _ l r hl hr (fun i hi => ht _ _ (hL i hi))
      (fun i hi => ht _ _ (hR i hi)), inter_seg _ _ l r hl hr hL hR,
      Real.volume_real_Icc_of_le (ht _ _ h), Real.volume_real_Icc_of_le h]
    ring
  · have h' := le_of_not_ge h
    refine ⟨0, fun t ht => ?_⟩
    rw [inter_seg _ _ l r hl hr (fun i hi => ht _ _ (hL i hi))
      (fun i hi => ht _ _ (hR i hi)), inter_seg _ _ l r hl hr hL hR]
    simp only [Real.volume_real_Icc, max_eq_right (sub_nonpos.mpr (ht _ _ h')),
      max_eq_right (sub_nonpos.mpr h'), mul_zero, add_zero]

def graph (x : E ι → ℝ) : SimpleGraph (E ι) where
  Adj i j := i ≠ j ∧ (x i = x j ∨ i.1 = j.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma graph_mono {x z : E ι → ℝ} (h : ord x z) : graph x ≤ graph z := by
  intro i j hij
  exact ⟨hij.1, hij.2.imp (fun e => le_antisymm (h _ _ e.le) (h _ _ e.ge)) id⟩

variable [Fintype ι]

lemma ar_sum (x y : E ι → ℝ) :
    ar x y = ∑ u ∈ (Finset.univ : Finset ι).powerset with u.Nonempty,
      wt u * (volume.real (⋂ i ∈ u, seg x i) * volume.real (⋂ i ∈ u, seg y i)) := by
  classical
  have h := measureReal_biUnion_eq_sum_powerset (μ := (volume : Measure (ℝ × ℝ)))
    (t := (Finset.univ : Finset ι)) (s := fun i => seg x i ×ˢ seg y i)
    (fun i _ => measurableSet_Icc.prod measurableSet_Icc)
    (fun i _ => ((isCompact_Icc.prod isCompact_Icc).measure_lt_top (μ := volume)
      (K := seg x i ×ˢ seg y i)).ne)
  simp only [Finset.mem_univ, iUnion_true] at h
  rw [ar, rects, h]
  apply Finset.sum_congr rfl
  intro u hu
  rw [inter_prod, Measure.volume_eq_prod, measureReal_prod_prod, wt]

lemma ar_swap (x y : E ι → ℝ) : ar x y = ar y x := by
  rw [ar_sum, ar_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [mul_comm (volume.real (⋂ i ∈ u, seg x i))]

lemma ar_line (x y d : E ι → ℝ) :
    ∃ m : ℝ, ∀ t : ℝ, ord x (fun i => x i + t * d i) →
      ar (fun i => x i + t * d i) y = ar x y + t * m := by
  classical
  let S := (Finset.univ : Finset ι).powerset.filter Finset.Nonempty
  have hm : ∀ u ∈ S, ∃ m : ℝ, ∀ t : ℝ, ord x (fun i => x i + t * d i) →
      volume.real (⋂ i ∈ u, seg (fun j => x j + t * d j) i) =
        volume.real (⋂ i ∈ u, seg x i) + t * m :=
    fun u hu => inter_line x d u (Finset.mem_filter.mp hu).2
  let m : Finset ι → ℝ := fun u => if h : u ∈ S then (hm u h).choose else 0
  refine ⟨∑ u ∈ S, wt u * (m u * volume.real (⋂ i ∈ u, seg y i)), fun t ht => ?_⟩
  rw [ar_sum, ar_sum]
  change (∑ u ∈ S, _) = (∑ u ∈ S, _) + t * (∑ u ∈ S, _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [(hm u hu).choose_spec t ht]
  simp only [m, dif_pos hu]
  ring

noncomputable def blockers (x d : E ι → ℝ) : Finset (E ι × E ι) := by
  classical
  exact Finset.univ.filter (fun ij => x ij.1 ≤ x ij.2 ∧ d ij.2 < d ij.1)

lemma mem_blockers (x d : E ι → ℝ) (i j : E ι) :
    (i,j) ∈ blockers x d ↔ x i ≤ x j ∧ d j < d i := by
  classical
  simp [blockers]

lemma shift_ord (x d : E ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hd : ∀ i j, d j < d i → d i - d j = 1)
    (h : ∀ i j, (i,j) ∈ blockers x d → t ≤ x j - x i) :
    ord x (fun i => x i + t * d i) := by
  intro i j hij
  by_cases h' : d j < d i
  · have hgap := h i j ((mem_blockers x d i j).2 ⟨hij, h'⟩)
    have he := congrArg (fun s : ℝ => t * s) (hd i j h')
    rw [mul_sub, mul_one] at he
    linarith
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_gt h') ht
    linarith

lemma hit (x d : E ι → ℝ)
    (hd : ∀ i j, d j < d i → d i - d j = 1) (h : (blockers x d).Nonempty) :
    ∃ (t : ℝ) (i j : E ι), 0 ≤ t ∧ ord x (fun k => x k + t * d k) ∧
      d j < d i ∧ x i + t * d i = x j + t * d j := by
  obtain ⟨⟨i,j⟩, hij, hmin⟩ := (blockers x d).exists_min_image (fun ij => x ij.2 - x ij.1) h
  obtain ⟨hij', hdij⟩ := (mem_blockers x d i j).1 hij
  refine ⟨x j - x i, i, j, sub_nonneg.mpr hij',
    shift_ord x d _ (sub_nonneg.mpr hij') hd (fun k l hkl => hmin (k,l) hkl), hdij, ?_⟩
  have he := congrArg (fun s : ℝ => (x j - x i) * s) (hd i j hdij)
  rw [mul_sub, mul_one] at he
  linarith

lemma slope_of_no_block (x y d : E ι → ℝ) (m : ℝ)
    (hm : ∀ t : ℝ, ord x (fun i => x i + t * d i) →
      ar (fun i => x i + t * d i) y = ar x y + t * m)
    (hd : ∀ i j, d j < d i → d i - d j = 1) (h : ¬ (blockers x d).Nonempty) : 0 ≤ m := by
  by_contra! hneg
  have hA : 0 ≤ ar x y := measureReal_nonneg
  let t := -(ar x y + 1) / m
  have ht : 0 ≤ t := div_nonneg_of_nonpos (by linarith) hneg.le
  have he : t * m = -(ar x y + 1) := div_mul_cancel₀ _ hneg.ne
  have H := hm t (shift_ord x d t ht hd fun i j hij => (h ⟨(i,j), hij⟩).elim)
  have H' : 0 ≤ ar (fun i => x i + t * d i) y := measureReal_nonneg
  linarith

lemma move (x y : E ι → ℝ) (P : E ι → Prop) [DecidablePred P] (u v : E ι) (hu : P u) (hv : ¬ P v) :
    ∃ (s : ℝ) (i j : E ι), let z := fun k => x k + if P k then s else 0
      ord x z ∧ ar z y ≤ ar x y ∧ P i ∧ ¬ P j ∧ z i = z j := by
  classical
  let d : E ι → ℝ := fun i => if P i then 1 else 0
  let e : E ι → ℝ := fun i => -d i
  have hd : ∀ i j, d j < d i → P i ∧ ¬ P j := by
    intro i j
    by_cases hi : P i <;> by_cases hj : P j <;> simp [d, hi, hj]
  have he : ∀ i j, e j < e i → P j ∧ ¬ P i := fun i j h => hd j i (neg_lt_neg_iff.mp h)
  have hd₁ : ∀ i j, d j < d i → d i - d j = 1 := by
    intro i j h
    obtain ⟨hi, hj⟩ := hd i j h
    simp [d, hi, hj]
  have he₁ : ∀ i j, e j < e i → e i - e j = 1 := by
    intro i j h
    obtain ⟨hj, hi⟩ := he i j h
    simp [e, d, hi, hj]
  obtain ⟨m, hm⟩ := ar_line x y d
  have hm' : ∀ t : ℝ, ord x (fun i => x i + t * e i) →
      ar (fun i => x i + t * e i) y = ar x y + t * (-m) := by
    intro t ht
    simpa only [e, mul_neg, neg_mul] using hm (-t) (by simpa only [e, mul_neg, neg_mul] using ht)
  by_cases h : m ≤ 0 ∧ (blockers x d).Nonempty
  · obtain ⟨t,i,j,ht,ho,hij,htie⟩ := hit x d hd₁ h.2
    obtain ⟨hi,hj⟩ := hd i j hij
    have hl : ar (fun k => x k + t * d k) y ≤ ar x y := by
      rw [hm t ho]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht h.1]
    have hz : (fun k => x k + t * d k) = (fun k => x k + if P k then t else 0) := by
      funext k
      by_cases hk : P k <;> simp [d, hk]
    rw [hz] at ho hl
    exact ⟨t,i,j,ho,hl,hi,hj,by simpa [d, hi, hj] using htie⟩
  · have h₁ : 0 ≤ m := by
      by_contra! hn
      exact hn.not_ge (slope_of_no_block x y d m hm hd₁ fun hb => h ⟨hn.le, hb⟩)
    have h₂ : (blockers x e).Nonempty := by
      by_contra hn
      have hm₀ : m ≤ 0 := by
        have := slope_of_no_block x y e (-m) hm' he₁ hn
        linarith
      apply h
      refine ⟨hm₀, ?_⟩
      by_cases huv : x u ≤ x v
      · exact ⟨(u,v), (mem_blockers x d u v).2 ⟨huv, by simp [d, hu, hv]⟩⟩
      · exact (hn ⟨(v,u), (mem_blockers x e v u).2 ⟨(le_of_not_ge huv), by simp [e, d, hu, hv]⟩⟩).elim
    obtain ⟨t,i,j,ht,ho,hij,htie⟩ := hit x e he₁ h₂
    obtain ⟨hj,hi⟩ := he i j hij
    have hl : ar (fun k => x k + t * e k) y ≤ ar x y := by
      rw [hm' t ho]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr h₁)]
    have hz : (fun k => x k + t * e k) = (fun k => x k + if P k then -t else 0) := by
      funext k
      by_cases hk : P k <;> simp [e, d, hk]
    rw [hz] at ho hl
    exact ⟨-t,j,i,ho,hl,hj,hi,by simpa [e, d, hi, hj] using htie.symm⟩

noncomputable def missing (x : E ι → ℝ) (r : E ι) : Finset (E ι) := by
  classical
  exact Finset.univ.filter fun i => ¬ (graph x).Reachable r i

lemma mem_missing (x : E ι → ℝ) (r i : E ι) :
    i ∈ missing x r ↔ ¬ (graph x).Reachable r i := by
  classical
  simp [missing]

lemma snap (w : ι → ℝ) (y : E ι → ℝ) (r : E ι) (x : E ι → ℝ) (hw : wid w x) :
    ∃ z, ord x z ∧ z r = x r ∧ wid w z ∧ ar z y ≤ ar x y ∧ ∀ i, (graph z).Reachable r i := by
  classical
  suffices ∀ k : ℕ, ∀ x : E ι → ℝ, (missing x r).card = k → wid w x →
      ∃ z, ord x z ∧ z r = x r ∧ wid w z ∧ ar z y ≤ ar x y ∧ ∀ i, (graph z).Reachable r i from
    this _ x rfl hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hk hw
    by_cases h : ∀ i, (graph x).Reachable r i
    · exact ⟨x, fun _ _ h' => h', rfl, hw, le_rfl, h⟩
    push Not at h
    obtain ⟨u, hu⟩ := h
    let P := fun i => ¬ (graph x).Reachable r i
    have hr : ¬ P r := fun h => h SimpleGraph.Reachable.rfl
    obtain ⟨t,i,j,ho,ha,hi,hj,htie⟩ := move x y P u r hu hr
    let z := fun k => x k + if P k then t else 0
    change ord x z at ho
    change ar z y ≤ ar x y at ha
    change z i = z j at htie
    have hzr : z r = x r := by simp [z, hr]
    have hz : wid w z := by
      intro i
      have he : (graph x).Adj (i,false) (i,true) := ⟨by simp, Or.inr rfl⟩
      have H : P (i,false) ↔ P (i,true) := by
        exact ⟨fun h h' => h (h'.trans he.symm.reachable), fun h h' => h (h'.trans he.reachable)⟩
      by_cases h' : P (i,false)
      · simp only [z, if_pos h', if_pos (H.mp h')]
        linarith [hw i]
      · simp only [z, if_neg h', if_neg (fun h'' => h' (H.mpr h''))]
        linarith [hw i]
    have hm := graph_mono ho
    have hsub : missing z r ⊆ missing x r := by
      intro a ha
      rw [mem_missing] at ha ⊢
      exact fun h => ha (h.mono hm)
    have hni : i ∉ missing z r := by
      rw [mem_missing, not_not]
      have hji : (graph z).Adj j i := ⟨fun e => hj (e.symm ▸ hi), Or.inl htie.symm⟩
      exact ((not_not.mp hj).mono hm).trans hji.reachable
    have hlt : (missing z r).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun e => hni (e.symm ▸ (mem_missing x r i).mpr hi)⟩
    obtain ⟨v,hv,hvr,hvw,hva,hvg⟩ := ih _ hlt z rfl hz
    exact ⟨v, fun i j h => hv _ _ (ho _ _ h), hvr.trans hzr, hvw, hva.trans ha, hvg⟩

lemma path_sum (w : ι → ℝ) (x : E ι → ℝ) (hw : wid w x) {u v : E ι}
    (p : (graph x).Walk u v) (hp : p.IsPath) :
    ∃ c : ι → Fin 3, x u - x v = ∑ i : ι, (((c i).val : ℝ) - 1) * w i ∧
      ∀ i, (i,false) ∉ p.support ∨ (i,true) ∉ p.support → c i = 1 := by
  classical
  induction p with
  | nil =>
    exact ⟨fun _ => 1, by norm_num, fun _ _ => rfl⟩
  | @cons u j v h p ih =>
    obtain ⟨hp', hnot⟩ := (SimpleGraph.Walk.cons_isPath_iff h p).mp hp
    obtain ⟨c, hc, hc0⟩ := ih hp'
    have hkeep : ∀ i, (i,false) ∉ (SimpleGraph.Walk.cons h p).support ∨
        (i,true) ∉ (SimpleGraph.Walk.cons h p).support → c i = 1 := by
      intro i hi
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hi
      exact hc0 i (hi.imp And.right And.right)
    change u ≠ j ∧ (x u = x j ∨ u.1 = j.1) at h
    rcases h.2 with he | he
    · refine ⟨c, ?_, hkeep⟩
      linarith
    · obtain ⟨i,b⟩ := u
      obtain ⟨k,b'⟩ := j
      change i = k at he
      subst k
      have aux : ∀ (a : Fin 3), ((∑ k : ι, (((Function.update c i a k).val : ℝ) - 1) * w k)) =
          (((a.val : ℝ) - 1) * w i) + (∑ k : ι, (((c k).val : ℝ) - 1) * w k) := by
        intro a
        have hz : c i = 1 := hc0 i (by cases b <;> simp_all)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, hz, Fin.val_one, Nat.cast_one, sub_self, zero_mul, zero_add]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have hcases : b = false ∧ b' = true ∨ b = true ∧ b' = false := by
        cases b <;> cases b' <;> simp_all
      have hne : ∀ k, (k,false) ∉ (SimpleGraph.Walk.cons h p).support ∨
          (k,true) ∉ (SimpleGraph.Walk.cons h p).support → k ≠ i := by
        intro k hk hki
        subst k
        have hj : (i,b') ∈ p.support := SimpleGraph.Walk.start_mem_support p
        change (i,false) ∉ (i,b) :: p.support ∨ (i,true) ∉ (i,b) :: p.support at hk
        rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hk.elim (fun H => H (List.mem_cons.mpr (Or.inl rfl)))
            (fun H => H (List.mem_cons.mpr (Or.inr hj)))
        · exact hk.elim (fun H => H (List.mem_cons.mpr (Or.inr hj)))
            (fun H => H (List.mem_cons.mpr (Or.inl rfl)))
      rcases hcases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · refine ⟨Function.update c i 0, ?_, fun k hk => ?_⟩
        · rw [aux]
          norm_num
          linarith [hw i]
        · rw [Function.update_of_ne (hne k hk)]
          exact hkeep k hk
      · refine ⟨Function.update c i 2, ?_, fun k hk => ?_⟩
        · rw [aux]
          norm_num
          linarith [hw i]
        · rw [Function.update_of_ne (hne k hk)]
          exact hkeep k hk

open OMA.S_mo_325909

lemma coord {k : ℕ} (w : Fin k → ℝ) (x : E (Fin k) → ℝ) (hw : wid w x)
    {r u : E (Fin k)} (hr : x r = 0) (h : (graph x).Reachable r u) :
    x u ∈ grid w := by
  obtain ⟨p,hp⟩ := h.symm.exists_isPath
  obtain ⟨c,hc,_⟩ := path_sum w x hw p hp
  exact ⟨c, by simpa only [hr, sub_zero] using hc.symm⟩

lemma ends_eq (w : ι → ℝ) (z : E ι → ℝ) (hz : wid w z) :
    ends w (fun i => z (i,true)) = z := by
  funext i
  obtain ⟨i,b⟩ := i
  cases b
  · change z (i,true) - w i = z (i,false)
    linarith [hz i]
  · rfl

lemma roundAxis {n : ℕ} (w p : Fin (n+2) → ℝ) (y : E (Fin (n+2)) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp₀ : p 0 = w 0) (hp₁ : p 1 = 0) :
    ∃ z : E (Fin (n+2)) → ℝ, wid w z ∧ z (0,true) = w 0 ∧ z (1,true) = 0 ∧
      (∀ i, z (i,true) ∈ grid w ∧ z (i,true) ∈ Icc 0 (w i)) ∧
      ar z y ≤ ar (ends w p) y := by
  let x := ends w (fun i => clip (w i) (p i))
  have hx : wid w x := by
    intro i
    change clip (w i) (p i) = clip (w i) (p i) - w i + w i
    ring
  have hx₀ : x (0,false) = 0 := by
    change clip (w 0) (p 0) - w 0 = 0
    rw [hp₀, clip, min_self, max_eq_right (hw 0), sub_self]
  have hx₁ : x (1,true) = 0 := by
    change clip (w 1) (p 1) = 0
    rw [hp₁, clip, min_eq_right (hw 1), max_self]
  obtain ⟨z,ho,hr,hzw,ha,hg⟩ := snap w y (0,false) x hx
  have hz₀ := hr.trans hx₀
  refine ⟨z,hzw,by linarith [hzw 0], ?_, ?_, ha.trans (compress w p y hw)⟩
  · have he := hx₁.trans hx₀.symm
    exact (le_antisymm (ho _ _ he.le) (ho _ _ he.ge)).trans hz₀
  · intro i
    have h := clip_mem (r := p i) (hw i)
    have hl : x (i,false) ≤ x (0,false) := by
      rw [hx₀]
      exact sub_nonpos.mpr h.2
    have hu : x (0,false) ≤ x (i,true) := by
      rw [hx₀]
      exact h.1
    have hl' := ho _ _ hl
    have hu' := ho _ _ hu
    rw [hz₀] at hl' hu'
    exact ⟨coord w z hzw hz₀ (hg _), hu', by linarith [hzw i]⟩

lemma approximation {n : ℕ} (a b p q : Fin (n+2) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hpq : anchored a b p q) :
    ∃ x y : Fin (n+2) → ℝ, anchored a b x y ∧
      (∀ i, x i ∈ grid a ∧ x i ∈ Icc 0 (a i) ∧ y i ∈ grid b ∧ y i ∈ Icc 0 (b i)) ∧
      area a b x y ≤ area a b p q := by
  obtain ⟨hp₀,hq₀,hp₁,hq₁⟩ := hpq
  obtain ⟨z,hza,hz₀,hz₁,hzg,hz⟩ := roundAxis a p (ends b q) ha hp₀ hp₁
  obtain ⟨v,hvb,hv₀,hv₁,hvg,hv⟩ := roundAxis b q z hb hq₀ hq₁
  refine ⟨fun i => z (i,true), fun i => v (i,true), ⟨hz₀,hv₀,hz₁,hv₁⟩,
    fun i => ⟨(hzg i).1,(hzg i).2,(hvg i).1,(hvg i).2⟩, ?_⟩
  change volume (rects (ends a (fun i => z (i,true))) (ends b (fun i => v (i,true)))) ≤
    volume (rects (ends a p) (ends b q))
  rw [ends_eq a z hza, ends_eq b v hvb]
  apply (ENNReal.toReal_le_toReal (volume_ne _ _) (volume_ne _ _)).1
  change ar z v ≤ ar (ends a p) (ends b q)
  rw [ar_swap z v]
  rw [ar_swap (ends b q) z] at hv
  exact hv.trans hz

end OMA.Rect

open Set OMA.S_mo_325909

theorem OMA.solution : type_of% @OMA.S_mo_325909.main := by
  classical
  intro n a b hpos _
  have ha : ∀ i, 0 ≤ a i := fun i => (hpos i).1.le
  have hb : ∀ i, 0 ≤ b i := fun i => (hpos i).2.le
  let C : Set ((Fin (n+2) → ℝ) × (Fin (n+2) → ℝ)) := {p | anchored a b p.1 p.2 ∧
    ∀ i, p.1 i ∈ grid a ∧ p.1 i ∈ Icc 0 (a i) ∧ p.2 i ∈ grid b ∧ p.2 i ∈ Icc 0 (b i)}
  have hC : C.Finite := by
    have hA : {x : Fin (n+2) → ℝ | ∀ i, x i ∈ grid a}.Finite :=
      Set.Finite.pi' fun _ => Set.finite_range _
    have hB : {y : Fin (n+2) → ℝ | ∀ i, y i ∈ grid b}.Finite :=
      Set.Finite.pi' fun _ => Set.finite_range _
    apply (hA.prod hB).subset
    intro p hp
    exact ⟨fun i => (hp.2 i).1, fun i => (hp.2 i).2.2.1⟩
  let x₀ : Fin (n+2) → ℝ := fun i => if i = 0 then a 0 else 0
  let y₀ : Fin (n+2) → ℝ := fun i => if i = 0 then b 0 else 0
  have h₀ : anchored a b x₀ y₀ := by simp [anchored, x₀, y₀]
  obtain ⟨u,v,huv,hg,_⟩ := OMA.Rect.approximation a b x₀ y₀ ha hb h₀
  have hne : C.Nonempty := ⟨(u,v), huv, hg⟩
  obtain ⟨q,hq,hmin⟩ := hC.toFinset.exists_min_image (fun z => area a b z.1 z.2)
    (hC.toFinset_nonempty.mpr hne)
  have hqC := hC.mem_toFinset.mp hq
  refine ⟨q.1,q.2,hqC.1,hqC.2,?_⟩
  intro x y hxy
  obtain ⟨s,t,hst,hstg,hstle⟩ := OMA.Rect.approximation a b x y ha hb hxy
  have hm := hmin (s,t) (hC.mem_toFinset.mpr ⟨hst,hstg⟩)
  exact hm.trans hstle