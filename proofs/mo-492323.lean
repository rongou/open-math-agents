import OMAStatements.S_mo_492323

open OMA.S_mo_492323

namespace MO492323

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]

lemma symm {f g : C(X, Y)} (h : CHomotopic f g) : CHomotopic g f := by
  obtain ⟨Z, tz, cz, a, b, H, ha, hb⟩ := h
  exact ⟨Z, tz, cz, b, a, H, hb, ha⟩

lemma post {f g : C(X, Y)} (h : CHomotopic f g) (k : C(Y, W)) :
    CHomotopic (k.comp f) (k.comp g) := by
  obtain ⟨Z, tz, cz, a, b, H, ha, hb⟩ := h
  letI := tz
  exact ⟨Z, tz, cz, a, b, k.comp H, fun x => congrArg k (ha x), fun x => congrArg k (hb x)⟩

lemma pre {f g : C(Y, W)} (h : CHomotopic f g) (k : C(X, Y)) :
    CHomotopic (f.comp k) (g.comp k) := by
  obtain ⟨Z, tz, cz, a, b, H, ha, hb⟩ := h
  letI := tz
  let K : C(Z × X, Z × Y) :=
    ⟨fun p => (p.1, k p.2), continuous_fst.prodMk (k.continuous.comp continuous_snd)⟩
  exact ⟨Z, tz, cz, a, b, H.comp K, fun x => ha (k x), fun x => hb (k x)⟩

lemma trans {f g k : C(X, Y)} (hfg : CHomotopic f g) (hgk : CHomotopic g k) :
    CHomotopic f k := by
  classical
  obtain ⟨Z, tz, cz, a, b, H, ha, hb⟩ := hfg
  obtain ⟨T, tt, ct, c, d, K, hc, hd⟩ := hgk
  letI := tz
  letI := tt
  letI := cz
  letI := ct
  let A : Z → Z × T × ℝ := fun z => (z, c, -1)
  let B : ℝ → Z × T × ℝ := fun r => (b, c, r)
  let D : T → Z × T × ℝ := fun t => (b, t, 1)
  have hA : IsConnected (Set.range A) := isConnected_range
    (continuous_id.prodMk continuous_const)
  have hB : IsConnected (Set.range B) := isConnected_range
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hD : IsConnected (Set.range D) := isConnected_range
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hab : (Set.range A ∩ Set.range B).Nonempty :=
    ⟨A b, ⟨b, rfl⟩, ⟨-1, rfl⟩⟩
  have hbd : ((Set.range A ∪ Set.range B) ∩ Set.range D).Nonempty :=
    ⟨D c, Or.inr ⟨1, rfl⟩, ⟨c, rfl⟩⟩
  let S := (Set.range A ∪ Set.range B) ∪ Set.range D
  have hs : IsConnected S := (hA.union hab hB).union hbd hD
  let P := ↥S
  letI : ConnectedSpace P := isConnected_iff_connectedSpace.mp hs
  let coord : P × X → ℝ := fun p => p.1.val.2.2
  have coord_cont : Continuous coord :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
  let left : P × X → Y := fun p => H (p.1.val.1, p.2)
  let right : P × X → Y := fun p => K (p.1.val.2.1, p.2)
  have left_cont : Continuous left := H.continuous.comp
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have right_cont : Continuous right := K.continuous.comp
    ((continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  let glue : P × X → Y := fun p => if coord p ≤ 0 then left p else right p
  have middle (p : P × X) (hlo : -1 < coord p) (hhi : coord p < 1) :
      left p = right p := by
    rcases p.1.property with (⟨z, hz⟩ | ⟨r, hr⟩) | ⟨t, ht⟩
    · have hEq : coord p = -1 :=
        (congrArg (fun q : Z × T × ℝ => q.2.2) hz).symm
      linarith
    · have hz : p.1.val.1 = b := (congrArg Prod.fst hr).symm
      have ht : p.1.val.2.1 = c :=
        (congrArg (fun q : Z × T × ℝ => q.2.1) hr).symm
      change H (p.1.val.1, p.2) = K (p.1.val.2.1, p.2)
      rw [hz, ht, hb, hc]
    · have hEq : coord p = 1 :=
        (congrArg (fun q : Z × T × ℝ => q.2.2) ht).symm
      linarith
  have left_eq (p : P × X) (hp : coord p < 1) : glue p = left p := by
    by_cases h : coord p ≤ 0
    · exact if_pos h
    · exact (if_neg h).trans (middle p (by linarith) hp).symm
  have right_eq (p : P × X) (hp : -1 < coord p) : glue p = right p := by
    by_cases h : coord p ≤ 0
    · exact (if_pos h).trans (middle p hp (by linarith))
    · exact if_neg h
  have glue_cont : Continuous glue := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : coord p < 1
    · apply left_cont.continuousAt.congr
      filter_upwards [(isOpen_lt coord_cont continuous_const).mem_nhds hp] with q hq
      exact (left_eq q hq).symm
    · have hp' : -1 < coord p := by linarith
      apply right_cont.continuousAt.congr
      filter_upwards [(isOpen_lt continuous_const coord_cont).mem_nhds hp'] with q hq
      exact (right_eq q hq).symm
  let pa : P := ⟨A a, Or.inl (Or.inl ⟨a, rfl⟩)⟩
  let pd : P := ⟨D d, Or.inr ⟨d, rfl⟩⟩
  refine ⟨P, inferInstance, inferInstance, pa, pd, ⟨glue, glue_cont⟩, ?_, ?_⟩
  · intro x
    change glue (pa, x) = f x
    rw [left_eq (pa, x) (by norm_num [coord, pa, A])]
    exact ha x
  · intro x
    change glue (pd, x) = k x
    rw [right_eq (pd, x) (by norm_num [coord, pd, D])]
    exact hd x

end MO492323

theorem OMA.solution : type_of% @OMA.S_mo_492323.main := by
  intro X Y W _ _ _ f g
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, hi, hif⟩ ⟨j, hj, hjg⟩
    refine ⟨i.comp j, ?_, ?_⟩
    · apply MO492323.trans (g := g.comp j) _ hj
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
        MO492323.post (MO492323.pre hi j) g
    · apply MO492323.trans (g := i.comp f) _ hif
      simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
        MO492323.post (MO492323.pre hjg f) i
  · rintro ⟨i, hi, hif⟩ ⟨k, hk, hkfg⟩
    have hki : CHomotopic (k.comp g) i := by
      apply MO492323.trans (g := (k.comp g).comp (f.comp i))
      · simpa only [ContinuousMap.comp_id] using
          MO492323.post (MO492323.symm hi) (k.comp g)
      · simpa only [ContinuousMap.comp_assoc, ContinuousMap.id_comp] using
          MO492323.pre hkfg i
    refine ⟨f.comp k, ?_, ?_⟩
    · simpa only [ContinuousMap.comp_assoc] using hk
    · apply MO492323.trans (g := f.comp i) _ hi
      simpa only [ContinuousMap.comp_assoc] using MO492323.post hki f
  · rintro ⟨j, hj, hjg⟩ ⟨k, hk, hkfg⟩
    have hfj : CHomotopic (f.comp k) j := by
      apply MO492323.trans (g := (j.comp g).comp (f.comp k))
      · simpa only [ContinuousMap.id_comp] using
          MO492323.pre (MO492323.symm hjg) (f.comp k)
      · simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using
          MO492323.post hk j
    refine ⟨k.comp g, ?_, ?_⟩
    · apply MO492323.trans (g := j.comp g) _ hjg
      simpa only [ContinuousMap.comp_assoc] using MO492323.pre hfj g
    · simpa only [ContinuousMap.comp_assoc] using hkfg
