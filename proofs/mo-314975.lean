import OMAStatements.S_mo_314975

/- Crux.
For every topological space X, every continuous p : C(X, KleinBottle),
and every family C : KleinBottle → BundleIntervalChart p, assume
  (∀ b : KleinBottle, b ∈ (C b).base) and
  (∀ a b : KleinBottle, (C a).LinearOverlap (C b)).
Then there exist n k : ℕ, A : HalfPrismAtlas X n (Fin k), and
b : KleinBottle ≃ₜ Realization A.middleComplex such that
  ∀ (i : Fin k) (z : simplexSet (A.core i)),
    p (A.chart i (z, 0)) = b.symm (A.corePoint i z).

Each grid square is divided into four triangles by joining its center
to its corners. Corner and center hat functions identify the barycentric
weights on overlaps and are preserved by the edge identifications.
Over each triangle the interval is divided at its midpoint. The linear
transition maps either preserve or exchange the resulting half-prisms.
-/

open scoped BigOperators
open OMA.S_mo_314975

namespace OMA

private theorem elementarySubset {n : ℕ} {K L : FiniteComplex n}
    (h : ElementaryCollapse K L) : L.faces ⊆ K.faces := by
  obtain ⟨s, _, t, _, _, _, _, _, hL⟩ := h
  rw [hL]
  exact (Finset.erase_subset t _).trans (Finset.erase_subset s _)

private theorem elementaryRetraction {n : ℕ} {K L : FiniteComplex n}
    (h : ElementaryCollapse K L) :
    ∃ r : C(Realization K, Realization L),
      r.comp (inclusion (elementarySubset h)) = ContinuousMap.id _ ∧
      ((inclusion (elementarySubset h)).comp r).Homotopic (ContinuousMap.id _) := by
  have hsub := elementarySubset h
  obtain ⟨s, hs, t, ht, htn, hts, hcard, hfree, hL⟩ := h
  have hts' : t ⊆ s := Finset.ssubset_iff_subset_ne.mp hts |>.1
  obtain ⟨a, has, hat⟩ := Finset.exists_of_ssubset hts
  let m (x : Realization K) : ℝ := t.inf' htn x.val
  have m_le (x : Realization K) {i : Fin n} (hi : i ∈ t) : m x ≤ x.val i :=
    Finset.inf'_le x.val hi
  have m_nonneg (x : Realization K) : 0 ≤ m x :=
    Finset.le_inf' htn x.val (fun i _ => x.property.1 i)
  have m_eq (x : Realization K) : ∃ i ∈ t, m x = x.val i := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image t x.val htn
    exact ⟨i, hi, le_antisymm (m_le x hi) (Finset.le_inf' htn x.val hmin)⟩
  have mc : Continuous m := by
    have hc := Continuous.finset_inf' htn
      (f := fun i (x : Realization K) => x.val i)
      (fun i _ => (continuous_apply i).comp continuous_subtype_val)
    convert hc using 1
    funext x
    simp [m, Finset.inf'_apply]
  let y (x : Realization K) (d : ℝ) (i : Fin n) : ℝ :=
    x.val i - (if i ∈ t then d else 0) + if i = a then (t.card : ℝ) * d else 0
  have y_nonneg (x : Realization K) (d : ℝ) (hd : 0 ≤ d) (hdm : d ≤ m x) (i : Fin n) :
      0 ≤ y x d i := by
    have hs₀ : 0 ≤ x.val i := x.property.1 i
    have hs₁ : 0 ≤ (t.card : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
    by_cases hi : i ∈ t
    · have hi' : i ≠ a := fun he => hat (by simpa [he] using hi)
      have hdi := hdm.trans (m_le x hi)
      simpa only [y, if_pos hi, if_neg hi', add_zero] using (sub_nonneg.mpr hdi)
    · by_cases hi' : i = a
      · simpa only [y, if_neg hi, if_pos hi', sub_zero] using add_nonneg hs₀ hs₁
      · simpa only [y, if_neg hi, if_neg hi', sub_zero, add_zero] using hs₀
  have y_sum (x : Realization K) (d : ℝ) : ∑ i, y x d i = 1 := by
    simp only [y, Finset.sum_add_distrib, Finset.sum_sub_distrib, x.property.2.1,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_filter]
    simp
  have y_zero (x : Realization K) (i : Fin n) : y x 0 i = x.val i := by
    simp [y]
  have support_s (x : Realization K) {v : Finset (Fin n)} (hv : v ∈ K.faces)
      (hx : ∀ i ∉ v, x.val i = 0) (htv : t ⊆ v) (d : ℝ) :
      ∀ i ∉ s, y x d i = 0 := by
    have hvs : v ⊆ s := by
      by_cases he : v = t
      · simpa [he] using hts'
      · have hvs' : v = s := hfree v hv (Finset.ssubset_iff_subset_ne.mpr ⟨htv, Ne.symm he⟩)
        exact hvs' ▸ Finset.Subset.refl s
    intro i hi
    have hiv : i ∉ v := fun h => hi (hvs h)
    have hit : i ∉ t := fun h => hi (hts' h)
    have hia : i ≠ a := fun h => hi (h.symm ▸ has)
    simp [y, hx i hiv, hit, hia]
  have m_zero (x : Realization K) {v : Finset (Fin n)}
      (hx : ∀ i ∉ v, x.val i = 0) (htv : ¬ t ⊆ v) : m x = 0 := by
    have : ∃ i ∈ t, i ∉ v := by simpa [Finset.Subset.antisymm_iff, Finset.subset_iff] using htv
    obtain ⟨i, hi, hiv⟩ := this
    exact le_antisymm ((m_le x hi).trans_eq (hx i hiv)) (m_nonneg x)
  have y_inK (x : Realization K) (d : ℝ) (hd : 0 ≤ d) (hdm : d ≤ m x) :
      y x d ∈ {f : Fin n → ℝ | (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧
        ∃ v ∈ K.faces, ∀ i ∉ v, f i = 0} := by
    refine ⟨y_nonneg x d hd hdm, y_sum x d, ?_⟩
    obtain ⟨v, hv, hx⟩ := x.property.2.2
    by_cases htv : t ⊆ v
    · exact ⟨s, hs, support_s x hv hx htv d⟩
    · have hd0 : d = 0 := le_antisymm (hdm.trans_eq (m_zero x hx htv)) hd
      exact ⟨v, hv, fun i hi => by rw [hd0, y_zero, hx i hi]⟩
  have y_inL (x : Realization K) :
      y x (m x) ∈ {f : Fin n → ℝ | (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1 ∧
        ∃ v ∈ L.faces, ∀ i ∉ v, f i = 0} := by
    refine ⟨y_nonneg x _ (m_nonneg x) le_rfl, y_sum x _, ?_⟩
    obtain ⟨v, hv, hx⟩ := x.property.2.2
    by_cases htv : t ⊆ v
    · obtain ⟨j, hjt, hjmin⟩ := m_eq x
      have hjs := hts' hjt
      have hja : j ≠ a := fun h => hat (h ▸ hjt)
      have hasj : a ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm hja, has⟩
      have hface := K.closedUnderFaces hs (Finset.erase_subset j s) ⟨a, hasj⟩
      have hns : s.erase j ≠ s := fun h => Finset.notMem_erase j s (by rwa [h])
      have hnt : s.erase j ≠ t := fun h => hat (h ▸ hasj)
      refine ⟨s.erase j, hL ▸ Finset.mem_erase.mpr ⟨hnt, Finset.mem_erase.mpr ⟨hns, hface⟩⟩, ?_⟩
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [y, hjt, hja, hjmin]
      · exact support_s x hv hx htv _ i (fun his => hi (Finset.mem_erase.mpr ⟨hij, his⟩))
    · have hvs : v ≠ s := fun h => htv (h.symm ▸ hts')
      have hvt : v ≠ t := fun h => htv (h.symm ▸ Finset.Subset.refl t)
      refine ⟨v, hL ▸ Finset.mem_erase.mpr ⟨hvt, Finset.mem_erase.mpr ⟨hvs, hv⟩⟩, ?_⟩
      intro i hi
      rw [m_zero x hx htv, y_zero, hx i hi]
  have yc {A : Type} [TopologicalSpace A] {x : A → Realization K} {d : A → ℝ}
      (hx : Continuous x) (hd : Continuous d) : Continuous fun z => y (x z) (d z) := by
    apply continuous_pi
    intro i
    have hxi : Continuous fun z => (x z).val i :=
      (continuous_apply i).comp (continuous_subtype_val.comp hx)
    have ht' : Continuous fun z => if i ∈ t then d z else 0 := by
      by_cases hi : i ∈ t <;> simp [hi, hd, continuous_const]
    have ha' : Continuous fun z => if i = a then (t.card : ℝ) * d z else 0 := by
      by_cases hi : i = a <;> simp [hi, hd, continuous_const, Continuous.const_mul]
    exact (hxi.sub ht').add ha'
  have yrc : Continuous (fun x : Realization K => y x (m x)) :=
    yc (x := id) (d := m) continuous_id mc
  let r : C(Realization K, Realization L) :=
    ⟨fun x => ⟨y x (m x), y_inL x⟩, yrc.subtype_mk _⟩
  refine ⟨r, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    funext i
    obtain ⟨v, hv, hx⟩ := x.property.2.2
    have htv : ¬ t ⊆ v := by
      intro ht'
      rw [hL] at hv
      obtain ⟨hvt, hvs, hv⟩ := by simpa only [Finset.mem_erase] using hv
      exact hvs (hfree v hv (Finset.ssubset_iff_subset_ne.mpr ⟨ht', Ne.symm hvt⟩))
    change y (inclusion hsub x) (m (inclusion hsub x)) i = x.val i
    rw [m_zero _ hx htv, y_zero]
    rfl
  · apply ContinuousMap.Homotopic.symm
    let d (z : unitInterval × Realization K) : ℝ := z.1.val * m z.2
    have hd (z : unitInterval × Realization K) : 0 ≤ d z :=
      mul_nonneg z.1.property.1 (m_nonneg _)
    have hdm (z : unitInterval × Realization K) : d z ≤ m z.2 :=
      mul_le_of_le_one_left (m_nonneg _) z.1.property.2
    have hdc : Continuous d :=
      (continuous_subtype_val.comp continuous_fst).mul (mc.comp continuous_snd)
    refine ⟨⟨⟨fun z => ⟨y z.2 (d z), y_inK z.2 (d z) (hd z) (hdm z)⟩,
      (yc continuous_snd hdc).subtype_mk _⟩, ?_, ?_⟩⟩
    · intro x
      apply Subtype.ext
      funext i
      change y x (0 * m x) i = x.val i
      rw [zero_mul, y_zero]
    · intro x
      apply Subtype.ext
      funext i
      change y x (1 * m x) i = y x (m x) i
      rw [one_mul]


private theorem complexExt {n : ℕ} {K L : FiniteComplex n}
    (h : K.faces = L.faces) : K = L := by
  cases K
  cases L
  congr

private def deleteVertex {n : ℕ} (K : FiniteComplex n) (v : Fin n) : FiniteComplex n where
  faces := K.faces.filter (v ∉ ·)
  closedUnderFaces := by
    intro s t hs hts ht
    rcases Finset.mem_filter.mp hs with ⟨hs, hv⟩
    exact Finset.mem_filter.mpr ⟨K.closedUnderFaces hs hts ht, fun h => hv (hts h)⟩

private def eraseFreePair {n : ℕ} (K : FiniteComplex n) (s t : Finset (Fin n))
    (hst : t ⊂ s) (hfree : ∀ z ∈ K.faces, t ⊂ z → z = s) : FiniteComplex n where
  faces := (K.faces.erase s).erase t
  closedUnderFaces := by
    intro z f hz hfz hf
    obtain ⟨hzt, hzs, hzK⟩ := by simpa only [Finset.mem_erase] using hz
    have hft : f ≠ t := by
      rintro rfl
      exact hzs (hfree z hzK (Finset.ssubset_iff_subset_ne.mpr ⟨hfz, Ne.symm hzt⟩))
    have hfs : f ≠ s := by
      rintro rfl
      exact hzs (hfree z hzK (Finset.ssubset_of_ssubset_of_subset hst hfz))
    exact Finset.mem_erase.mpr ⟨hft, Finset.mem_erase.mpr ⟨hfs, K.closedUnderFaces hzK hfz hf⟩⟩

private theorem dominatedVertexCollapse {n : ℕ} (K : FiniteComplex n) (v w : Fin n)
    (hvw : v ≠ w) (hdom : ∀ s ∈ K.faces, v ∈ s → insert w s ∈ K.faces) :
    Relation.ReflTransGen ElementaryCollapse K (deleteVertex K v) := by
  classical
  induction K using (measure (fun K : FiniteComplex n => K.faces.card)).wf.induction with
  | h K ih =>
    let D := K.faces.filter (fun s => v ∈ s ∧ w ∉ s)
    by_cases hD : D.Nonempty
    · obtain ⟨t, htD, hmax⟩ := Finset.exists_max_image D Finset.card hD
      obtain ⟨ht, hvt, hwt⟩ := Finset.mem_filter.mp htD
      let s := insert w t
      have hs : s ∈ K.faces := hdom t ht hvt
      have hts : t ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert _ _, ?_⟩
        intro h
        exact hwt (by rw [h]; exact Finset.mem_insert_self _ _)
      have hfree (z : Finset (Fin n)) (hzK : z ∈ K.faces) (htz : t ⊂ z) : z = s := by
        have htz' := (Finset.ssubset_iff_subset_ne.mp htz).1
        have hvz := htz' hvt
        have hwz : w ∈ z := by
          by_contra hn
          exact (Nat.not_le_of_lt (Finset.card_lt_card htz)) (hmax z (Finset.mem_filter.mpr ⟨hzK, hvz, hn⟩))
        have hvz' : v ∈ z.erase w := Finset.mem_erase.mpr ⟨hvw, hvz⟩
        have hz' : z.erase w ∈ K.faces :=
          K.closedUnderFaces hzK (Finset.erase_subset _ _) ⟨v, hvz'⟩
        have htz'' : t ⊆ z.erase w := fun i hi =>
          Finset.mem_erase.mpr ⟨fun he => hwt (by simpa [he] using hi), htz' hi⟩
        have hzt : z.erase w = t := by
          symm
          apply Finset.eq_of_subset_of_card_le htz''
          exact hmax _ (Finset.mem_filter.mpr ⟨hz', hvz', Finset.notMem_erase _ _⟩)
        change z = insert w t
        rw [← hzt, Finset.insert_erase hwz]
      let K' := eraseFreePair K s t hts hfree
      have hK' : ElementaryCollapse K K' :=
        ⟨s, hs, t, ht, ⟨v, hvt⟩, hts, (Finset.card_insert_of_notMem hwt).symm, hfree, rfl⟩
      have hlt : K'.faces.card < K.faces.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · exact (Finset.erase_subset t _).trans (Finset.erase_subset s _)
        · intro he
          have : t ∈ K'.faces := by rwa [he]
          exact Finset.notMem_erase _ _ this
      have hdom' (z : Finset (Fin n)) (hz : z ∈ K'.faces) (hvz : v ∈ z) :
          insert w z ∈ K'.faces := by
        obtain ⟨hzt, hzs, hzK⟩ := by simpa only [K', eraseFreePair, Finset.mem_erase] using hz
        change insert w z ∈ (K.faces.erase s).erase t
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hdom z hzK hvz⟩⟩
        · intro he
          exact hwt (by rw [← he]; exact Finset.mem_insert_self _ _)
        · intro he
          by_cases h : w ∈ z
          · exact hzs ((Finset.insert_eq_of_mem h).symm.trans he)
          · apply hzt
            have hh := congrArg (fun a : Finset (Fin n) => a.erase w) he
            simpa [s, Finset.erase_eq_of_notMem, h, hwt] using hh
      have hd : deleteVertex K' v = deleteVertex K v := by
        apply complexExt
        apply Finset.ext
        intro z
        simp only [deleteVertex, Finset.mem_filter, K', eraseFreePair, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, h⟩, hv⟩
          exact ⟨h, hv⟩
        · rintro ⟨h, hv⟩
          exact ⟨⟨fun he => hv (he ▸ hvt),
            fun he => hv (he ▸ Finset.mem_insert_of_mem hvt), h⟩, hv⟩
      exact (Relation.ReflTransGen.single hK').trans (hd ▸ ih K' hlt hdom')
    · have hd : deleteVertex K v = K := by
        apply complexExt
        apply Finset.ext
        intro z
        simp only [deleteVertex, Finset.mem_filter, and_iff_left_iff_imp]
        intro hz hvz
        have hz' : ({v} : Finset (Fin n)) ∈ K.faces :=
          K.closedUnderFaces hz (Finset.singleton_subset_iff.mpr hvz) (Finset.singleton_nonempty _)
        exact hD ⟨{v}, Finset.mem_filter.mpr ⟨hz', by simp [Ne.symm hvw]⟩⟩
      rw [hd]

private def inducedComplex {n : ℕ} (K : FiniteComplex n) (V : Finset (Fin n)) : FiniteComplex n where
  faces := K.faces.filter (· ⊆ V)
  closedUnderFaces := by
    intro s t hs hts ht
    rcases Finset.mem_filter.mp hs with ⟨hs, hsv⟩
    exact Finset.mem_filter.mpr ⟨K.closedUnderFaces hs hts ht, hts.trans hsv⟩

private theorem rankedCollapse {n : ℕ} (K : FiniteComplex n) (V : Finset (Fin n))
    (π : Fin n → Fin n) (hπ : ∀ v ∉ V, π v ∈ V)
    (hdom : ∀ s ∈ K.faces, ∀ v ∈ s, v ∉ V →
      (∀ w ∈ s, w ∉ V → v ≤ w) → insert (π v) s ∈ K.faces) :
    Relation.ReflTransGen ElementaryCollapse K (inducedComplex K V) := by
  classical
  let remaining (K : FiniteComplex n) :=
    (Finset.univ : Finset (Fin n)).filter (fun v => v ∉ V ∧ ∃ s ∈ K.faces, v ∈ s)
  induction K using (measure (fun K : FiniteComplex n => (remaining K).card)).wf.induction with
  | h K ih =>
    by_cases hR : (remaining K).Nonempty
    · let v := (remaining K).min' hR
      have hvR : v ∈ remaining K := Finset.min'_mem _ _
      obtain ⟨hvV, s, hsK, hvs⟩ := (Finset.mem_filter.mp hvR).2
      have hle (z : Finset (Fin n)) (hz : z ∈ K.faces) (w : Fin n) (hw : w ∈ z) (hwV : w ∉ V) :
          v ≤ w :=
        Finset.min'_le _ w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwV, z, hz, hw⟩)
      let K' := deleteVertex K v
      have hmem {z : Finset (Fin n)} : z ∈ K'.faces ↔ z ∈ K.faces ∧ v ∉ z := Finset.mem_filter
      have hstep : Relation.ReflTransGen ElementaryCollapse K K' :=
        dominatedVertexCollapse K v (π v) (fun he => hvV (he ▸ hπ v hvV))
          (fun z hz hvz => hdom z hz v hvz hvV (hle z hz))
      have hrlt : (remaining K').card < (remaining K).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro w hw
          obtain ⟨hwV, z, hz, hwz⟩ := (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwV, z, (hmem.mp hz).1, hwz⟩
        · intro he
          have hvR' : v ∈ remaining K' := he.symm ▸ hvR
          obtain ⟨_, z, hz, hvz⟩ := (Finset.mem_filter.mp hvR').2
          exact (hmem.mp hz).2 hvz
      have hdom' (z : Finset (Fin n)) (hz : z ∈ K'.faces) (u : Fin n) (hu : u ∈ z)
          (huV : u ∉ V) (hum : ∀ w ∈ z, w ∉ V → u ≤ w) : insert (π u) z ∈ K'.faces := by
        obtain ⟨hzK, hvz⟩ := hmem.mp hz
        exact hmem.mpr ⟨hdom z hzK u hu huV hum,
          fun hv => (Finset.mem_insert.mp hv).elim (fun he => hvV (he ▸ hπ u huV)) hvz⟩
      have heq : inducedComplex K' V = inducedComplex K V := by
        apply complexExt
        apply Finset.ext
        intro z
        simp only [inducedComplex, Finset.mem_filter, hmem]
        constructor
        · rintro ⟨⟨hz, _⟩, hzV⟩
          exact ⟨hz, hzV⟩
        · rintro ⟨hz, hzV⟩
          exact ⟨⟨hz, fun hvz => hvV (hzV hvz)⟩, hzV⟩
      exact hstep.trans (heq ▸ ih K' hrlt hdom')
    · have heq : inducedComplex K V = K := by
        apply complexExt
        apply Finset.ext
        intro z
        simp only [inducedComplex, Finset.mem_filter, and_iff_left_iff_imp]
        intro hz w hw
        by_contra hwV
        exact hR ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwV, z, hz, hw⟩⟩
      rw [heq]


private theorem collapseSequenceRetraction {n : ℕ} {K L : FiniteComplex n}
    (hs : Relation.ReflTransGen ElementaryCollapse K L) :
    ∃ (h : L.faces ⊆ K.faces) (r : C(Realization K, Realization L)),
      SimpleSimplicialMap r ∧ ((inclusion h).comp r).Homotopic (ContinuousMap.id _) := by
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨Finset.Subset.refl _, ContinuousMap.id _, SimpleSimplicialMap.identity _, ?_⟩
    have he : inclusion (Finset.Subset.refl L.faces) = ContinuousMap.id (Realization L) := by
      rfl
    rw [he, ContinuousMap.comp_id]
  | @head A B hAB _ ih =>
    obtain ⟨r, hr, hh⟩ := elementaryRetraction hAB
    obtain ⟨hBL, f, hf, hg⟩ := ih
    let hB := elementarySubset hAB
    have hsimple : SimpleSimplicialMap r :=
      .collapse hB r hAB ⟨hr ▸ ContinuousMap.Homotopic.refl _, hh⟩
    refine ⟨hBL.trans hB, f.comp r, .comp hsimple hf, ?_⟩
    have he : inclusion (hBL.trans hB) = (inclusion hB).comp (inclusion hBL) := by
      rfl
    rw [he]
    have hs := (ContinuousMap.Homotopic.refl (inclusion hB)).comp
      (hg.comp (ContinuousMap.Homotopic.refl r))
    simp only [ContinuousMap.id_comp] at hs
    simpa only [ContinuousMap.comp_assoc] using hs.trans hh


private theorem inducedSubset {n : ℕ} (K : FiniteComplex n) (V : Finset (Fin n)) :
    (inducedComplex K V).faces ⊆ K.faces := by
  exact Finset.filter_subset _ _

open Set Topology

private abbrev Square := unitInterval × unitInterval

private def End (x : unitInterval) : Prop := x.val = 0 ∨ x.val = 1

private def Corner (x : Square) : Prop := End x.1 ∧ End x.2

private def FlipEnds (x y : unitInterval) : Prop :=
  (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)

private def Vertical (x y : Square) : Prop :=
  FlipEnds x.1 y.1 ∧ y.2.val = 1 - x.2.val

private def Horizontal (x y : Square) : Prop :=
  x.1 = y.1 ∧ FlipEnds x.2 y.2

private def SquareRel (x y : Square) : Prop :=
  x = y ∨ Vertical x y ∨ Horizontal x y ∨ (Corner x ∧ Corner y)

private theorem flip_ends_symm {x y : unitInterval} (h : FlipEnds x y) : FlipEnds y x := by
  rcases h with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩

private theorem flip_ends_left {x y : unitInterval} (h : FlipEnds x y) : End x :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)

private theorem flip_ends_right {x y : unitInterval} (h : FlipEnds x y) : End y :=
  flip_ends_left (flip_ends_symm h)

private theorem flip_ends_eq {x y z : unitInterval} (h : FlipEnds x y) (k : FlipEnds y z) :
    x = z := by
  apply Subtype.ext
  change x.val = z.val
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases k with ⟨c, d⟩ | ⟨c, d⟩ <;> linarith

private theorem vertical_symm {x y : Square} (h : Vertical x y) : Vertical y x := by
  exact ⟨flip_ends_symm h.1, by linarith [h.2]⟩

private theorem horizontal_symm {x y : Square} (h : Horizontal x y) : Horizontal y x :=
  ⟨h.1.symm, flip_ends_symm h.2⟩

private theorem vertical_corner_left {x y : Square} (h : Vertical x y)
    (hy : End y.2) : Corner x := by
  refine ⟨flip_ends_left h.1, ?_⟩
  rcases hy with hy | hy
  · exact Or.inr (by linarith [h.2])
  · exact Or.inl (by linarith [h.2])

private theorem horizontal_corner_left {x y : Square} (h : Horizontal x y)
    (hy : End y.1) : Corner x :=
  ⟨h.1.symm ▸ hy, flip_ends_left h.2⟩

private theorem squareRel_trans {x y z : Square} (h : SquareRel x y) (k : SquareRel y z) :
    SquareRel x z := by
  rcases h with rfl | h | h | h
  · exact k
  · rcases k with rfl | k | k | k
    · exact Or.inr (Or.inl h)
    · left
      exact Prod.ext (flip_ends_eq h.1 k.1) (Subtype.ext (by change x.2.val = z.2.val; linarith [h.2, k.2]))
    · exact Or.inr (Or.inr (Or.inr
        ⟨vertical_corner_left h (flip_ends_left k.2),
          horizontal_corner_left (horizontal_symm k) (flip_ends_right h.1)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨vertical_corner_left h k.1.2, k.2⟩))
  · rcases k with rfl | k | k | k
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr
        ⟨horizontal_corner_left h (flip_ends_left k.1),
          vertical_corner_left (vertical_symm k) (flip_ends_right h.2)⟩))
    · exact Or.inl (Prod.ext (h.1.trans k.1) (flip_ends_eq h.2 k.2))
    · exact Or.inr (Or.inr (Or.inr ⟨horizontal_corner_left h k.1.1, k.2⟩))
  · rcases k with rfl | k | k | k
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, vertical_corner_left (vertical_symm k) h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, horizontal_corner_left (horizontal_symm k) h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, k.2⟩))

private abbrev squareQuot (x : Square) : KleinBottle := Quot.mk KleinEdge x

private theorem vertical_quot {x y : Square} (h : Vertical x y) : squareQuot x = squareQuot y := by
  rcases h.1 with k | k
  · exact Quot.sound (r := KleinEdge) (Or.inl ⟨k.1, k.2, h.2⟩)
  · exact (Quot.sound (r := KleinEdge) (Or.inl ⟨k.2, k.1, by linarith [h.2]⟩)).symm

private theorem horizontal_quot {x y : Square} (h : Horizontal x y) : squareQuot x = squareQuot y := by
  rcases h.2 with k | k
  · exact Quot.sound (r := KleinEdge) (Or.inr ⟨k.1, k.2, h.1⟩)
  · exact (Quot.sound (r := KleinEdge) (Or.inr ⟨k.2, k.1, h.1.symm⟩)).symm

private theorem corner_quot (x : Square) (h : Corner x) :
    squareQuot x = squareQuot (0, 0) := by
  have h01 : squareQuot (0, 0) = squareQuot (0, 1) :=
    horizontal_quot ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h11 : squareQuot (0, 0) = squareQuot (1, 1) :=
    vertical_quot ⟨Or.inl ⟨rfl, rfl⟩, by norm_num⟩
  have h10 : squareQuot (0, 1) = squareQuot (1, 0) :=
    vertical_quot ⟨Or.inl ⟨rfl, rfl⟩, by norm_num⟩
  obtain ⟨x, y⟩ := x
  obtain ⟨hx, hy⟩ := h
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · have hx' : x = 0 := Subtype.ext hx
    have hy' : y = 0 := Subtype.ext hy
    simp [hx', hy']
  · have hx' : x = 0 := Subtype.ext hx
    have hy' : y = 1 := Subtype.ext hy
    simpa [hx', hy'] using h01.symm
  · have hx' : x = 1 := Subtype.ext hx
    have hy' : y = 0 := Subtype.ext hy
    simpa [hx', hy'] using (h01.trans h10).symm
  · have hx' : x = 1 := Subtype.ext hx
    have hy' : y = 1 := Subtype.ext hy
    simpa [hx', hy'] using h11.symm

private theorem squareQuot_eq_iff (x y : Square) : squareQuot x = squareQuot y ↔ SquareRel x y := by
  constructor
  · intro h
    let s : Setoid Square :=
      ⟨SquareRel, fun x => Or.inl rfl, fun h =>
        h.elim (Or.inl ∘ Eq.symm) (fun h => Or.inr (h.elim (Or.inl ∘ vertical_symm)
          (fun h => Or.inr (h.elim (Or.inl ∘ horizontal_symm) (Or.inr ∘ And.symm))))), squareRel_trans⟩
    let f : KleinBottle → Quotient s := Quot.lift (Quotient.mk s) fun x y h => by
      apply Quotient.sound
      rcases h with ⟨h0, h1, hr⟩ | ⟨h0, h1, he⟩
      · exact Or.inr (Or.inl ⟨Or.inl ⟨h0, h1⟩, hr⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨he, Or.inl ⟨h0, h1⟩⟩))
    exact Quotient.exact (congrArg f h)
  · rintro (he | hv | hh | ⟨hx, hy⟩)
    · exact congrArg squareQuot he
    · exact vertical_quot hv
    · exact horizontal_quot hh
    · exact (corner_quot x hx).trans (corner_quot y hy).symm

private theorem squareQuot_isQuotientMap : IsQuotientMap squareQuot :=
  isQuotientMap_quot_mk

private theorem compactKleinBottle : CompactSpace KleinBottle :=
  squareQuot_isQuotientMap.surjective.compactSpace squareQuot_isQuotientMap.continuous

private theorem isClosed_squareRel : IsClosed {z : Square × Square | SquareRel z.1 z.2} := by
  have hxf : Continuous (fun z : Square × Square => z.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hxs : Continuous (fun z : Square × Square => z.1.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hyf : Continuous (fun z : Square × Square => z.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hys : Continuous (fun z : Square × Square => z.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hEnd {f : Square × Square → ℝ} (hf : Continuous f) :
      IsClosed {z | f z = 0 ∨ f z = 1} :=
    (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)
  have hFlip {f g : Square × Square → ℝ} (hf : Continuous f) (hg : Continuous g) :
      IsClosed {z | (f z = 0 ∧ g z = 1) ∨ (f z = 1 ∧ g z = 0)} :=
    ((isClosed_eq hf continuous_const).inter (isClosed_eq hg continuous_const)).union
      ((isClosed_eq hf continuous_const).inter (isClosed_eq hg continuous_const))
  exact (isClosed_eq continuous_fst continuous_snd).union
    (((hFlip hxf hyf).inter (isClosed_eq hys (continuous_const.sub hxs))).union
      (((isClosed_eq (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)).inter
        (hFlip hxs hys)).union (((hEnd hxf).inter (hEnd hxs)).inter ((hEnd hyf).inter (hEnd hys)))))

private theorem t2KleinBottle : T2Space KleinBottle := by
  have hq := squareQuot_isQuotientMap
  have hc : IsClosedMap squareQuot := by
    intro F hF
    apply hq.isClosed_preimage.mp
    have he : squareQuot ⁻¹' (squareQuot '' F) =
        Prod.snd '' ({z : Square × Square | z.1 ∈ F} ∩ {z | SquareRel z.1 z.2}) := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        exact ⟨(y, x), ⟨hy, (squareQuot_eq_iff y x).mp he⟩, rfl⟩
      · rintro ⟨⟨y, z⟩, ⟨hy, he⟩, rfl⟩
        exact ⟨y, hy, (squareQuot_eq_iff y z).mpr he⟩
    rw [he]
    exact isClosedMap_snd_of_compactSpace _ ((hF.preimage continuous_fst).inter isClosed_squareRel)
  have hproper : IsProperMap squareQuot :=
    isProperMap_iff_isClosedMap_and_compact_fibers.mpr
      ⟨hq.continuous, hc, fun y => ((hq.isClosed_preimage.mpr (by
        obtain ⟨x, rfl⟩ := hq.surjective y
        simpa using hc {x} isClosed_singleton))).isCompact⟩
  have hsurj : Function.Surjective (Prod.map squareQuot squareQuot) :=
    hq.surjective.prodMap hq.surjective
  have hprod := (hproper.prodMap hproper)
  apply t2_iff_isClosed_diagonal.mpr
  apply (hprod.isClosedMap.isQuotientMap hprod.continuous hsurj).isClosed_preimage.mp
  have he : (Prod.map squareQuot squareQuot) ⁻¹' diagonal KleinBottle =
      {z : Square × Square | SquareRel z.1 z.2} :=
    Set.ext fun z => squareQuot_eq_iff z.1 z.2
  rw [he]
  exact isClosed_squareRel

open scoped BigOperators

private def simplexSet {n : ℕ} (s : Finset (Fin n)) : Set (Fin n → ℝ) :=
  stdSimplex ℝ (Fin n) ∩ ⋂ i ∈ (sᶜ : Finset (Fin n)), {x | x i = 0}

private theorem simplexSet_mem {n : ℕ} (s : Finset (Fin n)) (x : Fin n → ℝ) :
    x ∈ simplexSet s ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i ∉ s, x i = 0 := by
  simp only [simplexSet, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl, Set.mem_setOf_eq,
    stdSimplex, and_assoc]

private theorem simplexSet_compact {n : ℕ} (s : Finset (Fin n)) : IsCompact (simplexSet s) := by
  apply (isCompact_stdSimplex ℝ (Fin n)).inter_right
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ => isClosed_eq (continuous_apply i) continuous_const))

private abbrev SimplexPieces {n : ℕ} (K : FiniteComplex n) :=
  Σ s : {s // s ∈ K.faces}, simplexSet s.val

private def assemblePoint {n : ℕ} {K : FiniteComplex n} (a : SimplexPieces K) : Realization K :=
  let h := (simplexSet_mem a.1.val a.2.val).mp a.2.property
  ⟨a.2.val, h.1, h.2.1, a.1.val, a.1.property, h.2.2⟩

private theorem assemblePoint_surjective {n : ℕ} (K : FiniteComplex n) :
    Function.Surjective (assemblePoint (K := K)) := by
  intro x
  obtain ⟨s, hs, hxs⟩ := x.property.2.2
  exact ⟨⟨⟨s, hs⟩, ⟨x.val, (simplexSet_mem s x.val).mpr ⟨x.property.1, x.property.2.1, hxs⟩⟩⟩, rfl⟩

private theorem assemblePoint_continuous {n : ℕ} (K : FiniteComplex n) :
    Continuous (assemblePoint (K := K)) := by
  apply continuous_sigma
  intro s
  exact continuous_subtype_val.subtype_mk _

private theorem simplexPieces_compact {n : ℕ} (K : FiniteComplex n) :
    CompactSpace (SimplexPieces K) := by
  classical
  have he : (univ : Set (SimplexPieces K)) =
      ⋃ s : {s // s ∈ K.faces}, Set.range (@Sigma.mk {s // s ∈ K.faces} (fun s => simplexSet s.val) s) := by
    ext a
    constructor
    · intro _
      exact Set.mem_iUnion.mpr ⟨a.1, a.2, Sigma.eta a⟩
    · intro _
      trivial
  constructor
  rw [he]
  apply isCompact_iUnion
  intro s
  letI : CompactSpace (simplexSet s.val) := isCompact_iff_compactSpace.mp (simplexSet_compact _)
  exact isCompact_range continuous_sigmaMk

private theorem realization_compact {n : ℕ} (K : FiniteComplex n) : CompactSpace (Realization K) := by
  letI := simplexPieces_compact K
  exact (assemblePoint_surjective K).compactSpace (assemblePoint_continuous K)

private theorem glueSimplexPieces {Y : Type*} [TopologicalSpace Y] {n : ℕ} (K : FiniteComplex n)
    (g : SimplexPieces K → Y) (hg : IsQuotientMap g)
    (h : ∀ a b : SimplexPieces K, g a = g b ↔ assemblePoint a = assemblePoint b) :
    ∃ e : Realization K ≃ₜ Y, ∀ a, e (assemblePoint a) = g a := by
  classical
  letI := simplexPieces_compact K
  let f := assemblePoint (K := K)
  letI : T2Space (Realization K) := inferInstanceAs (T2Space (Subtype _))
  have hf : IsQuotientMap f :=
    (assemblePoint_continuous K).isClosedMap.isQuotientMap
      (assemblePoint_continuous K) (assemblePoint_surjective K)
  let a (x : Realization K) := (hf.surjective x).choose
  let b (y : Y) := (hg.surjective y).choose
  have ha (x : Realization K) : f (a x) = x := (hf.surjective x).choose_spec
  have hb (y : Y) : g (b y) = y := (hg.surjective y).choose_spec
  have hgf : (g ∘ a) ∘ f = g := by
    funext u
    exact (h (a (f u)) u).mpr (ha (f u))
  have hfg : (f ∘ b) ∘ g = f := by
    funext u
    exact (h (b (g u)) u).mp (hb (g u))
  refine ⟨{
      toFun := g ∘ a
      invFun := f ∘ b
      left_inv := fun x => (congrFun hfg (a x)).trans (ha x)
      right_inv := fun y => (congrFun hgf (b y)).trans (hb y)
      continuous_toFun := hf.continuous_iff.mpr (hgf.symm ▸ hg.continuous)
      continuous_invFun := hg.continuous_iff.mpr (hfg.symm ▸ hf.continuous) }, ?_⟩
  exact congrFun hgf


private def PrismSplit {n : ℕ} (x : Fin n → ℝ) (d : ℝ) (u : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ x i) ∧ (∑ i, u i) = d ∧
    (∀ i j, 0 < u i → u j < x j → j ≤ i)

private theorem prismSplit_unique {n : ℕ} {x : Fin n → ℝ} {d : ℝ} {u v : Fin n → ℝ}
    (hu : PrismSplit x d u) (hv : PrismSplit x d v) : u = v := by
  have notlt {a b : Fin n → ℝ} (ha : PrismSplit x d a) (hb : PrismSplit x d b)
      (i : Fin n) (hlt : a i < b i) : False := by
    have hap : a i < x i := hlt.trans_le (hb.1 i).2
    have hbp : 0 < b i := (ha.1 i).1.trans_lt hlt
    have hab (j : Fin n) : a j ≤ b j := by
      rcases lt_trichotomy j i with hji | rfl | hij
      · have ha0 : a j = 0 := by
          apply le_antisymm _ (ha.1 j).1
          exact le_of_not_gt (fun hj => (not_le_of_gt hji) (ha.2.2 j i hj hap))
        exact ha0.symm ▸ (hb.1 j).1
      · exact hlt.le
      · have hbx : b j = x j :=
          le_antisymm (hb.1 j).2
            (le_of_not_gt (fun hj => (not_le_of_gt hij) (hb.2.2 i j hbp hj)))
        exact hbx.symm ▸ (ha.1 j).2
    have hsum := Finset.sum_lt_sum (fun j _ => hab j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [ha.2.1, hb.2.1] at hsum
    exact (lt_irrefl _) hsum
  funext i
  exact le_antisymm (le_of_not_gt (notlt hv hu i)) (le_of_not_gt (notlt hu hv i))

private theorem prismSplit_exists {n : ℕ} (x : Fin n → ℝ) (d : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hd : 0 ≤ d) (hdx : d ≤ ∑ i, x i) :
    ∃ u, PrismSplit x d u := by
  induction n generalizing d with
  | zero =>
    have hd0 : d = 0 := le_antisymm (by simpa using hdx) hd
    exact ⟨fun _ => 0, fun i => Fin.elim0 i, by simp [hd0], fun i => Fin.elim0 i⟩
  | succ n ih =>
    let x' (i : Fin n) := x i.castSucc
    let a := min d (x (Fin.last n))
    let d' := d - a
    have ha0 : 0 ≤ a := le_min hd (hx _)
    have had : a ≤ d := min_le_left _ _
    have hax : a ≤ x (Fin.last n) := min_le_right _ _
    have hd' : 0 ≤ d' := sub_nonneg.mpr had
    have hd'x : d' ≤ ∑ i, x' i := by
      simp only [Fin.sum_univ_castSucc] at hdx
      have hsum : 0 ≤ ∑ i, x' i := Finset.sum_nonneg fun i _ => hx i.castSucc
      rcases le_total d (x (Fin.last n)) with h | h
      · simpa [d', a, min_eq_left h] using hsum
      · have hh : d - x (Fin.last n) ≤ ∑ i, x' i := by simpa [x', sub_le_iff_le_add] using hdx
        simpa [d', a, min_eq_right h] using hh
    obtain ⟨u, hu⟩ := ih x' d' (fun i => hx _) hd' hd'x
    refine ⟨Fin.snoc u a, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using And.intro ha0 hax
      · simpa [x'] using hu.1 i
    · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hu.2.1]
      dsimp [d']
      ring
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact fun _ _ => Fin.le_last j
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · intro hui hja
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hui hja
          have hsum : 0 < ∑ i, u i :=
            Finset.sum_pos' (fun i _ => (hu.1 i).1) ⟨i, Finset.mem_univ i, hui⟩
          have hd'pos : 0 < d' := hu.2.1 ▸ hsum
          exfalso
          rcases le_total d (x (Fin.last n)) with h | h
          · simpa [d', a, min_eq_left h] using hd'pos
          · have hab : x (Fin.last n) < x (Fin.last n) := by simpa [a, min_eq_right h] using hja
            exact (lt_irrefl _) hab
        · intro hui huj
          exact Fin.castSucc_le_castSucc_iff.mpr (hu.2.2 i j (by simpa using hui) (by simpa [x'] using huj))

private structure HalfPrismAtlas (X : Type*) [TopologicalSpace X] (n : ℕ) (ι : Type*) where
  middle : Finset (Fin n)
  project : Fin n → Fin n
  baseFace : ι → Finset (Fin n)
  endpoint : ι → Fin n → Fin n
  base_middle : ∀ i, baseFace i ⊆ middle
  project_middle : ∀ v ∈ middle, project v = v
  project_outer : ∀ v ∉ middle, project v ∈ middle
  project_mono : Monotone project
  endpoint_outer : ∀ i v, v ∈ baseFace i → endpoint i v ∉ middle
  project_endpoint : ∀ i v, v ∈ baseFace i → project (endpoint i v) = v
  endpoint_overlap : ∀ i j,
    (∃ v ∈ baseFace i ∩ baseFace j, endpoint i v = endpoint j v) →
      ∀ v ∈ baseFace i ∩ baseFace j, endpoint i v = endpoint j v
  chart : ∀ i, C(simplexSet (baseFace i) × unitInterval, X)
  chart_cover : ∀ x, ∃ i z, chart i z = x
  chart_overlap : ∀ i j (x : simplexSet (baseFace i) × unitInterval)
      (y : simplexSet (baseFace j) × unitInterval),
    chart i x = chart j y ↔ x.1.val = y.1.val ∧ x.2 = y.2 ∧
      (x.2 = 0 ∨ ∀ v, 0 < x.1.val v → endpoint i v = endpoint j v)

namespace HalfPrismAtlas

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {ι : Type*}
variable (A : HalfPrismAtlas X n ι)

private def core (i : ι) : Finset (Fin n) := A.baseFace i

private def upper (i : ι) : Finset (Fin n) := (A.core i).image (A.endpoint i)

private theorem upper_outer {i : ι} {v : Fin n} (hv : v ∈ A.upper i) : v ∉ A.middle := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact A.endpoint_outer i w hw

private def prismFace (i : ι) (s : Finset (Fin n)) : Prop :=
  s ⊆ A.core i ∪ A.upper i ∧
    ∀ v ∈ s, v ∈ A.upper i → ∀ w ∈ s, w ∈ A.core i → w ≤ A.project v

private noncomputable def complex : FiniteComplex n := by
  classical
  exact
    { faces := Finset.univ.filter fun s => ∃ i, A.prismFace i s
      closedUnderFaces := by
        intro s t hs hst _
        obtain ⟨i, hi, horder⟩ := (Finset.mem_filter.mp hs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hst.trans hi,
          fun v hv hvo w hw hwb => horder v (hst hv) hvo w (hst hw) hwb⟩ }

private theorem mem_complex {s : Finset (Fin n)} :
    s ∈ A.complex.faces ↔ ∃ i, A.prismFace i s := by
  classical
  simp [complex]

private theorem domination {s : Finset (Fin n)} (hs : s ∈ A.complex.faces)
    {v : Fin n} (hv : v ∈ s) (hvo : v ∉ A.middle)
    (hmin : ∀ w ∈ s, w ∉ A.middle → v ≤ w) :
    insert (A.project v) s ∈ A.complex.faces := by
  obtain ⟨i, hi, horder⟩ := A.mem_complex.mp hs
  have hvm : v ∈ A.upper i := (Finset.mem_union.mp (hi hv)).resolve_left
    (fun h => hvo (A.base_middle i h))
  have hp : A.project v ∈ A.core i := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvm
    rwa [A.project_endpoint i w hw]
  refine A.mem_complex.mpr ⟨i, ?_, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hp, hi⟩
  · intro u hu huo w hw hwb
    have hu' : u ∈ s := (Finset.mem_insert.mp hu).resolve_left
      (fun h => A.upper_outer huo (h.symm ▸ A.base_middle i hp))
    rcases Finset.mem_insert.mp hw with h | h
    · exact h ▸ A.project_mono (hmin u hu' (A.upper_outer huo))
    · exact horder u hu' huo w h hwb

private def lowerWeight (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  if v ∈ A.middle then x v else 0

private def upperWeight (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ j, if j ∉ A.middle ∧ A.project j = v then x j else 0

private def baseWeight (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  A.lowerWeight x v + A.upperWeight x v

private def height (x : Fin n → ℝ) : ℝ :=
  ∑ v, A.upperWeight x v

private theorem upperWeight_apply {i : ι} {x : Fin n → ℝ}
    (hx : ∀ j ∉ A.core i ∪ A.upper i, x j = 0) (v : Fin n) :
    A.upperWeight x v = if v ∈ A.core i then x (A.endpoint i v) else 0 := by
  unfold upperWeight
  classical
  have hzero (j : Fin n) (hj : j ∉ A.middle ∧ A.project j = v)
      (hn : ¬ (v ∈ A.core i ∧ j = A.endpoint i v)) : x j = 0 := by
    apply hx
    intro hk
    rcases Finset.mem_union.mp hk with hc | he
    · exact hj.1 (A.base_middle i hc)
    · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp he
      have h : w = v := by rw [← A.project_endpoint i w hw, heq, hj.2]
      subst w
      exact hn ⟨hw, heq.symm⟩
  by_cases hv : v ∈ A.core i
  · rw [if_pos hv, Finset.sum_eq_single (A.endpoint i v)]
    · simp [A.endpoint_outer i v hv, A.project_endpoint i v hv]
    · intro j _ hj
      split
      · rename_i h
        exact hzero j h (fun hh => hj hh.2)
      · rfl
    · simp
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i h
      exact hzero j h (fun hh => hv hh.1)
    · rfl

private theorem lowerWeight_zero {i : ι} {x : Fin n → ℝ}
    (hx : ∀ j ∉ A.core i ∪ A.upper i, x j = 0) {v : Fin n} (hv : v ∉ A.core i) :
    A.lowerWeight x v = 0 := by
  by_cases hm : v ∈ A.middle
  · rw [lowerWeight, if_pos hm]
    exact hx v (fun h => (Finset.mem_union.mp h).elim hv (fun h => A.upper_outer h hm))
  · simp [lowerWeight, hm]

private theorem sum_baseWeight (x : Fin n → ℝ) : ∑ v, A.baseWeight x v = ∑ v, x v := by
  have hu : (∑ v, A.upperWeight x v) = ∑ j, if j ∈ A.middle then 0 else x j := by
    simp only [upperWeight]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ A.middle
    · simp [hj]
    · simp [hj, Finset.sum_ite_eq', Finset.mem_univ]
  rw [show (∑ v, A.baseWeight x v) = (∑ v, A.lowerWeight x v) + ∑ v, A.upperWeight x v by
    exact Finset.sum_add_distrib]
  rw [hu, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ A.middle <;> simp [lowerWeight, hv]

private theorem chartWeights {i : ι} {s : Finset (Fin n)} (hs : A.prismFace i s)
    (x : simplexSet s) :
    A.baseWeight x.val ∈ simplexSet (A.core i) ∧ A.height x.val ∈ unitInterval ∧
      PrismSplit (A.baseWeight x.val) (A.height x.val) (A.upperWeight x.val) := by
  have hx := (simplexSet_mem _ _).mp x.property
  have hx' : ∀ j ∉ A.core i ∪ A.upper i, x.val j = 0 :=
    fun j hj => hx.2.2 j (fun h => hj (hs.1 h))
  have hl (v : Fin n) : 0 ≤ A.lowerWeight x.val v := by
    unfold lowerWeight
    split
    · exact hx.1 v
    · exact le_rfl
  have hu (v : Fin n) : 0 ≤ A.upperWeight x.val v := by
    rw [A.upperWeight_apply hx']
    split
    · exact hx.1 _
    · exact le_rfl
  have hb : A.baseWeight x.val ∈ simplexSet (A.core i) := by
    apply (simplexSet_mem _ _).mpr
    exact ⟨fun v => add_nonneg (hl v) (hu v),
      (A.sum_baseWeight x.val).trans hx.2.1, fun v hv => by
        simp [baseWeight, A.lowerWeight_zero hx' hv, A.upperWeight_apply hx', hv]⟩
  have ht : A.height x.val ∈ unitInterval := by
    refine ⟨Finset.sum_nonneg (fun v _ => hu v), ?_⟩
    have h : (∑ v, A.upperWeight x.val v) ≤ ∑ v, A.baseWeight x.val v :=
      Finset.sum_le_sum (fun v _ => le_add_of_nonneg_left (hl v))
    rw [A.sum_baseWeight x.val, hx.2.1] at h
    exact h
  refine ⟨hb, ht, ?_⟩
  refine ⟨fun v => ⟨hu v, le_add_of_nonneg_left (hl v)⟩, rfl, ?_⟩
  intro v w hv hw
  change A.upperWeight x.val w < A.lowerWeight x.val w + A.upperWeight x.val w at hw
  have hwl : 0 < A.lowerWeight x.val w := by linarith
  have hwc : w ∈ A.core i := by
    by_contra hn
    rw [A.lowerWeight_zero hx' hn] at hwl
    exact (lt_irrefl _) hwl
  have hvc : v ∈ A.core i := by
    by_contra hn
    rw [A.upperWeight_apply hx', if_neg hn] at hv
    exact (lt_irrefl _) hv
  rw [A.upperWeight_apply hx', if_pos hvc] at hv
  have hwe : A.lowerWeight x.val w = x.val w := if_pos (A.base_middle i hwc)
  have hws : w ∈ s := by by_contra hn; rw [hwe, hx.2.2 w hn] at hwl; exact (lt_irrefl _) hwl
  have hvs : A.endpoint i v ∈ s := by
    by_contra hn
    rw [hx.2.2 _ hn] at hv
    exact (lt_irrefl _) hv
  have h := hs.2 _ hvs (Finset.mem_image_of_mem _ hvc) _ hws hwc
  simpa only [A.project_endpoint i v hvc] using h

private def chartParameter {i : ι} {s : Finset (Fin n)}
    (hs : A.prismFace i s) (x : simplexSet s) : simplexSet (A.core i) × unitInterval :=
  let h := A.chartWeights hs x
  (⟨A.baseWeight x.val, h.1⟩, ⟨A.height x.val, h.2.1⟩)

private theorem chartParameter_continuous {i : ι} {s : Finset (Fin n)}
    (hs : A.prismFace i s) : Continuous (A.chartParameter hs) := by
  have h (v : Fin n) : Continuous fun x : simplexSet s => x.val v :=
    (continuous_apply v).comp continuous_subtype_val
  have hu (v : Fin n) : Continuous fun x : simplexSet s => A.upperWeight x.val v := by
    unfold upperWeight
    apply continuous_finset_sum
    intro j _
    by_cases hj : j ∉ A.middle ∧ A.project j = v
    · simpa only [if_pos hj] using h j
    · simpa only [if_neg hj] using (continuous_const : Continuous (fun _ : simplexSet s => (0 : ℝ)))
  have hl (v : Fin n) : Continuous fun x : simplexSet s => A.lowerWeight x.val v := by
    by_cases hv : v ∈ A.middle
    · simpa only [lowerWeight, if_pos hv] using h v
    · simpa only [lowerWeight, if_neg hv] using (continuous_const : Continuous (fun _ : simplexSet s => (0 : ℝ)))
  have hb : Continuous fun x : simplexSet s => A.baseWeight x.val :=
    continuous_pi (fun v => (hl v).add (hu v))
  have ht : Continuous fun x : simplexSet s => A.height x.val :=
    continuous_finset_sum _ (fun v _ => hu v)
  exact (hb.subtype_mk _).prodMk (ht.subtype_mk _)

private theorem splitPoint (i : ι) (b : simplexSet (A.core i)) (t : unitInterval) :
    ∃ (s : Finset (Fin n)) (hs : A.prismFace i s) (x : simplexSet s),
      A.chartParameter hs x = (b, t) := by
  have hb := (simplexSet_mem _ _).mp b.property
  obtain ⟨u, hu⟩ := prismSplit_exists b.val t.val hb.1 t.property.1 (hb.2.1.symm ▸ t.property.2)
  have huz (v : Fin n) (hv : v ∉ A.core i) : u v = 0 :=
    le_antisymm ((hu.1 v).2.trans_eq (hb.2.2 v hv)) (hu.1 v).1
  let x (v : Fin n) :=
    if v ∈ A.middle then b.val v - u v
    else if v ∈ A.upper i then u (A.project v) else 0
  have hx (v : Fin n) : 0 ≤ x v := by
    dsimp [x]
    split
    · exact sub_nonneg.mpr (hu.1 v).2
    · split
      · exact (hu.1 _).1
      · exact le_rfl
  have hxz (v : Fin n) (hv : v ∉ A.core i ∪ A.upper i) : x v = 0 := by
    rw [Finset.mem_union, not_or] at hv
    by_cases hm : v ∈ A.middle
    · simp [x, hm, hb.2.2 v hv.1, huz v hv.1]
    · simp [x, hm, hv.2]
  have hxu (v : Fin n) : A.upperWeight x v = u v := by
    rw [A.upperWeight_apply hxz]
    by_cases hv : v ∈ A.core i
    · have hmem : A.endpoint i v ∈ A.upper i := Finset.mem_image_of_mem _ hv
      simp [x, hv, A.endpoint_outer i v hv, A.project_endpoint i v hv, hmem]
    · simp [hv, huz v hv]
  have hxb (v : Fin n) : A.baseWeight x v = b.val v := by
    change A.lowerWeight x v + A.upperWeight x v = b.val v
    rw [hxu, lowerWeight]
    by_cases hv : v ∈ A.middle
    · simp [x, hv]
    · have hvc : v ∉ A.core i := fun h => hv (A.base_middle i h)
      simp [hv, huz v hvc, hb.2.2 v hvc]
  have hsx : (∑ v, x v) = 1 := by
    rw [← A.sum_baseWeight, Finset.sum_congr rfl (fun v _ => hxb v), hb.2.1]
  let s := Finset.univ.filter (fun v => 0 < x v)
  have hmem (v : Fin n) : v ∈ s ↔ 0 < x v := by simp [s]
  have hface : A.prismFace i s := by
    refine ⟨?_, ?_⟩
    · intro v hv
      by_contra hn
      exact (ne_of_gt ((hmem v).mp hv)) (hxz v hn)
    · intro v hv hvo w hw hwb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hvo
      have hae : A.endpoint i a ∈ A.upper i := Finset.mem_image_of_mem _ ha
      have h₁ := (hmem _).mp hv
      have h₂ := (hmem _).mp hw
      simp only [x, if_neg (A.endpoint_outer i a ha),
        if_pos hae, A.project_endpoint i a ha] at h₁
      simp only [x, if_pos (A.base_middle i hwb), sub_pos] at h₂
      simpa only [A.project_endpoint i a ha] using hu.2.2 a w h₁ h₂
  let z : simplexSet s := ⟨x, (simplexSet_mem _ _).mpr
    ⟨hx, hsx, fun v hv => le_antisymm (le_of_not_gt (fun h => hv ((hmem v).mpr h))) (hx v)⟩⟩
  refine ⟨s, hface, z, Prod.ext (Subtype.ext (funext hxb)) (Subtype.ext ?_)⟩
  change (∑ v, A.upperWeight x v) = t.val
  rw [Finset.sum_congr rfl (fun v _ => hxu v), hu.2.1]

private theorem endpoint_eq_of_positive {i j : ι} {x : Fin n → ℝ}
    (hxi : ∀ v ∉ A.core i ∪ A.upper i, x v = 0)
    (hxj : ∀ v ∉ A.core j ∪ A.upper j, x v = 0)
    {v : Fin n} (hv : 0 < A.upperWeight x v) :
    A.endpoint i v = A.endpoint j v := by
  rw [A.upperWeight_apply hxi] at hv
  split at hv
  · rename_i hi
    have hmem : A.endpoint i v ∈ A.upper j := by
      have hm : A.endpoint i v ∈ A.core j ∪ A.upper j := by
        by_contra hn
        exact (ne_of_gt hv) (hxj _ hn)
      exact (Finset.mem_union.mp hm).resolve_left
        (fun hm => A.endpoint_outer i v hi (A.base_middle j hm))
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hmem
    have hwv : w = v := by rw [← A.project_endpoint j w hw, he, A.project_endpoint i v hi]
    simpa [hwv] using he.symm
  · exact False.elim ((lt_irrefl _) hv)

private theorem weights_eq {i j : ι} {x y : Fin n → ℝ}
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v)
    (hxi : ∀ v ∉ A.core i ∪ A.upper i, x v = 0)
    (hyj : ∀ v ∉ A.core j ∪ A.upper j, y v = 0)
    (hb : A.baseWeight x = A.baseWeight y) (hu : A.upperWeight x = A.upperWeight y)
    (he : ∀ v, 0 < A.upperWeight x v → A.endpoint i v = A.endpoint j v) :
    x = y := by
  have transfer {i j : ι} {x y : Fin n → ℝ}
      (hvx : ∀ v ∉ A.core i ∪ A.upper i, x v = 0)
      (hvy : ∀ v ∉ A.core j ∪ A.upper j, y v = 0)
      (hu : A.upperWeight x = A.upperWeight y)
      (he : ∀ v, 0 < A.upperWeight x v → A.endpoint i v = A.endpoint j v)
      (v : Fin n) (hvo : v ∉ A.middle) (hv : 0 < x v) : x v = y v := by
    have hm : v ∈ A.core i ∪ A.upper i := by
      by_contra hn
      exact (ne_of_gt hv) (hvx _ hn)
    have hvi := (Finset.mem_union.mp hm).resolve_left (fun h => hvo (A.base_middle i h))
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvi
    have hux : A.upperWeight x w = x (A.endpoint i w) := by
      rw [A.upperWeight_apply hvx, if_pos hw]
    have hup : 0 < A.upperWeight x w := hux.symm ▸ hv
    have huy : A.upperWeight y w = y (A.endpoint j w) := by
      rw [A.upperWeight_apply hvy]
      split
      · rfl
      · rename_i hn
        have hh := congrFun hu w
        rw [A.upperWeight_apply hvy, if_neg hn] at hh
        exact False.elim ((ne_of_gt hup) hh)
    have hh : x (A.endpoint i w) = y (A.endpoint j w) :=
      hux.symm.trans ((congrFun hu w).trans huy)
    simpa only [he w hup] using hh
  funext v
  by_cases hm : v ∈ A.middle
  · have h := congrFun hb v
    have hh := congrFun hu v
    simp only [baseWeight, lowerWeight, if_pos hm] at h
    linarith
  · by_cases hv : 0 < x v
    · exact transfer hxi hyj hu he v hm hv
    · by_cases hv' : 0 < y v
      · exact (transfer hyj hxi hu.symm (fun w hw => (he w (hu.symm ▸ hw)).symm) v hm hv').symm
      · exact (le_antisymm (le_of_not_gt hv) (hx v)).trans
          (le_antisymm (le_of_not_gt hv') (hy v)).symm


private theorem chart_eq_iff {i j : ι} {s t : Finset (Fin n)}
    (hs : A.prismFace i s) (ht : A.prismFace j t) (x : simplexSet s) (y : simplexSet t) :
    A.chart i (A.chartParameter hs x) = A.chart j (A.chartParameter ht y) ↔ x.val = y.val := by
  have hx := (simplexSet_mem _ _).mp x.property
  have hy := (simplexSet_mem _ _).mp y.property
  have hxi : ∀ v ∉ A.core i ∪ A.upper i, x.val v = 0 :=
    fun v hv => hx.2.2 v (fun h => hv (hs.1 h))
  have hyj : ∀ v ∉ A.core j ∪ A.upper j, y.val v = 0 :=
    fun v hv => hy.2.2 v (fun h => hv (ht.1 h))
  have hxs := (A.chartWeights hs x).2.2
  have hys := (A.chartWeights ht y).2.2
  rw [A.chart_overlap i j (A.chartParameter hs x) (A.chartParameter ht y)]
  constructor
  · rintro ⟨hb, hd, he⟩
    change A.baseWeight x.val = A.baseWeight y.val at hb
    have hd' := congrArg Subtype.val hd
    change A.height x.val = A.height y.val at hd'
    have hu : A.upperWeight x.val = A.upperWeight y.val :=
      prismSplit_unique hxs (hb.symm ▸ hd'.symm ▸ hys)
    apply A.weights_eq hx.1 hy.1 hxi hyj hb hu
    intro v hv
    rcases he with hzero | he
    · have hh := congrArg Subtype.val hzero
      change A.height x.val = 0 at hh
      have hp : 0 < A.height x.val :=
        Finset.sum_pos' (fun w _ => (hxs.1 w).1) ⟨v, Finset.mem_univ _, hv⟩
      exact False.elim ((ne_of_gt hp) hh)
    · exact he v (hv.trans_le (hxs.1 v).2)
  · intro hxy
    refine ⟨congrArg A.baseWeight hxy, Subtype.ext (congrArg A.height hxy), ?_⟩
    by_cases hzero : A.height x.val = 0
    · exact Or.inl (Subtype.ext hzero)
    · right
      have hupper : ∃ v, 0 < A.upperWeight x.val v := by
        by_contra! hn
        apply hzero
        exact Finset.sum_eq_zero (fun v _ => le_antisymm (hn v) (hxs.1 v).1)
      obtain ⟨w, hw⟩ := hupper
      have hxm (v : Fin n) (hv : 0 < A.baseWeight x.val v) : v ∈ A.core i ∩ A.core j := by
        refine Finset.mem_inter.mpr ⟨?_, ?_⟩
        · by_contra hn
          have hh := (simplexSet_mem _ _).mp (A.chartWeights hs x).1
          exact (ne_of_gt hv) (hh.2.2 v hn)
        · by_contra hn
          have hh := (simplexSet_mem _ _).mp (A.chartWeights ht y).1
          exact (ne_of_gt hv) (hxy.symm ▸ hh.2.2 v hn)
      exact fun v hv => A.endpoint_overlap i j
        ⟨w, hxm w (hw.trans_le (hxs.1 w).2), A.endpoint_eq_of_positive hxi (hxy.symm ▸ hyj) hw⟩
        v (hxm v hv)

private theorem assemble [T2Space X] :
    ∃ e : Realization A.complex ≃ₜ X,
      ∀ i s (hs : A.prismFace i s) (x : simplexSet s),
        e (assemblePoint (K := A.complex) ⟨⟨s, A.mem_complex.mpr ⟨i, hs⟩⟩, x⟩) =
          A.chart i (A.chartParameter hs x) := by
  classical
  letI := simplexPieces_compact A.complex
  let witness (s : {s // s ∈ A.complex.faces}) := (A.mem_complex.mp s.property).choose
  have witness_spec (s : {s // s ∈ A.complex.faces}) : A.prismFace (witness s) s.val :=
    (A.mem_complex.mp s.property).choose_spec
  let g (x : SimplexPieces A.complex) :=
    A.chart (witness x.1) (A.chartParameter (witness_spec x.1) x.2)
  have hc : Continuous g := by
    apply continuous_sigma
    intro s
    exact (A.chart (witness s)).continuous.comp (A.chartParameter_continuous (witness_spec s))
  have hs : Function.Surjective g := by
    intro x
    obtain ⟨i, ⟨b, t⟩, he⟩ := A.chart_cover x
    obtain ⟨s, hh, z, hz⟩ := A.splitPoint i b t
    let s' : {s // s ∈ A.complex.faces} := ⟨s, A.mem_complex.mpr ⟨i, hh⟩⟩
    refine ⟨⟨s', z⟩, ?_⟩
    have h := (A.chart_eq_iff (witness_spec s') hh z z).mpr rfl
    exact h.trans ((congrArg (A.chart i) hz).trans he)
  have hf := hc.isClosedMap.isQuotientMap hc hs
  obtain ⟨e, he⟩ := glueSimplexPieces A.complex g hf (by
    intro a b
    rw [show g a = g b ↔ a.2.val = b.2.val from
      A.chart_eq_iff (witness_spec a.1) (witness_spec b.1) a.2 b.2]
    constructor
    · intro h
      apply Subtype.ext
      exact h
    · intro h
      exact congrArg (fun x : Realization A.complex => x.val) h)
  refine ⟨e, ?_⟩
  intro i s hs x
  let s' : {s // s ∈ A.complex.faces} := ⟨s, A.mem_complex.mpr ⟨i, hs⟩⟩
  exact (he ⟨s', x⟩).trans ((A.chart_eq_iff (witness_spec s') hs x x).mpr rfl)

end HalfPrismAtlas


private theorem intervalBundle_t2 {X : Type*} [TopologicalSpace X]
    (p : C(X, KleinBottle)) (hp : IsIntervalBundle p) : T2Space X := by
  letI := t2KleinBottle
  constructor
  intro x y hxy
  by_cases h : p x = p y
  · obtain ⟨U, hU, hxU, e, _⟩ := hp (p x)
    have hU' : IsOpen (p ⁻¹' U) := hU.preimage p.continuous
    have hyU : p y ∈ U := h ▸ hxU
    let a : p ⁻¹' U := ⟨x, hxU⟩
    let b : p ⁻¹' U := ⟨y, hyU⟩
    letI : T2Space (p ⁻¹' U) := e.symm.t2Space
    have hab : a ≠ b := fun he => hxy (congrArg Subtype.val he)
    obtain ⟨s, t, hs, ht, ha, hb, hst⟩ := t2_separation hab
    refine ⟨Subtype.val '' s, Subtype.val '' t,
      hU'.isOpenMap_subtype_val _ hs, hU'.isOpenMap_subtype_val _ ht, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, ?_⟩
    exact hst.image (Subtype.val_injective.injOn (s := Set.univ)) (Set.subset_univ _) (Set.subset_univ _)
  · obtain ⟨s, t, hs, ht, hx, hy, hst⟩ := t2_separation h
    exact ⟨p ⁻¹' s, p ⁻¹' t, hs.preimage p.continuous, ht.preimage p.continuous,
      hx, hy, hst.preimage p⟩

namespace HalfPrismAtlas

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {ι : Type*}
variable (A : HalfPrismAtlas X n ι)

private noncomputable abbrev middleComplex : FiniteComplex n := inducedComplex A.complex A.middle

private def corePoint (i : ι) (z : simplexSet (A.core i)) : Realization A.middleComplex := by
  have h := (simplexSet_mem _ _).mp z.property
  refine ⟨z.val, h.1, h.2.1, A.core i, ?_, h.2.2⟩
  apply Finset.mem_filter.mpr
  refine ⟨A.mem_complex.mpr ⟨i, Finset.subset_union_left, ?_⟩, A.base_middle i⟩
  intro v hv hvo
  exact False.elim (A.upper_outer hvo (A.base_middle i hv))

private theorem markedMiddle [T2Space X] {Y : Type*} [TopologicalSpace Y] (p : C(X, Y))
    (b : Y ≃ₜ Realization A.middleComplex)
    (hb : ∀ i (z : simplexSet (A.core i)), p (A.chart i (z, 0)) = b.symm (A.corePoint i z)) :
    ∃ e : Realization A.complex ≃ₜ X,
      ∀ x : Realization A.middleComplex,
        p (e (inclusion (inducedSubset A.complex A.middle) x)) = b.symm x := by
  obtain ⟨e, he⟩ := A.assemble
  refine ⟨e, fun x => ?_⟩
  obtain ⟨s, hs, hx⟩ := x.property.2.2
  have hs' : s ∈ A.complex.faces ∧ s ⊆ A.middle := Finset.mem_filter.mp hs
  obtain ⟨i, hi⟩ := A.mem_complex.mp hs'.1
  let z : simplexSet s := ⟨x.val, (simplexSet_mem _ _).mpr ⟨x.property.1, x.property.2.1, hx⟩⟩
  have hupper : A.upperWeight x.val = 0 := by
    funext v
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i hj
      exact hx j (fun h => hj.1 (hs'.2 h))
    · rfl
  have hbase : A.baseWeight x.val = x.val := by
    funext v
    change A.lowerWeight x.val v + A.upperWeight x.val v = x.val v
    rw [hupper]
    by_cases hv : v ∈ A.middle
    · simp [lowerWeight, hv]
    · have hzero := hx v (fun h => hv (hs'.2 h))
      simp [lowerWeight, hv, hzero]
  have hz0 : (A.chartParameter hi z).2 = 0 := by
    apply Subtype.ext
    change (∑ v, A.upperWeight x.val v) = 0
    rw [hupper]
    simp
  have hcore : A.corePoint i (A.chartParameter hi z).1 = x :=
    Subtype.ext hbase
  have he' := he i s hi z
  change e (inclusion (inducedSubset A.complex A.middle) x) =
    A.chart i (A.chartParameter hi z) at he'
  rw [he']
  have hsplit : A.chartParameter hi z = ((A.chartParameter hi z).1, 0) :=
    Prod.ext rfl hz0
  exact (congrArg (fun a => p (A.chart i a)) hsplit).trans
    ((hb i (A.chartParameter hi z).1).trans (congrArg b.symm hcore))

end HalfPrismAtlas

open Filter

private structure BundleIntervalChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X, Y)) where
  base : Set Y
  isOpen_base : IsOpen base
  trivialization : (p ⁻¹' base) ≃ₜ (base × unitInterval)
  first : ∀ x, ((trivialization x).1 : Y) = p x.val

namespace BundleIntervalChart

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)}
variable (E F : BundleIntervalChart p)

private def lift (b : E.base) (t : unitInterval) : X :=
  (E.trivialization.symm (b, t)).val

private theorem project_lift (b : E.base) (t : unitInterval) : p (E.lift b t) = b.val := by
  simpa [lift] using (E.first (E.trivialization.symm (b, t))).symm

private theorem lifted_mem (b : E.base) (t : unitInterval) (h : b.val ∈ F.base) :
    E.lift b t ∈ p ⁻¹' F.base := by
  change p (E.lift b t) ∈ F.base
  rwa [E.project_lift]

private def coord (x : p ⁻¹' E.base) : unitInterval := (E.trivialization x).2

private theorem coord_lift (b : E.base) (t : unitInterval) :
    E.coord ⟨E.lift b t, E.lifted_mem E b t b.property⟩ = t := by
  unfold coord lift
  rw [show (⟨(E.trivialization.symm (b, t)).val, _⟩ : p ⁻¹' E.base) =
      E.trivialization.symm (b, t) from rfl, E.trivialization.apply_symm_apply]

private theorem lift_coord (x : p ⁻¹' E.base) :
    E.lift ⟨p x.val, x.property⟩ (E.coord x) = x.val := by
  unfold lift coord
  have hb : ((⟨p x.val, x.property⟩ : E.base), (E.trivialization x).2) = E.trivialization x :=
    Prod.ext (Subtype.ext (E.first x).symm) rfl
  rw [hb, E.trivialization.symm_apply_apply]

private def transition (b : Y) (hE : b ∈ E.base) (hF : b ∈ F.base)
    (t : unitInterval) : unitInterval :=
  F.coord ⟨E.lift ⟨b, hE⟩ t, E.lifted_mem F ⟨b, hE⟩ t hF⟩

private theorem lift_transition (b : Y) (hE : b ∈ E.base) (hF : b ∈ F.base)
    (t : unitInterval) :
    F.lift ⟨b, hF⟩ (E.transition F b hE hF t) = E.lift ⟨b, hE⟩ t := by
  let x : p ⁻¹' F.base := ⟨E.lift ⟨b, hE⟩ t, E.lifted_mem F ⟨b, hE⟩ t hF⟩
  have he : (⟨p x.val, x.property⟩ : F.base) = ⟨b, hF⟩ :=
    Subtype.ext (E.project_lift ⟨b, hE⟩ t)
  change F.lift ⟨b, hF⟩ (F.coord x) = x.val
  rw [← he, F.lift_coord]

private theorem transition_continuous {Z : Type*} [TopologicalSpace Z]
    {b : Z → Y} {t : Z → unitInterval} (hb : Continuous b) (ht : Continuous t)
    (hE : ∀ z, b z ∈ E.base) (hF : ∀ z, b z ∈ F.base) :
    Continuous (fun z => E.transition F (b z) (hE z) (hF z) (t z)) := by
  have hlift : Continuous fun z => E.lift ⟨b z, hE z⟩ (t z) :=
    continuous_subtype_val.comp
      (E.trivialization.symm.continuous.comp ((hb.subtype_mk hE).prodMk ht))
  exact continuous_snd.comp (F.trivialization.continuous.comp (hlift.subtype_mk _))

private theorem transition_comp (G : BundleIntervalChart p) (b : Y)
    (hE : b ∈ E.base) (hF : b ∈ F.base) (hG : b ∈ G.base) (t : unitInterval) :
    F.transition G b hF hG (E.transition F b hE hF t) = E.transition G b hE hG t := by
  unfold transition
  apply congrArg G.coord
  apply Subtype.ext
  exact E.lift_transition F b hE hF t

private def transitionHomeomorph (b : Y) (hE : b ∈ E.base) (hF : b ∈ F.base) :
    unitInterval ≃ₜ unitInterval where
  toFun := E.transition F b hE hF
  invFun := F.transition E b hF hE
  left_inv := fun t => (E.transition_comp F E b hE hF hE t).trans (E.coord_lift ⟨b, hE⟩ t)
  right_inv := fun t => (F.transition_comp E F b hF hE hF t).trans (F.coord_lift ⟨b, hF⟩ t)
  continuous_toFun := E.transition_continuous F continuous_const continuous_id (fun _ => hE) (fun _ => hF)
  continuous_invFun := F.transition_continuous E continuous_const continuous_id (fun _ => hF) (fun _ => hE)

end BundleIntervalChart

private theorem intervalHomeomorph_ends (e : unitInterval ≃ₜ unitInterval) :
    (StrictMono e ∧ e 0 = 0 ∧ e 1 = 1) ∨ (StrictAnti e ∧ e 0 = 1 ∧ e 1 = 0) := by
  rcases Continuous.strictMono_of_inj_boundedOrder' e.continuous e.injective with h | h
  · left
    refine ⟨h, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := e.surjective 0
      exact le_antisymm ((h.monotone (show (0 : unitInterval) ≤ t from t.property.1)).trans_eq ht)
        (e 0).property.1
    · obtain ⟨t, ht⟩ := e.surjective 1
      exact le_antisymm (e 1).property.2
        (ht.symm.trans_le (h.monotone (show t ≤ (1 : unitInterval) from t.property.2)))
  · right
    refine ⟨h, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := e.surjective 1
      exact le_antisymm (e 0).property.2
        (ht.symm.trans_le (h.antitone (show (0 : unitInterval) ≤ t from t.property.1)))
    · obtain ⟨t, ht⟩ := e.surjective 0
      exact le_antisymm ((h.antitone (show t ≤ (1 : unitInterval) from t.property.2)).trans_eq ht)
        (e 1).property.1

private theorem alignedInterval_strictMono (e : unitInterval ≃ₜ unitInterval) :
    StrictMono (fun t : unitInterval => |(e t).val - (e 0).val|) := by
  rcases intervalHomeomorph_ends e with ⟨h, h0, _⟩ | ⟨h, h0, _⟩
  · intro a b hab
    have hlt := h hab
    change (e a).val < (e b).val at hlt
    simpa [h0, abs_of_nonneg (e a).property.1, abs_of_nonneg (e b).property.1] using hlt
  · intro a b hab
    have hlt := h hab
    change (e b).val < (e a).val at hlt
    have ha : (e a).val - 1 ≤ 0 := sub_nonpos.mpr (e a).property.2
    have hb : (e b).val - 1 ≤ 0 := sub_nonpos.mpr (e b).property.2
    rw [h0]
    change |(e a).val - 1| < |(e b).val - 1|
    rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith

private theorem alignedInterval_one (e : unitInterval ≃ₜ unitInterval) :
    |(e 1).val - (e 0).val| = 1 := by
  rcases intervalHomeomorph_ends e with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩ <;>
    rw [h0, h1] <;> norm_num


namespace BundleIntervalChart

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)}
variable (E F : BundleIntervalChart p)

private noncomputable def weightedCoordinate (w : Y → ℝ) (z : E.base × unitInterval) : ℝ := by
  classical
  exact if h : z.1.val ∈ F.base then w z.1.val *
    |(E.transition F z.1.val z.1.property h z.2).val -
      (E.transition F z.1.val z.1.property h 0).val| else 0

private theorem weightedCoordinate_continuous {w : Y → ℝ} (hw : Continuous w)
    (hsub : tsupport w ⊆ F.base) : Continuous (E.weightedCoordinate F w) := by
  classical
  let b (z : E.base × unitInterval) := z.1.val
  have hb : Continuous b := continuous_subtype_val.comp continuous_fst
  have ho : IsOpen (b ⁻¹' F.base) := F.isOpen_base.preimage hb
  have hon : ContinuousOn (E.weightedCoordinate F w) (b ⁻¹' F.base) := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hb' : Continuous fun z : b ⁻¹' F.base => b z.val := hb.comp continuous_subtype_val
    have ht' : Continuous fun z : b ⁻¹' F.base => z.val.2 := continuous_snd.comp continuous_subtype_val
    have h₁ := E.transition_continuous F hb' ht' (fun z => z.val.1.property) (fun z => z.property)
    have h₀ := E.transition_continuous F hb'
      (continuous_const : Continuous fun _ : b ⁻¹' F.base => (0 : unitInterval))
      (fun z => z.val.1.property) (fun z => z.property)
    have hc := (hw.comp hb').mul
      (((continuous_subtype_val.comp h₁).sub (continuous_subtype_val.comp h₀)).abs)
    convert hc using 1
    funext z
    exact dif_pos z.property
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : b z ∈ F.base
  · exact ho.continuousOn_iff.mp hon hz
  · have hno : IsOpen (b ⁻¹' (tsupport w)ᶜ) :=
      (isClosed_tsupport w).isOpen_compl.preimage hb
    have hmem : z ∈ b ⁻¹' (tsupport w)ᶜ := fun h => hz (hsub h)
    have heq : E.weightedCoordinate F w =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hno.mem_nhds hmem] with v hv
      have hv' : w (b v) = 0 := image_eq_zero_of_notMem_tsupport hv
      unfold weightedCoordinate
      split
      · simp [b] at hv'
        rw [hv', zero_mul]
      · rfl
    exact continuousAt_const.congr heq.symm

variable {ι : Type*} [Fintype ι]

private noncomputable def straightCoordinate (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (z : E.base × unitInterval) : ℝ :=
  ∑ j, E.weightedCoordinate (C j) (w j) z

private theorem straightCoordinate_continuous (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hw : ∀ j, Continuous (w j)) (hs : ∀ j, tsupport (w j) ⊆ (C j).base) :
    Continuous (E.straightCoordinate C w) := by
  unfold straightCoordinate
  exact continuous_finset_sum _ (fun j _ => E.weightedCoordinate_continuous (C j) (hw j) (hs j))

private theorem straightCoordinate_zero (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (b : E.base) : E.straightCoordinate C w (b, 0) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  unfold weightedCoordinate
  split <;> simp

private theorem straightCoordinate_one (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hs : ∀ j, tsupport (w j) ⊆ (C j).base)
    (h₁ : ∀ b, ∑ j, w j b = 1) (b : E.base) : E.straightCoordinate C w (b, 1) = 1 := by
  rw [← h₁ b.val]
  apply Finset.sum_congr rfl
  intro j _
  unfold weightedCoordinate
  split
  · rename_i h
    have he := alignedInterval_one (E.transitionHomeomorph (C j) b.val b.property h)
    change |(E.transition (C j) b.val b.property h 1).val -
      (E.transition (C j) b.val b.property h 0).val| = 1 at he
    rw [he, mul_one]
  · rename_i hn
    exact (image_eq_zero_of_notMem_tsupport (fun h => hn (hs j h))).symm

private theorem straightCoordinate_strictMono (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hw : ∀ j b, 0 ≤ w j b) (hs : ∀ j, tsupport (w j) ⊆ (C j).base)
    (h₁ : ∀ b, ∑ j, w j b = 1) (b : E.base) :
    StrictMono (fun t : unitInterval => E.straightCoordinate C w (b, t)) := by
  classical
  have hpos : ∃ j, 0 < w j b.val := by
    by_contra! hn
    have hz : ∑ j, w j b.val = 0 := Finset.sum_eq_zero
      (fun j _ => le_antisymm (hn j) (hw j _))
    have := h₁ b.val
    linarith
  obtain ⟨j, hj⟩ := hpos
  have hjb : b.val ∈ (C j).base := by
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport (f := w j) (x := b.val) (fun h => hn (hs j h))
    exact (ne_of_gt hj) hz
  intro a t hat
  have hlt (j : ι) (hb : b.val ∈ (C j).base) :
      |(E.transition (C j) b.val b.property hb a).val - (E.transition (C j) b.val b.property hb 0).val| <
      |(E.transition (C j) b.val b.property hb t).val - (E.transition (C j) b.val b.property hb 0).val| :=
    alignedInterval_strictMono (E.transitionHomeomorph (C j) b.val b.property hb) hat
  apply Finset.sum_lt_sum
  · intro k _
    unfold weightedCoordinate
    by_cases hb : b.val ∈ (C k).base
    · simp only [dif_pos hb]
      exact mul_le_mul_of_nonneg_left (hlt k hb).le (hw k _)
    · simp only [dif_neg hb, le_refl]
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    unfold weightedCoordinate
    simp only [dif_pos hjb]
    exact mul_lt_mul_of_pos_left (hlt j hjb) hj

end BundleIntervalChart


namespace BundleIntervalChart

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)}
variable (E F G : BundleIntervalChart p)
variable {ι : Type*} [Fintype ι]

private theorem straightCoordinate_overlap (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hs : ∀ j, tsupport (w j) ⊆ (C j).base) (h₁ : ∀ b, ∑ j, w j b = 1)
    (b : Y) (hE : b ∈ E.base) (hF : b ∈ F.base) (t : unitInterval) :
    let t' := E.transition F b hE hF t
    (E.transition F b hE hF 0 = 0 ∧
      E.straightCoordinate C w (⟨b, hE⟩, t) = F.straightCoordinate C w (⟨b, hF⟩, t')) ∨
    (E.transition F b hE hF 0 = 1 ∧
      E.straightCoordinate C w (⟨b, hE⟩, t) = 1 - F.straightCoordinate C w (⟨b, hF⟩, t')) := by
  classical
  dsimp
  rcases intervalHomeomorph_ends (E.transitionHomeomorph F b hE hF) with hp | hn
  · have hzero : E.transition F b hE hF 0 = 0 := hp.2.1
    refine Or.inl ⟨hzero, Finset.sum_congr rfl (fun j _ => ?_)⟩
    by_cases hj : b ∈ (C j).base
    · simp only [weightedCoordinate, dif_pos hj]
      have hcomp := E.transition_comp F (C j) b hE hF hj 0
      rw [hzero] at hcomp
      rw [E.transition_comp F (C j) b hE hF hj t, hcomp]
    · simp only [weightedCoordinate, dif_neg hj]
  · have hone : E.transition F b hE hF 0 = 1 := hn.2.1
    refine Or.inr ⟨hone, ?_⟩
    unfold straightCoordinate
    rw [← h₁ b, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : b ∈ (C j).base
    · simp only [weightedCoordinate, dif_pos hj]
      rw [← E.transition_comp F (C j) b hE hF hj t,
        ← E.transition_comp F (C j) b hE hF hj 0, hone]
      let r := F.transition (C j) b hF hj (E.transition F b hE hF t)
      change w j b * |r.val - (F.transition (C j) b hF hj 1).val| =
        w j b - w j b * |r.val - (F.transition (C j) b hF hj 0).val|
      rcases intervalHomeomorph_ends (F.transitionHomeomorph (C j) b hF hj) with hp | hn
      · have h0 : F.transition (C j) b hF hj 0 = 0 := hp.2.1
        have h1 : F.transition (C j) b hF hj 1 = 1 := hp.2.2
        rw [h0, h1]
        change w j b * |r.val - 1| = w j b - w j b * |r.val - 0|
        rw [abs_of_nonpos (sub_nonpos.mpr r.property.2), sub_zero, abs_of_nonneg r.property.1]
        ring
      · have h0 : F.transition (C j) b hF hj 0 = 1 := hn.2.1
        have h1 : F.transition (C j) b hF hj 1 = 0 := hn.2.2
        rw [h0, h1]
        change w j b * |r.val - 0| = w j b - w j b * |r.val - 1|
        rw [sub_zero, abs_of_nonneg r.property.1, abs_of_nonpos (sub_nonpos.mpr r.property.2)]
        ring
    · have hz := image_eq_zero_of_notMem_tsupport (f := w j) (x := b) (fun h => hj (hs j h))
      simp only [weightedCoordinate, dif_neg hj, hz, sub_zero]

private noncomputable def straightInterval
    (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hw : ∀ j b, 0 ≤ w j b) (hs : ∀ j, tsupport (w j) ⊆ (C j).base)
    (h₁ : ∀ b, ∑ j, w j b = 1) (z : E.base × unitInterval) : unitInterval := by
  refine ⟨E.straightCoordinate C w z, ?_⟩
  have hm := (E.straightCoordinate_strictMono C w hw hs h₁ z.1).monotone
  have h₀ := hm (show (0 : unitInterval) ≤ z.2 from z.2.property.1)
  have ht := hm (show z.2 ≤ (1 : unitInterval) from z.2.property.2)
  dsimp only at h₀ ht
  rw [E.straightCoordinate_zero C w] at h₀
  rw [E.straightCoordinate_one C w hs h₁] at ht
  exact ⟨h₀, ht⟩

private theorem isHomeomorph_straightProduct [T2Space Y]
    (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hwc : ∀ j, Continuous (w j)) (hw : ∀ j b, 0 ≤ w j b)
    (hs : ∀ j, tsupport (w j) ⊆ (C j).base) (h₁ : ∀ b, ∑ j, w j b = 1) :
    IsHomeomorph (fun z : E.base × unitInterval => (z.1, E.straightInterval C w hw hs h₁ z)) := by
  let G (z : E.base × unitInterval) := (z.1, E.straightInterval C w hw hs h₁ z)
  have hc : Continuous (E.straightInterval C w hw hs h₁) :=
    (E.straightCoordinate_continuous C w hwc hs).subtype_mk _
  have hG : Continuous G := continuous_fst.prodMk hc
  apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
  refine ⟨hG, ?_, ?_, ?_⟩
  · intro s hs'
    let A : Set ((E.base × unitInterval) × unitInterval) :=
      {z | (z.1.1, z.2) ∈ s} ∩ {z | G (z.1.1, z.2) = z.1}
    have hk : Continuous (fun z : (E.base × unitInterval) × unitInterval => (z.1.1, z.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have hA : IsClosed A := (hs'.preimage hk).inter (isClosed_eq (hG.comp hk) continuous_fst)
    have hclosed := isClosedMap_fst_of_compactSpace A hA
    convert hclosed using 1
    ext z
    constructor
    · rintro ⟨⟨b,t⟩, hb, rfl⟩
      exact ⟨(G (b,t),t), ⟨hb,rfl⟩, rfl⟩
    · rintro ⟨⟨a,t⟩, ⟨ht, ha⟩, rfl⟩
      exact ⟨(a.1,t), ht, ha⟩
  · rintro ⟨b,t⟩ ⟨b',t'⟩ h
    have hb := congrArg Prod.fst h
    change b = b' at hb
    subst b'
    refine Prod.ext rfl ((E.straightCoordinate_strictMono C w hw hs h₁ b).injective ?_)
    exact congrArg (fun z : E.base × unitInterval => z.2.val) h
  · rintro ⟨b,t⟩
    have he : Continuous (fun r : unitInterval => E.straightCoordinate C w (b,r)) :=
      (E.straightCoordinate_continuous C w hwc hs).comp (continuous_const.prodMk continuous_id)
    have hzero : (0 : ℝ) ∈ range (fun r : unitInterval => E.straightCoordinate C w (b,r)) :=
      ⟨0, E.straightCoordinate_zero C w b⟩
    have hone : (1 : ℝ) ∈ range (fun r : unitInterval => E.straightCoordinate C w (b,r)) :=
      ⟨1, E.straightCoordinate_one C w hs h₁ b⟩
    obtain ⟨r, hr⟩ := (isPreconnected_range he).Icc_subset hzero hone t.property
    exact ⟨(b,r), Prod.ext rfl (Subtype.ext hr)⟩

private noncomputable def straightened [T2Space Y]
    (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hwc : ∀ j, Continuous (w j)) (hw : ∀ j b, 0 ≤ w j b)
    (hs : ∀ j, tsupport (w j) ⊆ (C j).base) (h₁ : ∀ b, ∑ j, w j b = 1) :
    BundleIntervalChart p := by
  let h := isHomeomorph_iff_exists_homeomorph.mp (E.isHomeomorph_straightProduct C w hwc hw hs h₁)
  refine ⟨E.base, E.isOpen_base, E.trivialization.trans h.choose, fun x => ?_⟩
  change ((h.choose (E.trivialization x)).1 : Y) = p x.val
  rw [congrFun h.choose_spec]
  exact E.first x

private theorem straightened_apply [T2Space Y]
    (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hwc : ∀ j, Continuous (w j)) (hw : ∀ j b, 0 ≤ w j b)
    (hs : ∀ j, tsupport (w j) ⊆ (C j).base) (h₁ : ∀ b, ∑ j, w j b = 1)
    (x : p ⁻¹' E.base) :
    (E.straightened C w hwc hw hs h₁).trivialization x =
      ((E.trivialization x).1, E.straightInterval C w hw hs h₁ (E.trivialization x)) := by
  exact congrFun (isHomeomorph_iff_exists_homeomorph.mp
    (E.isHomeomorph_straightProduct C w hwc hw hs h₁)).choose_spec (E.trivialization x)

private theorem straightened_coord_lift [T2Space Y]
    (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hwc : ∀ j, Continuous (w j)) (hw : ∀ j b, 0 ≤ w j b)
    (hs : ∀ j, tsupport (w j) ⊆ (C j).base) (h₁ : ∀ b, ∑ j, w j b = 1)
    (b : E.base) (t : unitInterval) :
    ((E.straightened C w hwc hw hs h₁).coord
      ⟨E.lift b t, E.lifted_mem E b t b.property⟩).val =
        E.straightCoordinate C w (b,t) := by
  have hx := E.straightened_apply C w hwc hw hs h₁ (E.trivialization.symm (b,t))
  rw [E.trivialization.apply_symm_apply] at hx
  exact congrArg (fun z : E.base × unitInterval => z.2.val) hx

private def LinearOverlap (E F : BundleIntervalChart p) : Prop :=
  ∀ b (hE : b ∈ E.base) (hF : b ∈ F.base),
    (∀ t, E.transition F b hE hF t = t) ∨
    (∀ t, (E.transition F b hE hF t).val = 1 - t.val)

private theorem straightened_linearOverlap [T2Space Y]
    (C : ι → BundleIntervalChart p) (w : ι → Y → ℝ)
    (hwc : ∀ j, Continuous (w j)) (hw : ∀ j b, 0 ≤ w j b)
    (hs : ∀ j, tsupport (w j) ⊆ (C j).base) (h₁ : ∀ b, ∑ j, w j b = 1) :
    (E.straightened C w hwc hw hs h₁).LinearOverlap (F.straightened C w hwc hw hs h₁) := by
  let E' := E.straightened C w hwc hw hs h₁
  let F' := F.straightened C w hwc hw hs h₁
  intro b hE hF
  change b ∈ E.base at hE
  change b ∈ F.base at hF
  have hcoord (t : unitInterval) :
      let z := E'.lift ⟨b, hE⟩ t
      let v := E.coord ⟨z, E'.lifted_mem E ⟨b, hE⟩ t hE⟩
      E.straightCoordinate C w (⟨b, hE⟩, v) = t.val ∧
      F.straightCoordinate C w (⟨b, hF⟩, E.transition F b hE hF v) =
        (E'.transition F' b hE hF t).val := by
    dsimp only
    let z := E'.lift ⟨b, hE⟩ t
    let x : p ⁻¹' E.base := ⟨z, E'.lifted_mem E ⟨b, hE⟩ t hE⟩
    let v := E.coord x
    have he : E.lift ⟨b,hE⟩ v = z := by
      have hb : (⟨p x.val, x.property⟩ : E.base) = ⟨b,hE⟩ :=
        Subtype.ext (E'.project_lift ⟨b,hE⟩ t)
      rw [← hb, E.lift_coord]
    constructor
    · rw [← E.straightened_coord_lift C w hwc hw hs h₁]
      have hx : (⟨E.lift ⟨b,hE⟩ v, E.lifted_mem E ⟨b,hE⟩ v hE⟩ : p ⁻¹' E'.base) =
          ⟨z, E'.lifted_mem E' ⟨b,hE⟩ t hE⟩ := Subtype.ext he
      rw [hx, E'.coord_lift]
    · rw [← F.straightened_coord_lift C w hwc hw hs h₁]
      apply congrArg (fun z => (F'.coord z).val)
      apply Subtype.ext
      exact (E.lift_transition F b hE hF v).trans he
  have hEnds := intervalHomeomorph_ends (E.transitionHomeomorph F b hE hF)
  have h01 : (0 : unitInterval) ≠ 1 := by
    intro h
    have h' := congrArg Subtype.val h
    norm_num at h'
  rcases hEnds with ⟨_, h0, _⟩ | ⟨_, h1, _⟩
  · left
    intro t
    obtain ⟨ht, hv⟩ := hcoord t
    let v := E.coord ⟨E'.lift ⟨b,hE⟩ t, E'.lifted_mem E ⟨b,hE⟩ t hE⟩
    rcases E.straightCoordinate_overlap F C w hs h₁ b hE hF v with ⟨_, he⟩ | ⟨hf, _⟩
    · exact Subtype.ext (hv.symm.trans (he.symm.trans ht))
    · exact (h01 (h0.symm.trans hf)).elim
  · right
    intro t
    obtain ⟨ht, hv⟩ := hcoord t
    let v := E.coord ⟨E'.lift ⟨b,hE⟩ t, E'.lifted_mem E ⟨b,hE⟩ t hE⟩
    rcases E.straightCoordinate_overlap F C w hs h₁ b hE hF v with ⟨hf, _⟩ | ⟨_, he⟩
    · exact (h01 (hf.symm.trans h1)).elim
    · rw [← hv, ← ht, he]
      ring

end BundleIntervalChart

namespace BundleIntervalChart

private theorem linearOverlap_constant {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [PreconnectedSpace Z]
    {p : C(X, Y)} {E F : BundleIntervalChart p} (hlinear : E.LinearOverlap F)
    {b : Z → Y} (hb : Continuous b) (hE : ∀ z, b z ∈ E.base) (hF : ∀ z, b z ∈ F.base) :
    (∀ z t, E.transition F (b z) (hE z) (hF z) t = t) ∨
    (∀ z t, (E.transition F (b z) (hE z) (hF z) t).val = 1 - t.val) := by
  let d (z : Z) : ℝ := (E.transition F (b z) (hE z) (hF z) 0).val
  have hd : Continuous d := continuous_subtype_val.comp
    (E.transition_continuous F hb continuous_const hE hF)
  have hcases (z : Z) : d z = 0 ∨ d z = 1 := by
    rcases hlinear (b z) (hE z) (hF z) with h | h
    · exact Or.inl (congrArg Subtype.val (h 0))
    · exact Or.inr (by simpa [d] using h 0)
  by_cases hz : (0 : ℝ) ∈ range d
  · left
    intro z t
    rcases hlinear (b z) (hE z) (hF z) with h | h
    · exact h t
    · have h1 : (1 : ℝ) ∈ range d := ⟨z, by simpa [d] using h 0⟩
      obtain ⟨v, hv⟩ := (isPreconnected_range hd).Icc_subset hz h1
        (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      rcases hcases v with hv0 | hv1 <;> linarith
  · right
    intro z t
    rcases hlinear (b z) (hE z) (hF z) with h | h
    · exact (hz ⟨z, congrArg Subtype.val (h 0)⟩).elim
    · exact h t

end BundleIntervalChart

private theorem linearBundleAtlas {X : Type*} [TopologicalSpace X]
    (p : C(X, KleinBottle)) (hp : IsIntervalBundle p) :
    ∃ C : KleinBottle → BundleIntervalChart p,
      (∀ b, b ∈ (C b).base) ∧ ∀ a b, (C a).LinearOverlap (C b) := by
  classical
  letI := compactKleinBottle
  letI := t2KleinBottle
  choose U hU hmem e he using hp
  let C (b : KleinBottle) : BundleIntervalChart p := ⟨U b, hU b, e b, he b⟩
  have hcover : (univ : Set KleinBottle) ⊆ ⋃ b, U b := by
    intro b _
    exact mem_iUnion.mpr ⟨b, hmem b⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let J := {b // b ∈ s}
  let D (j : J) := C j.val
  have hDcover : (univ : Set KleinBottle) ⊆ ⋃ j, (D j).base := by
    intro b hb
    obtain ⟨a, ha⟩ := mem_iUnion.mp (hs hb)
    obtain ⟨has, hab⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨⟨a,has⟩, hab⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun j => (D j).base) (fun j => (D j).isOpen_base) hDcover
  let w (j : J) (b : KleinBottle) := ρ j b
  have h₁ (b : KleinBottle) : ∑ j, w j b = 1 := by
    simpa only [w, finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ b)
  refine ⟨fun b => (C b).straightened D w (fun j => (ρ j).continuous) ρ.nonneg hρ h₁, hmem, ?_⟩
  intro a b
  exact (C a).straightened_linearOverlap (C b) D w _ _ hρ h₁

private theorem linearCharts_lebesgue {X : Type*} [TopologicalSpace X]
    {p : C(X, KleinBottle)} (C : KleinBottle → BundleIntervalChart p)
    (hcover : ∀ b, b ∈ (C b).base) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Square, ∃ b, squareQuot '' Metric.ball z δ ⊆ (C b).base := by
  have hU : (univ : Set Square) ⊆ ⋃ b, squareQuot ⁻¹' (C b).base := by
    intro z _
    exact mem_iUnion.mpr ⟨squareQuot z, hcover (squareQuot z)⟩
  obtain ⟨δ, hd, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun b => (C b).isOpen_base.preimage squareQuot_isQuotientMap.continuous) hU
  refine ⟨δ, hd, fun z => ?_⟩
  obtain ⟨b, hb⟩ := hδ z (mem_univ _)
  exact ⟨b, image_subset_iff.mpr hb⟩

private def prismMiddle {n : ℕ} (v : Fin n) : Fin (n * 3) :=
  ⟨3 * v.val, by omega⟩

private def prismIndex {n : ℕ} (v : Fin (n * 3)) : Fin n :=
  ⟨v.val / 3, by omega⟩

private def prismOuter {n : ℕ} (v : Fin (n * 3)) (s : Bool) : Fin (n * 3) :=
  ⟨3 * (prismIndex v).val + (if s then 1 else 2), by
    have h := (prismIndex v).isLt
    split <;> omega⟩

private theorem prismIndex_middle {n : ℕ} (v : Fin n) : prismIndex (prismMiddle v) = v := by
  apply Fin.ext
  dsimp [prismIndex, prismMiddle]
  omega

private theorem prismOuter_index {n : ℕ} (v : Fin (n * 3)) (s : Bool) :
    prismIndex (prismOuter v s) = prismIndex v := by
  apply Fin.ext
  change (3 * (prismIndex v).val + (if s then 1 else 2)) / 3 = (prismIndex v).val
  split <;> omega

private theorem prismOuter_eq {n : ℕ} (v : Fin (n * 3)) (s t : Bool) :
    prismOuter v s = prismOuter v t ↔ s = t := by
  cases s <;> cases t <;> simp [prismOuter, Fin.ext_iff]

private def vertexWeight {n : ℕ} (v w : Fin n) : ℝ := if w = v then 1 else 0

private def vertexPoint {n : ℕ} {s : Finset (Fin n)} {v : Fin n} (hv : v ∈ s) :
    simplexSet s := by
  refine ⟨vertexWeight v, (simplexSet_mem _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro w
    unfold vertexWeight
    split <;> norm_num
  · simp [vertexWeight]
  · intro w hw
    have h : w ≠ v := fun he => hw (he.symm ▸ hv)
    simp [vertexWeight, h]

private def restrictSimplex {n : ℕ} {s t : Finset (Fin n)} (h : s ⊆ t)
    (z : simplexSet s) : simplexSet t :=
  ⟨z.val, by
    obtain ⟨hn, hs, hz⟩ := (simplexSet_mem _ _).mp z.property
    exact (simplexSet_mem _ _).mpr ⟨hn, hs, fun v hv => hz v (fun hv' => hv (h hv'))⟩⟩

private theorem simplexPreconnected {n : ℕ} (s : Finset (Fin n)) :
    PreconnectedSpace (simplexSet s) := by
  rw [← isPreconnected_iff_preconnectedSpace]
  apply Convex.isPreconnected
  apply (convex_stdSimplex ℝ (Fin n)).inter
  apply convex_iInter
  intro i
  apply convex_iInter
  intro _
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  change x i = 0 at hx
  change y i = 0 at hy
  change a * x i + b * y i = 0
  simp [hx, hy]

private noncomputable def halfParam (s : Bool) (t : unitInterval) : unitInterval :=
  ⟨(1 + (if s then 1 else -1) * t.val) / 2, by
    obtain ⟨ht, ht'⟩ := t.property
    cases s <;> constructor <;> simp <;> linarith⟩

private theorem halfParam_continuous (s : Bool) : Continuous (halfParam s) := by
  apply Continuous.subtype_mk
  exact (continuous_const.add (continuous_subtype_val.const_mul _)).div_const _

private theorem halfParam_surj (t : unitInterval) :
    ∃ s u, halfParam s u = t := by
  obtain ⟨hl, hr⟩ := t.property
  by_cases h : t.val ≤ 1 / 2
  · refine ⟨false, ⟨1 - 2 * t.val, ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
    change (1 + (-1) * (1 - 2 * t.val)) / 2 = t.val
    ring
  · refine ⟨true, ⟨2 * t.val - 1, ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
    change (1 + 1 * (2 * t.val - 1)) / 2 = t.val
    ring

private theorem halfParam_eq (s r f : Bool) (t u : unitInterval) :
    (if f then 1 - (halfParam s t).val else (halfParam s t).val) = (halfParam r u).val ↔
      t = u ∧ (t = 0 ∨
        (if f then 1 - (halfParam s 1).val else (halfParam s 1).val) = (halfParam r 1).val) := by
  let L (s : Bool) (x : ℝ) := (1 + (if s then 1 else -1) * x) / 2
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (if f then 1 - L s x else L s x) = L r y ↔
        x = y ∧ (x = 0 ∨ (if f then 1 - L s 1 else L s 1) = L r 1) := by
    cases s <;> cases r <;> cases f <;> norm_num [L] <;> constructor <;> intro h
    all_goals first
      | exact h
      | linarith
      | (constructor <;> linarith)
      | (obtain ⟨h, h'⟩ := h; linarith)
  exact (h t.val u.val t.property.1 u.property.1).trans (by
    simp only [Subtype.ext_iff]
    rfl)

private structure PrismBase (n k : ℕ) (U : KleinBottle → Set KleinBottle) where
  face : Fin k → Finset (Fin (n * 3))
  face_middle : ∀ i v, v ∈ face i → prismMiddle (prismIndex v) = v
  param : ∀ i, C(simplexSet (face i), KleinBottle)
  cover : ∀ b, ∃ i z, param i z = b
  overlap : ∀ i j (x : simplexSet (face i)) (y : simplexSet (face j)),
    param i x = param j y ↔ x.val = y.val
  domain : Fin k → KleinBottle
  in_domain : ∀ i z, param i z ∈ U (domain i)

private theorem chartLift_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (E F : BundleIntervalChart p) (b : Y) (hE : b ∈ E.base) (hF : b ∈ F.base)
    (t u : unitInterval) :
    E.lift ⟨b, hE⟩ t = F.lift ⟨b, hF⟩ u ↔
      E.transition F b hE hF t = u := by
  rw [← E.lift_transition F b hE hF t]
  constructor
  · intro h
    have he : F.trivialization.symm (⟨b, hF⟩, E.transition F b hE hF t) =
        F.trivialization.symm (⟨b, hF⟩, u) := Subtype.ext h
    exact congrArg Prod.snd (F.trivialization.symm.injective he)
  · intro h
    rw [h]

namespace PrismBase

variable {X : Type*} [TopologicalSpace X] {p : C(X, KleinBottle)}
variable {n k : ℕ} {C : KleinBottle → BundleIntervalChart p}
variable (B : PrismBase n k (fun b => (C b).base))
variable (hc : ∀ b, b ∈ (C b).base)
variable (hl : ∀ a b, (C a).LinearOverlap (C b))

private abbrev coordChart (i : Fin k) := C (B.domain i)

private def lift (i : Fin k) (z : simplexSet (B.face i)) (t : unitInterval) : X :=
  (B.coordChart i).lift ⟨B.param i z, B.in_domain i z⟩ t

private theorem project_lift (i : Fin k) (z : simplexSet (B.face i)) (t : unitInterval) :
    p (B.lift i z t) = B.param i z :=
  (B.coordChart i).project_lift _ _

private noncomputable def sidePoint (i : Fin k) (s : Bool) (z : simplexSet (B.face i)) (t : unitInterval) : X :=
  B.lift i z (halfParam s t)

private theorem sidePoint_continuous (i : Fin k) (s : Bool) :
    Continuous (fun z : simplexSet (B.face i) × unitInterval => B.sidePoint i s z.1 z.2) :=
  continuous_subtype_val.comp ((B.coordChart i).trivialization.symm.continuous.comp
    (((B.param i).continuous.subtype_mk (B.in_domain i)).comp continuous_fst |>.prodMk
      ((halfParam_continuous s).comp continuous_snd)))

private theorem sidePoint_eq_of_base (hl : ∀ a b, (C a).LinearOverlap (C b))
    (i j : Fin k) (s r : Bool)
    (x : simplexSet (B.face i)) (y : simplexSet (B.face j)) (t u : unitInterval)
    (h : B.param i x = B.param j y) :
    B.sidePoint i s x t = B.sidePoint j r y u ↔ t = u ∧
      (t = 0 ∨ B.sidePoint i s x 1 = B.sidePoint j r y 1) := by
  have hh (a b : unitInterval) : B.lift i x a = B.lift j y b ↔
      (B.coordChart i).transition (B.coordChart j) (B.param i x)
        (B.in_domain i x) (h.symm ▸ B.in_domain j y) a = b := by
    have he : (⟨B.param j y, B.in_domain j y⟩ : (B.coordChart j).base) =
        ⟨B.param i x, h.symm ▸ B.in_domain j y⟩ := Subtype.ext h.symm
    unfold lift
    rw [he]
    exact chartLift_eq _ _ _ _ _ _ _
  simp only [sidePoint, hh]
  rcases hl (B.domain i) (B.domain j) (B.param i x) (B.in_domain i x)
    (h.symm ▸ B.in_domain j y) with ha | ha
  · simp only [ha]
    simpa only [Subtype.ext_iff, Bool.false_eq_true, if_false] using halfParam_eq s r false t u
  · simp only [Subtype.ext_iff, ha]
    simpa only [Subtype.ext_iff, if_true] using halfParam_eq s r true t u

private theorem sideOne_constant (hl : ∀ a b, (C a).LinearOverlap (C b)) (i j : Fin k) (s r : Bool) :
    (∀ (z : simplexSet (B.face i)) (w : simplexSet (B.face j)), z.val = w.val →
      B.sidePoint i s z 1 = B.sidePoint j r w 1) ∨
    (∀ (z : simplexSet (B.face i)) (w : simplexSet (B.face j)), z.val = w.val →
      B.sidePoint i s z 1 ≠ B.sidePoint j r w 1) := by
  let S := B.face i ∩ B.face j
  let a : simplexSet S → simplexSet (B.face i) := restrictSimplex Finset.inter_subset_left
  let b : simplexSet S → simplexSet (B.face j) := restrictSimplex Finset.inter_subset_right
  letI := simplexPreconnected S
  have he (v : simplexSet S) : B.param i (a v) = B.param j (b v) :=
    (B.overlap i j _ _).mpr rfl
  let q := fun v => B.param i (a v)
  have hq : Continuous q := (B.param i).continuous.comp (continuous_subtype_val.subtype_mk _)
  have hi (v : simplexSet S) : q v ∈ (B.coordChart i).base := B.in_domain i (a v)
  have hj (v : simplexSet S) : q v ∈ (B.coordChart j).base := by
    change B.param i (a v) ∈ (B.coordChart j).base
    rw [he v]
    exact B.in_domain j (b v)
  have hbool := BundleIntervalChart.linearOverlap_constant (hl (B.domain i) (B.domain j)) hq hi hj
  let f (z : simplexSet S) := (B.coordChart i).transition (B.coordChart j) (q z) (hi z) (hj z)
  have hc (z : simplexSet (B.face i)) (w : simplexSet (B.face j)) (h : z.val = w.val) :
      ∃ v : simplexSet S, a v = z ∧ b v = w := by
    obtain ⟨hz, hsum, hzs⟩ := (simplexSet_mem _ _).mp z.property
    obtain ⟨_, _, hws⟩ := (simplexSet_mem _ _).mp w.property
    refine ⟨⟨z.val, (simplexSet_mem _ _).mpr ⟨hz, hsum, ?_⟩⟩, rfl, Subtype.ext h⟩
    intro l hls
    by_cases hli : l ∈ B.face i
    · exact (congrFun h l).trans (hws l (fun hlj => hls (Finset.mem_inter.mpr ⟨hli, hlj⟩)))
    · exact hzs l hli
  have hval (v : simplexSet S) :
      B.sidePoint i s (a v) 1 = B.sidePoint j r (b v) 1 ↔
        (f v (halfParam s 1)).val = (halfParam r 1).val := by
    have hh : (⟨B.param j (b v), B.in_domain j (b v)⟩ : (B.coordChart j).base) =
      ⟨q v, hj v⟩ := Subtype.ext (he v).symm
    unfold sidePoint lift
    rw [hh]
    exact (chartLift_eq _ _ _ _ _ _ _).trans Subtype.ext_iff
  suffices ∃ d : ℝ, ∀ v, (f v (halfParam s 1)).val = d by
    obtain ⟨d, hd⟩ := this
    by_cases h : d = (halfParam r 1).val
    · left
      intro z w he
      obtain ⟨v, rfl, rfl⟩ := hc z w he
      exact (hval v).mpr ((hd v).trans h)
    · right
      intro z w he hzw
      obtain ⟨v, rfl, rfl⟩ := hc z w he
      exact h ((hd v).symm.trans ((hval v).mp hzw))
  rcases hbool with h | h
  · exact ⟨_, fun v => congrArg Subtype.val (h v _)⟩
  · exact ⟨_, fun v => h v _⟩

private noncomputable def endpointBit (i : Fin k) (s : Bool) (v : Fin (n * 3)) : Bool := by
  classical
  exact if hv : v ∈ B.face i then
    let z := vertexPoint hv
    let q := B.param i z
    decide (B.sidePoint i s z 1 = (C q).lift ⟨q, hc q⟩ 0)
  else false

private theorem endpointBit_eq (hl : ∀ a b, (C a).LinearOverlap (C b))
    (i j : Fin k) (s r : Bool) {v : Fin (n * 3)}
    (hi : v ∈ B.face i) (hj : v ∈ B.face j) :
    B.endpointBit hc i s v = B.endpointBit hc j r v ↔
      B.sidePoint i s (vertexPoint hi) 1 = B.sidePoint j r (vertexPoint hj) 1 := by
  classical
  let q := B.param i (vertexPoint hi)
  have he : B.param j (vertexPoint hj) = q := (B.overlap j i _ _).mpr rfl
  let a := B.sidePoint i s (vertexPoint hi) 1
  let b := B.sidePoint j r (vertexPoint hj) 1
  let d (t : unitInterval) := (C q).lift ⟨q, hc q⟩ t
  simp only [endpointBit, dif_pos hi, dif_pos hj]
  change decide (a = (C q).lift ⟨q, hc q⟩ 0) =
    decide (b = (C (B.param j (vertexPoint hj))).lift
      ⟨B.param j (vertexPoint hj), hc _⟩ 0) ↔ a = b
  have hd' : (C (B.param j (vertexPoint hj))).lift ⟨_, hc _⟩ 0 = d 0 :=
    congrArg (fun q' => (C q').lift ⟨q', hc q'⟩ 0) he
  rw [hd']
  change decide (a = d 0) = decide (b = d 0) ↔ a = b
  have hz (l : Fin k) (w : simplexSet (B.face l)) (hw : B.param l w = q) (c : Bool) :
      B.sidePoint l c w 1 = d 0 ∨ B.sidePoint l c w 1 = d 1 := by
    have hh : (⟨q, hc q⟩ : (C q).base) = ⟨B.param l w, hw.symm ▸ hc q⟩ := Subtype.ext hw.symm
    unfold sidePoint lift d
    rw [hh]
    simp only [chartLift_eq (B.coordChart l) (C q)]
    rcases hl (B.domain l) q (B.param l w) (B.in_domain l w) (hw.symm ▸ hc q) with h | h
    · rw [h]
      cases c
      · exact Or.inl (Subtype.ext (by norm_num [halfParam]))
      · exact Or.inr (Subtype.ext (by norm_num [halfParam]))
    · simp only [Subtype.ext_iff, h]
      cases c <;> norm_num [halfParam]
  have hne : d 1 ≠ d 0 := by
    intro h
    have h' := (chartLift_eq (C q) (C q) q (hc q) (hc q) 1 0).mp h
    unfold BundleIntervalChart.transition at h'
    rw [BundleIntervalChart.coord_lift] at h'
    have hh := congrArg Subtype.val h'
    norm_num at hh
  rcases hz i (vertexPoint hi) rfl s with h | h <;>
    rcases hz j (vertexPoint hj) he r with h' | h' <;>
    change a = _ at h <;> change b = _ at h' <;> rw [h, h'] <;> simp [hne, hne.symm]

end PrismBase


private theorem HalfPrismAtlas.glueMiddle {X : Type*} [TopologicalSpace X]
    {n : ℕ} {ι : Type*} (A : HalfPrismAtlas X n ι)
    (q : ∀ i, C(simplexSet (A.core i), KleinBottle))
    (hcover : ∀ b, ∃ i z, q i z = b)
    (hover : ∀ i j (x : simplexSet (A.core i)) (y : simplexSet (A.core j)),
      q i x = q j y ↔ x.val = y.val) :
    ∃ e : Realization A.middleComplex ≃ₜ KleinBottle, ∀ i z, e (A.corePoint i z) = q i z := by
  classical
  have hface (s : Finset (Fin n)) (hs : s ∈ A.middleComplex.faces) :
      ∃ i, s ⊆ A.core i := by
    obtain ⟨hK, hM⟩ := Finset.mem_filter.mp hs
    obtain ⟨i, hi, _⟩ := A.mem_complex.mp hK
    exact ⟨i, fun v hv => (Finset.mem_union.mp (hi hv)).resolve_right
      (fun ho => A.upper_outer ho (hM hv))⟩
  let witness (s : {s // s ∈ A.middleComplex.faces}) := (hface s.val s.property).choose
  have witness_spec (s : {s // s ∈ A.middleComplex.faces}) : s.val ⊆ A.core (witness s) :=
    (hface s.val s.property).choose_spec
  let g (x : SimplexPieces A.middleComplex) := q (witness x.1) (restrictSimplex (witness_spec x.1) x.2)
  have g_eq (a : SimplexPieces A.middleComplex) (i : ι) (z : simplexSet (A.core i)) :
      g a = q i z ↔ a.2.val = z.val := hover _ _ _ _
  have hg : Continuous g := by
    apply continuous_sigma
    intro s
    exact (q (witness s)).continuous.comp
      (show Continuous (restrictSimplex (witness_spec s)) from continuous_subtype_val.subtype_mk _)
  have hs : Function.Surjective g := by
    intro b
    obtain ⟨i, z, hz⟩ := hcover b
    obtain ⟨a, ha⟩ := assemblePoint_surjective A.middleComplex (A.corePoint i z)
    exact ⟨a, ((g_eq a i z).mpr (congrArg Subtype.val ha)).trans hz⟩
  letI := t2KleinBottle
  letI := simplexPieces_compact A.middleComplex
  obtain ⟨e, he⟩ := glueSimplexPieces A.middleComplex g (hg.isClosedMap.isQuotientMap hg hs) (by
    intro a b
    change q (witness a.1) (restrictSimplex (witness_spec a.1) a.2) =
      q (witness b.1) (restrictSimplex (witness_spec b.1) b.2) ↔ _
    rw [hover]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  refine ⟨e, fun i z => ?_⟩
  obtain ⟨a, ha⟩ := assemblePoint_surjective A.middleComplex (A.corePoint i z)
  rw [← ha, he]
  exact (g_eq a i z).mpr (congrArg Subtype.val ha)

set_option maxHeartbeats 450000 in
private theorem PrismBase.toHalfPrismAtlas {X : Type*} [TopologicalSpace X]
    {p : C(X, KleinBottle)} {n k : ℕ} {C : KleinBottle → BundleIntervalChart p}
    (B : PrismBase n k (fun b => (C b).base)) (hc : ∀ b, b ∈ (C b).base)
    (hl : ∀ a b, (C a).LinearOverlap (C b)) :
    ∃ (A : HalfPrismAtlas X (n * 3) (Fin (k * 2)))
      (b : KleinBottle ≃ₜ Realization A.middleComplex),
      ∀ i (z : simplexSet (A.core i)), p (A.chart i (z, 0)) = b.symm (A.corePoint i z) := by
  classical
  let e : Fin (k * 2) ≃ Fin k × Fin 2 := finProdFinEquiv.symm
  let I (i : Fin (k * 2)) := (e i).1
  let S (i : Fin (k * 2)) : Bool := decide ((e i).2 = 1)
  have hI (i : Fin k) (s : Bool) : ∃ j, I j = i ∧ S j = s := by
    cases s
    · refine ⟨e.symm (i, 0), ?_, ?_⟩
      · simp [I]
      · simp [S]
    · exact ⟨e.symm (i, 1), by simp [I], by simp [S]⟩
  let middle : Finset (Fin (n * 3)) := Finset.univ.image prismMiddle
  have hm (v) : v ∈ middle ↔ prismMiddle (prismIndex v) = v := by
    constructor
    · intro h
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
      rw [prismIndex_middle]
    · intro h
      exact Finset.mem_image.mpr ⟨prismIndex v, Finset.mem_univ _, h⟩
  let endpoint (i : Fin (k * 2)) (v : Fin (n * 3)) :=
    prismOuter v (B.endpointBit hc (I i) (S i) v)
  have hend (i j : Fin (k * 2)) {v} (hi : v ∈ B.face (I i)) (hj : v ∈ B.face (I j)) :
      endpoint i v = endpoint j v ↔
      B.sidePoint (I i) (S i) (vertexPoint hi) 1 =
        B.sidePoint (I j) (S j) (vertexPoint hj) 1 :=
    (prismOuter_eq _ _ _).trans (B.endpointBit_eq hc hl (I i) (I j) _ _ hi hj)
  have hon (i j : Fin (k * 2)) (x : simplexSet (B.face (I i))) (y : simplexSet (B.face (I j)))
      (h : x.val = y.val) :
      B.sidePoint (I i) (S i) x 1 = B.sidePoint (I j) (S j) y 1 ↔
      ∀ v, 0 < x.val v → endpoint i v = endpoint j v := by
    have hmem {s : Finset (Fin (n * 3))} (z : simplexSet s) {v} (hv : 0 < z.val v) : v ∈ s := by
      by_contra hn
      exact (ne_of_gt hv) ((simplexSet_mem _ _).mp z.property |>.2.2 v hn)
    rcases B.sideOne_constant hl (I i) (I j) (S i) (S j) with he | he
    · exact ⟨fun _ v hv => (hend i j (hmem x hv) (hmem y (h ▸ hv))).mpr (he _ _ rfl),
        fun _ => he _ _ h⟩
    · refine ⟨fun e' => (he _ _ h e').elim, fun he' => ?_⟩
      have hz := (simplexSet_mem _ _).mp x.property
      obtain ⟨v, hv⟩ : ∃ v, 0 < x.val v := by
        by_contra! hn
        have h0 : ∑ v, x.val v = 0 :=
          Finset.sum_eq_zero fun v _ => le_antisymm (hn v) (hz.1 v)
        linarith [hz.2.1]
      exact (he _ _ rfl ((hend i j (hmem x hv) (hmem y (h ▸ hv))).mp (he' v hv))).elim
  let A : HalfPrismAtlas X (n * 3) (Fin (k * 2)) :=
    { middle := middle
      project := fun v => prismMiddle (prismIndex v)
      baseFace := fun i => B.face (I i)
      endpoint := endpoint
      base_middle := fun i v hv => (hm v).mpr (B.face_middle (I i) v hv)
      project_middle := fun v => (hm v).mp
      project_outer := fun v _ => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      project_mono := by
        intro a b h
        change 3 * (a.val / 3) ≤ 3 * (b.val / 3)
        have h' : a.val ≤ b.val := h
        omega
      endpoint_outer := by
        intro i v hv h
        have he := congrArg Fin.val ((hm _).mp h)
        simp only [endpoint, prismOuter_index, prismMiddle, prismOuter] at he
        split at he <;> omega
      project_endpoint := by
        intro i v hv
        exact (congrArg prismMiddle (prismOuter_index _ _)).trans (B.face_middle _ v hv)
      endpoint_overlap := by
        intro i j
        rintro ⟨v, hv, he⟩ w hw
        obtain ⟨hvi, hvj⟩ := Finset.mem_inter.mp hv
        obtain ⟨hwi, hwj⟩ := Finset.mem_inter.mp hw
        rcases B.sideOne_constant hl (I i) (I j) (S i) (S j) with h | h
        · exact (hend i j hwi hwj).mpr (h _ _ rfl)
        · exact (h _ _ rfl ((hend i j hvi hvj).mp he)).elim
      chart := fun i => ⟨fun z => B.sidePoint (I i) (S i) z.1 z.2, B.sidePoint_continuous _ _⟩
      chart_cover := by
        intro x
        obtain ⟨i, z, hz⟩ := B.cover (p x)
        let x' : p ⁻¹' (B.coordChart i).base := ⟨x, by
          change p x ∈ (B.coordChart i).base
          rw [← hz]
          exact B.in_domain i z⟩
        obtain ⟨s, u, hu⟩ := halfParam_surj ((B.coordChart i).coord x')
        obtain ⟨j, hj, hs⟩ := hI i s
        subst i
        subst s
        refine ⟨j, (z, u), ?_⟩
        have hh : (⟨B.param (I j) z, B.in_domain (I j) z⟩ : (B.coordChart (I j)).base) =
            ⟨p x, x'.property⟩ := Subtype.ext hz
        change (B.coordChart (I j)).lift ⟨_, _⟩ (halfParam (S j) u) = x
        rw [hh, hu]
        exact (B.coordChart (I j)).lift_coord x'
      chart_overlap := by
        intro i j x y
        change B.sidePoint (I i) (S i) x.1 x.2 = B.sidePoint (I j) (S j) y.1 y.2 ↔ _
        have hb : B.param (I i) x.1 = B.param (I j) y.1 ↔ x.1.val = y.1.val :=
          B.overlap _ _ _ _
        constructor
        · intro h
          have he := (B.project_lift _ _ _).symm.trans
            ((congrArg p h).trans (B.project_lift _ _ _))
          have hh := (B.sidePoint_eq_of_base hl _ _ _ _ _ _ _ _ he).mp h
          exact ⟨hb.mp he, hh.1, hh.2.imp id ((hon i j x.1 y.1 (hb.mp he)).mp)⟩
        · rintro ⟨h, he, ht⟩
          exact (B.sidePoint_eq_of_base hl _ _ _ _ _ _ _ _ (hb.mpr h)).mpr
            ⟨he, ht.imp id ((hon i j x.1 y.1 h).mpr)⟩ }
  have hs : ∀ b, ∃ i, ∃ z : simplexSet (A.core i), B.param (I i) z = b := by
    intro b
    obtain ⟨i, z, hz⟩ := B.cover b
    obtain ⟨j, hj, _⟩ := hI i false
    subst i
    exact ⟨j, z, hz⟩
  obtain ⟨e', he'⟩ := A.glueMiddle (fun i => B.param (I i)) hs (fun i j => B.overlap (I i) (I j))
  refine ⟨A, e'.symm, fun i z => ?_⟩
  change p (B.sidePoint (I i) (S i) z 0) = e' (A.corePoint i z)
  rw [he']
  exact B.project_lift _ _ _


private structure GridNode where
  center : Bool
  i : ℤ
  j : ℤ
  deriving DecidableEq

private noncomputable def GridNode.offset (s : Bool) : ℝ := if s then 1 / 2 else 0

private noncomputable def GridNode.point (v : GridNode) : ℝ × ℝ :=
  (v.i + GridNode.offset v.center, v.j + GridNode.offset v.center)

private def stdNode (v : Fin 3) : GridNode :=
  if v = 0 then ⟨false, 0, 0⟩ else if v = 1 then ⟨false, 1, 0⟩ else ⟨true, 0, 0⟩

/- The corner hats use the sum of the coordinate distances, and the
cell-center hats use their maximum. On each triangle the three hats
at its vertices are the barycentric coordinates. -/
private noncomputable def gridHat (v : GridNode) (z : ℝ × ℝ) : ℝ :=
  let a := |z.1 - v.point.1|
  let b := |z.2 - v.point.2|
  max 0 (if v.center then 1 - 2 * max a b else 1 - (a + b))

private theorem cornerHat (i j : ℤ) (x y : ℝ) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hxy' : x + y ≤ 1) :
    gridHat ⟨false, i, j⟩ (x, y) =
      if i = 0 ∧ j = 0 then 1 - x - y else if i = 1 ∧ j = 0 then x - y else 0 := by
  change max 0 (1 - (|x - ((i : ℝ) + 0)| + |y - ((j : ℝ) + 0)|)) = _
  simp only [add_zero]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    push_cast
    rw [sub_zero, sub_zero, abs_of_nonneg (hy.trans hxy), abs_of_nonneg hy,
      max_eq_right (by linarith)]
    ring
  · rename_i h
    split
    · rename_i h'
      obtain ⟨rfl, rfl⟩ := h'
      push_cast
      rw [sub_zero, abs_of_nonneg hy, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    · rename_i h'
      apply max_eq_left
      have hi₀ : i ≤ 0 ∨ 1 ≤ i := by omega
      have hij : y ≤ |x - (i : ℝ)| := by
        rcases hi₀ with hi | hi
        · have hi' : (i : ℝ) ≤ 0 := by exact_mod_cast hi
          linarith [le_abs_self (x - (i : ℝ))]
        · have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast hi
          linarith [neg_le_abs (x - (i : ℝ))]
      by_cases hj : j = 0
      · have hix : i ≤ -1 ∨ 2 ≤ i := by omega
        rcases hix with hi | hi
        · have hi' : (i : ℝ) ≤ -1 := by exact_mod_cast hi
          linarith [le_abs_self (x - (i : ℝ)), abs_nonneg (y - (j : ℝ))]
        · have hi' : 2 ≤ (i : ℝ) := by exact_mod_cast hi
          linarith [neg_le_abs (x - (i : ℝ)), abs_nonneg (y - (j : ℝ))]
      · have hj' : j ≤ -1 ∨ 1 ≤ j := by omega
        rcases hj' with hj' | hj'
        · have h' : (j : ℝ) ≤ -1 := by exact_mod_cast hj'
          linarith [le_abs_self (y - (j : ℝ))]
        · have h' : 1 ≤ (j : ℝ) := by exact_mod_cast hj'
          linarith [neg_le_abs (y - (j : ℝ))]

private theorem centerHat (i j : ℤ) (x y : ℝ) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hxy' : x + y ≤ 1) :
    gridHat ⟨true, i, j⟩ (x, y) = if i = 0 ∧ j = 0 then 2 * y else 0 := by
  change max 0 (1 - 2 * max |x - ((i : ℝ) + 1 / 2)| |y - ((j : ℝ) + 1 / 2)|) = _
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Int.cast_zero, zero_add]
    have h : |x - 1 / 2| ≤ 1 / 2 - y := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos (show y - 1 / 2 ≤ 0 by linarith), neg_sub, max_eq_right h,
      max_eq_right (by linarith)]
    ring
  · rename_i h
    apply max_eq_left
    have hb (k : ℤ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hk : k ≠ 0) :
        1 / 2 ≤ |u - ((k : ℝ) + 1 / 2)| := by
      have hh : k ≤ -1 ∨ 1 ≤ k := by omega
      rcases hh with hh | hh
      · have hh' : (k : ℝ) ≤ -1 := by exact_mod_cast hh
        linarith [le_abs_self (u - ((k : ℝ) + 1 / 2))]
      · have hh' : 1 ≤ (k : ℝ) := by exact_mod_cast hh
        linarith [neg_le_abs (u - ((k : ℝ) + 1 / 2))]
    by_cases hi : i = 0
    · have hh := hb j y hy (by linarith) (fun hj => h ⟨hi, hj⟩)
      linarith [hh.trans (le_max_right |x - ((i : ℝ) + 1 / 2)| _)]
    · have hh := hb i x (by linarith) (by linarith) hi
      linarith [hh.trans (le_max_left _ |y - ((j : ℝ) + 1 / 2)|)]

private abbrev GridWeight := stdSimplex ℝ (Fin 3)

private noncomputable def stdGridPoint (w : GridWeight) : ℝ × ℝ :=
  (w.val 1 + w.val 2 / 2, w.val 2 / 2)

private theorem stdGridPoint_bounds (w : GridWeight) :
    0 ≤ (stdGridPoint w).2 ∧ (stdGridPoint w).2 ≤ (stdGridPoint w).1 ∧
      (stdGridPoint w).1 + (stdGridPoint w).2 ≤ 1 := by
  have hw := w.property.1
  have hs := w.property.2
  rw [Fin.sum_univ_three] at hs
  exact ⟨by dsimp [stdGridPoint]; linarith [hw 2],
    by dsimp [stdGridPoint]; linarith [hw 1],
    by dsimp [stdGridPoint]; linarith [hw 0]⟩

private theorem stdNode_inj : Function.Injective stdNode := by
  intro p q
  fin_cases p <;> fin_cases q <;> decide

private theorem stdHat (w : GridWeight) (v : GridNode) :
    gridHat v (stdGridPoint w) = ∑ a : Fin 3, if stdNode a = v then w.val a else 0 := by
  obtain ⟨hy, hxy, hxy'⟩ := stdGridPoint_bounds w
  have hs := w.property.2
  rw [Fin.sum_univ_three] at hs
  have h₀ : 1 - (stdGridPoint w).1 - (stdGridPoint w).2 = w.val 0 := by
    dsimp [stdGridPoint]
    linarith
  have h₁ : (stdGridPoint w).1 - (stdGridPoint w).2 = w.val 1 := by
    dsimp [stdGridPoint]
    ring
  have h₂ : 2 * (stdGridPoint w).2 = w.val 2 := by
    dsimp [stdGridPoint]
    ring
  obtain ⟨s, i, j⟩ := v
  rw [Fin.sum_univ_three]
  cases s
  · rw [cornerHat _ _ _ _ hy hxy hxy', h₀, h₁]
    simp [stdNode, eq_comm]
    split <;> split <;> simp_all
  · rw [centerHat _ _ _ _ hy hxy hxy', h₂]
    simp [stdNode, eq_comm]

private abbrev GridTriangle (m : ℕ) := Fin m × Fin m × Bool × Bool

private def gridPlace {m : ℕ} (t : GridTriangle m) (v : GridNode) : GridNode :=
  let i : ℤ := (t.1.val : ℤ) + v.i
  let j : ℤ := (t.2.1.val : ℤ) +
    if t.2.2.2 then 1 - v.j - (if v.center then 1 else 0) else v.j
  if t.2.2.1 then ⟨v.center, j, i⟩ else ⟨v.center, i, j⟩

private def gridLocal {m : ℕ} (t : GridTriangle m) (v : GridNode) : GridNode :=
  let i := (if t.2.2.1 then v.j else v.i) - (t.1.val : ℤ)
  let j := (if t.2.2.1 then v.i else v.j) - (t.2.1.val : ℤ)
  ⟨v.center, i, if t.2.2.2 then 1 - j - (if v.center then 1 else 0) else j⟩

private theorem gridPlace_local {m : ℕ} (t : GridTriangle m) (v : GridNode) :
    gridPlace t (gridLocal t v) = v := by
  obtain ⟨i, j, s, f⟩ := t
  obtain ⟨c, a, b⟩ := v
  cases s <;> cases f <;> cases c <;> simp [gridPlace, gridLocal] <;> omega

private theorem gridLocal_place {m : ℕ} (t : GridTriangle m) (v : GridNode) :
    gridLocal t (gridPlace t v) = v := by
  obtain ⟨i, j, s, f⟩ := t
  obtain ⟨c, a, b⟩ := v
  cases s <;> cases f <;> cases c <;> simp [gridPlace, gridLocal] <;> omega

private noncomputable def gridFrame {m : ℕ} (t : GridTriangle m) (z : ℝ × ℝ) : ℝ × ℝ :=
  let x := (t.1.val : ℝ) + z.1
  let y := (t.2.1.val : ℝ) + if t.2.2.2 then 1 - z.2 else z.2
  if t.2.2.1 then (y, x) else (x, y)

private theorem gridPlace_point {m : ℕ} (t : GridTriangle m) (v : GridNode) :
    (gridPlace t v).point = gridFrame t v.point := by
  obtain ⟨i, j, s, f⟩ := t
  obtain ⟨c, a, b⟩ := v
  cases s <;> cases f <;> cases c <;>
    simp [gridPlace, gridFrame, GridNode.point, GridNode.offset, Prod.ext_iff] <;> push_cast <;>
    (constructor <;> ring)

private theorem gridFrame_diff {m : ℕ} (t : GridTriangle m) (x y : ℝ × ℝ) :
    (|(gridFrame t x).1 - (gridFrame t y).1|, |(gridFrame t x).2 - (gridFrame t y).2|) =
      if t.2.2.1 then (|x.2 - y.2|, |x.1 - y.1|) else (|x.1 - y.1|, |x.2 - y.2|) := by
  obtain ⟨i, j, s, f⟩ := t
  cases s <;> cases f <;> simp [gridFrame, add_sub_add_left_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm]

private theorem gridHat_place {m : ℕ} (t : GridTriangle m) (v : GridNode) (z : ℝ × ℝ) :
    gridHat (gridPlace t v) (gridFrame t z) = gridHat v z := by
  have hc : (gridPlace t v).center = v.center := by
    cases h : t.2.2.1 <;> simp [gridPlace, h]
  unfold gridHat
  rw [hc, gridPlace_point]
  have h := gridFrame_diff t z v.point
  split at h <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h <;>
    simp only [Prod.fst, Prod.snd] at h₁ h₂ <;> rw [h₁, h₂] <;>
    simp only [max_comm, add_comm]

private def gridNode {m : ℕ} (t : GridTriangle m) (a : Fin 3) : GridNode :=
  gridPlace t (stdNode a)

private noncomputable def gridPosition {m : ℕ} (t : GridTriangle m) (w : GridWeight) : ℝ × ℝ :=
  gridFrame t (stdGridPoint w)

private theorem gridPosition_hat {m : ℕ} (t : GridTriangle m) (w : GridWeight) (v : GridNode) :
    gridHat v (gridPosition t w) = ∑ a : Fin 3, if gridNode t a = v then w.val a else 0 := by
  have hv := gridPlace_local t v
  rw [← hv, gridPosition, gridHat_place, stdHat]
  congr 1
  funext a
  have he : gridNode t a = gridPlace t (gridLocal t v) ↔ stdNode a = gridLocal t v := by
    constructor
    · intro h
      simpa only [gridNode, gridLocal_place] using congrArg (gridLocal t) h
    · exact congrArg (gridPlace t)
  simp only [he]

private theorem gridNode_inj {m : ℕ} (t : GridTriangle m) : Function.Injective (gridNode t) := by
  intro a b h
  apply stdNode_inj
  simpa only [gridNode, gridLocal_place] using congrArg (gridLocal t) h


private def GridBounds (m : ℕ) (z : ℝ × ℝ) : Prop :=
  0 ≤ z.1 ∧ z.1 ≤ m ∧ 0 ≤ z.2 ∧ z.2 ≤ m

private theorem stdNode_bounds (a : Fin 3) : GridBounds 1 (stdNode a).point := by
  fin_cases a <;> norm_num [GridBounds, stdNode, GridNode.point, GridNode.offset]

private theorem stdGridPoint_box (w : GridWeight) : GridBounds 1 (stdGridPoint w) := by
  obtain ⟨hy, hxy, hs⟩ := stdGridPoint_bounds w
  unfold GridBounds
  norm_num
  exact ⟨by linarith, by linarith, hy, by linarith⟩

private theorem gridFrame_bounds {m : ℕ} (t : GridTriangle m) (z : ℝ × ℝ)
    (hz : GridBounds 1 z) : GridBounds m (gridFrame t z) := by
  obtain ⟨i, j, s, f⟩ := t
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
  have hi' : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hj' : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  obtain ⟨hx, hx', hy, hy'⟩ := hz
  norm_num at hx' hy'
  cases s <;> cases f <;> simp [GridBounds, gridFrame] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem gridFrame_near {m : ℕ} (t : GridTriangle m) {x y : ℝ × ℝ}
    (hx : GridBounds 1 x) (hy : GridBounds 1 y) :
    |(gridFrame t x).1 - (gridFrame t y).1| ≤ 1 ∧
      |(gridFrame t x).2 - (gridFrame t y).2| ≤ 1 := by
  obtain ⟨hx₁, hx₁', hx₂, hx₂'⟩ := hx
  obtain ⟨hy₁, hy₁', hy₂, hy₂'⟩ := hy
  norm_num at hx₁' hx₂' hy₁' hy₂'
  have h₁ : |x.1 - y.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |x.2 - y.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h := gridFrame_diff t x y
  split at h <;> obtain ⟨ha, hb⟩ := Prod.ext_iff.mp h <;>
    simpa only [Prod.fst, Prod.snd] using And.intro (ha.trans_le (by assumption))
      (hb.trans_le (by assumption))

private theorem gridNode_bounds {m : ℕ} (t : GridTriangle m) (a : Fin 3) :
    GridBounds m (gridNode t a).point := by
  rw [gridNode, gridPlace_point]
  exact gridFrame_bounds _ _ (stdNode_bounds a)

private theorem gridPosition_bounds {m : ℕ} (t : GridTriangle m) (w : GridWeight) :
    GridBounds m (gridPosition t w) :=
  gridFrame_bounds _ _ (stdGridPoint_box w)

private theorem gridPosition_continuous {m : ℕ} (t : GridTriangle m) :
    Continuous (gridPosition t) := by
  have hw (a : Fin 3) : Continuous (fun w : GridWeight => w.val a) :=
    (continuous_apply a).comp continuous_subtype_val
  have h : Continuous stdGridPoint := ((hw 1).add ((hw 2).div_const 2)).prodMk
    ((hw 2).div_const 2)
  have hc : Continuous (gridFrame t) := by
    obtain ⟨i, j, s, f⟩ := t
    cases s <;> cases f <;> unfold gridFrame <;> dsimp <;>
      (try simp only [Bool.false_eq_true, if_false, if_true]) <;> fun_prop
  exact hc.comp h

private theorem gridPosition_sum {m : ℕ} (t : GridTriangle m) (w : GridWeight) :
    (gridPosition t w).1 = ∑ a : Fin 3, w.val a * (gridNode t a).point.1 ∧
    (gridPosition t w).2 = ∑ a : Fin 3, w.val a * (gridNode t a).point.2 := by
  have hw := w.property.2
  rw [Fin.sum_univ_three] at hw
  have hn (a : Fin 3) : (gridNode t a).point = gridFrame t (stdNode a).point := gridPlace_point _ _
  have h₀ : (stdNode 0).point = (0, 0) := by norm_num [stdNode, GridNode.point, GridNode.offset]
  have h₁ : (stdNode 1).point = (1, 0) := by norm_num [stdNode, GridNode.point, GridNode.offset]
  have h₂ : (stdNode 2).point = (1 / 2, 1 / 2) := by
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [stdNode, GridNode.point, GridNode.offset, h20, h21]
  simp only [Fin.sum_univ_three, hn, h₀, h₁, h₂]
  obtain ⟨i, j, s, f⟩ := t
  cases s <;> cases f <;>
    norm_num [gridPosition, gridFrame, stdGridPoint, stdNode, GridNode.point, GridNode.offset] <;>
    constructor <;> first
      | linear_combination - (i.val : ℝ) * hw
      | linear_combination - (j.val : ℝ) * hw
      | linear_combination - ((j.val : ℝ) + 1) * hw

private theorem stdGridPoint_cover {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (hxy' : x + y ≤ 1) : ∃ w : GridWeight, stdGridPoint w = (x, y) := by
  let w : Fin 3 → ℝ := fun i => if i = 0 then 1 - x - y else if i = 1 then x - y else 2 * y
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hw : w ∈ stdSimplex ℝ (Fin 3) := by
    constructor
    · intro i
      fin_cases i <;> norm_num [w] <;> linarith
    · rw [Fin.sum_univ_three]
      norm_num [w, h20, h21]
      ring
  refine ⟨⟨w, hw⟩, ?_⟩
  norm_num [stdGridPoint, w, Prod.ext_iff, h20, h21] <;> (try constructor) <;> ring

private theorem grid_cell {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ m) :
    ∃ i : Fin m, (i.val : ℝ) ≤ r ∧ r ≤ (i.val : ℝ) + 1 := by
  have h₁ := Nat.floor_le hr
  have h₂ := Nat.lt_floor_add_one r
  by_cases h : ⌊r⌋₊ < m
  · exact ⟨⟨_, h⟩, h₁, h₂.le⟩
  · let i : Fin m := ⟨m - 1, by omega⟩
    have hc : (i.val : ℝ) + 1 = m := by
      have h' : i.val + 1 = m := by dsimp [i]; omega
      exact_mod_cast h'
    exact ⟨i, by
      have h' : i.val ≤ ⌊r⌋₊ := by dsimp [i]; omega
      exact (show (i.val : ℝ) ≤ ⌊r⌋₊ by exact_mod_cast h').trans h₁,
      hc ▸ hr'⟩

private theorem gridPosition_cover {m : ℕ} (hm : 0 < m) {z : ℝ × ℝ}
    (hz : GridBounds m z) : ∃ t : GridTriangle m, ∃ w : GridWeight, gridPosition t w = z := by
  obtain ⟨i, hi, hi'⟩ := grid_cell hm hz.1 hz.2.1
  obtain ⟨j, hj, hj'⟩ := grid_cell hm hz.2.2.1 hz.2.2.2
  let x := z.1 - i.val
  let y := z.2 - j.val
  have hx : 0 ≤ x := sub_nonneg.mpr hi
  have hy : 0 ≤ y := sub_nonneg.mpr hj
  have hx' : x ≤ 1 := by dsimp [x]; linarith
  have hy' : y ≤ 1 := by dsimp [y]; linarith
  by_cases h : y ≤ x <;> by_cases h' : x + y ≤ 1
  · obtain ⟨w, hw⟩ := stdGridPoint_cover hy h h'
    refine ⟨(i, j, false, false), w, ?_⟩
    simp [gridPosition, gridFrame, hw, x, y, Prod.ext_iff]
  · obtain ⟨w, hw⟩ := stdGridPoint_cover (x := y) (y := 1 - x)
      (by linarith) (by linarith) (by linarith)
    refine ⟨(j, i, true, true), w, ?_⟩
    simp [gridPosition, gridFrame, hw, x, y, Prod.ext_iff]
  · obtain ⟨w, hw⟩ := stdGridPoint_cover hx (le_of_not_ge h) (by linarith)
    refine ⟨(j, i, true, false), w, ?_⟩
    simp [gridPosition, gridFrame, hw, x, y, Prod.ext_iff]
  · obtain ⟨w, hw⟩ := stdGridPoint_cover (x := x) (y := 1 - y)
      (by linarith) (by linarith) (by linarith)
    refine ⟨(i, j, false, true), w, ?_⟩
    simp [gridPosition, gridFrame, hw, x, y, Prod.ext_iff]

private theorem gridPosition_hat_of_node {m : ℕ} (t : GridTriangle m) (w : GridWeight) (a : Fin 3) :
    gridHat (gridNode t a) (gridPosition t w) = w.val a := by
  rw [gridPosition_hat]
  simp only [gridNode_inj t |>.eq_iff]
  simp

private theorem gridPosition_hat_pos {m : ℕ} (t : GridTriangle m) (w : GridWeight) {v : GridNode}
    (hv : 0 < gridHat v (gridPosition t w)) : ∃ a, gridNode t a = v := by
  by_contra! h
  simpa [gridPosition_hat, h] using hv


/- A horizontal shift across a vertical edge reflects the second coordinate.
For points in the closed square a nonzero horizontal shift is at most one
square width in either direction. -/
private noncomputable def gridDeck (d : ℝ) (a b : ℤ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + a * d, (if a = 0 then z.2 else d - z.2) + b * d)

private noncomputable def gridScale (d : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (d * z.1, d * z.2)

private theorem gridDeck_scale (d : ℝ) (a b : ℤ) (z : ℝ × ℝ) :
    gridDeck d a b (gridScale d z) = gridScale d (gridDeck 1 a b z) := by
  by_cases h : a = 0 <;> simp [gridDeck, gridScale, h, Prod.ext_iff] <;>
    (try constructor) <;> ring

private theorem gridScale_injective {d : ℝ} (hd : d ≠ 0) : Function.Injective (gridScale d) := by
  intro x y h
  apply Prod.ext
  · exact mul_left_cancel₀ hd (congrArg Prod.fst h)
  · exact mul_left_cancel₀ hd (congrArg Prod.snd h)

private def squareVec (z : Square) : ℝ × ℝ := (z.1.val, z.2.val)

private theorem unitShift_cases {x y : unitInterval} {a : ℤ} (he : y.val = x.val + a) :
    (a = 0 ∧ x = y) ∨ (a = 1 ∧ x.val = 0 ∧ y.val = 1) ∨
      (a = -1 ∧ x.val = 1 ∧ y.val = 0) := by
  obtain ⟨hx, hx'⟩ := x.property
  obtain ⟨hy, hy'⟩ := y.property
  have h₀ : (-1 : ℝ) ≤ a := by linarith
  have h₁ : (a : ℝ) ≤ 1 := by linarith
  have h₀' : -1 ≤ a := by exact_mod_cast h₀
  have h₁' : a ≤ 1 := by exact_mod_cast h₁
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = -1 := by omega
  · exact Or.inl ⟨rfl, Subtype.ext (by norm_num at he; exact he.symm)⟩
  · right; left
    norm_num at he
    exact ⟨rfl, by linarith, by linarith⟩
  · right; right
    norm_num at he
    exact ⟨rfl, by linarith, by linarith⟩

private theorem endShift {x y : unitInterval} (hx : End x) (hy : End y) :
    ∃ a : ℤ, y.val = x.val + a := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨0, by simp [hx, hy]⟩
  · exact ⟨1, by simp [hx, hy]⟩
  · exact ⟨-1, by simp [hx, hy]⟩
  · exact ⟨0, by simp [hx, hy]⟩

private theorem gridDeck_unit_iff (x y : Square) :
    SquareRel x y ↔ ∃ a b : ℤ, gridDeck 1 a b (squareVec x) = squareVec y := by
  constructor
  · rintro (rfl | hv | hh | ⟨hx, hy⟩)
    · exact ⟨0, 0, by simp [gridDeck]⟩
    · rcases hv.1 with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨1, 0, by simp [gridDeck, squareVec, h0, h1, hv.2]⟩
      · exact ⟨-1, 0, by simp [gridDeck, squareVec, h0, h1, hv.2]⟩
    · have he := congrArg Subtype.val hh.1
      rcases hh.2 with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨0, 1, by simp [gridDeck, squareVec, h0, h1, he]⟩
      · exact ⟨0, -1, by simp [gridDeck, squareVec, h0, h1, he]⟩
    · obtain ⟨a, ha⟩ := endShift hx.1 hy.1
      let t : unitInterval := if a = 0 then x.2 else unitInterval.symm x.2
      have ht : End t := by
        by_cases h : a = 0
        · simpa [t, h] using hx.2
        · rcases hx.2 with h0 | h1
          · right
            simp [t, h, h0, unitInterval.symm]
          · left
            simp [t, h, h1, unitInterval.symm]
      obtain ⟨b, hb⟩ := endShift ht hy.2
      refine ⟨a, b, Prod.ext ?_ ?_⟩
      · simpa [gridDeck, squareVec] using ha.symm
      · by_cases h : a = 0 <;> simpa [gridDeck, squareVec, t, h, unitInterval.symm] using hb.symm
  · rintro ⟨a, b, h⟩
    have ha : y.1.val = x.1.val + a := by
      simpa [gridDeck, squareVec] using (congrArg Prod.fst h).symm
    have hb : y.2.val = (if a = 0 then x.2.val else 1 - x.2.val) + b := by
      simpa [gridDeck, squareVec] using (congrArg Prod.snd h).symm
    rcases unitShift_cases ha with ⟨h0, hx⟩ | ⟨h1, hx, hy⟩ | ⟨h1, hx, hy⟩
    · rw [h0, if_pos rfl] at hb
      rcases unitShift_cases hb with ⟨_, he⟩ | ⟨_, h0, h1⟩ | ⟨_, h1, h0⟩
      · exact Or.inl (Prod.ext hx he)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, Or.inl ⟨h0, h1⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hx, Or.inr ⟨h1, h0⟩⟩))
    · have hr : FlipEnds x.1 y.1 := Or.inl ⟨hx, hy⟩
      have hb' : y.2.val = (unitInterval.symm x.2).val + b := by simpa [h1, unitInterval.symm] using hb
      rcases unitShift_cases hb' with ⟨_, he⟩ | ⟨_, h0, h1'⟩ | ⟨_, h1', h0⟩
      · exact Or.inr (Or.inl ⟨hr, (congrArg Subtype.val he).symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨⟨Or.inl hx, Or.inr (by change 1 - x.2.val = 0 at h0; linarith)⟩,
          Or.inr hy, Or.inr h1'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨Or.inl hx, Or.inl (by change 1 - x.2.val = 1 at h1'; linarith)⟩,
          Or.inr hy, Or.inl h0⟩))
    · have hr : FlipEnds x.1 y.1 := Or.inr ⟨hx, hy⟩
      have hb' : y.2.val = (unitInterval.symm x.2).val + b := by simpa [h1, unitInterval.symm] using hb
      rcases unitShift_cases hb' with ⟨_, he⟩ | ⟨_, h0, h1'⟩ | ⟨_, h1', h0⟩
      · exact Or.inr (Or.inl ⟨hr, (congrArg Subtype.val he).symm⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨⟨Or.inr hx, Or.inr (by change 1 - x.2.val = 0 at h0; linarith)⟩,
          Or.inl hy, Or.inr h1'⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨Or.inr hx, Or.inl (by change 1 - x.2.val = 1 at h1'; linarith)⟩,
          Or.inl hy, Or.inl h0⟩))

private noncomputable def gridSquare (m : ℕ) (hm : 0 < m) (z : ℝ × ℝ) (hz : GridBounds m z) :
    Square :=
  let hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  (⟨z.1 / m, div_nonneg hz.1 hp.le, (div_le_one hp).mpr hz.2.1⟩,
    ⟨z.2 / m, div_nonneg hz.2.2.1 hp.le, (div_le_one hp).mpr hz.2.2.2⟩)

private theorem gridScale_square {m : ℕ} (hm : 0 < m) (z : ℝ × ℝ) (hz : GridBounds m z) :
    gridScale m (squareVec (gridSquare m hm z hz)) = z := by
  have h : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  exact Prod.ext (by change m * (z.1 / m) = z.1; field_simp)
    (by change m * (z.2 / m) = z.2; field_simp)

private theorem gridSquare_quot_eq {m : ℕ} (hm : 0 < m) {x y : ℝ × ℝ}
    (hx : GridBounds m x) (hy : GridBounds m y) :
    squareQuot (gridSquare m hm x hx) = squareQuot (gridSquare m hm y hy) ↔
      ∃ a b : ℤ, gridDeck m a b x = y := by
  rw [squareQuot_eq_iff, gridDeck_unit_iff]
  have h (a b : ℤ) :
      gridDeck m a b x = y ↔
        gridDeck 1 a b (squareVec (gridSquare m hm x hx)) = squareVec (gridSquare m hm y hy) := by
    have h₁ := gridDeck_scale (m : ℝ) a b (squareVec (gridSquare m hm x hx))
    rw [gridScale_square hm x hx] at h₁
    exact (congrArg₂ (· = ·) h₁ (gridScale_square hm y hy).symm).to_iff.trans
      (gridScale_injective (Nat.cast_pos.mpr hm).ne').eq_iff
  exact ⟨fun ⟨a,b,he⟩ => ⟨a,b,(h a b).mpr he⟩, fun ⟨a,b,he⟩ => ⟨a,b,(h a b).mp he⟩⟩

private def deckNode (m : ℕ) (a b : ℤ) (v : GridNode) : GridNode :=
  ⟨v.center, v.i + a * m,
    (if a = 0 then v.j else (m : ℤ) - v.j - (if v.center then 1 else 0)) + b * m⟩

private theorem deckNode_point (m : ℕ) (a b : ℤ) (v : GridNode) :
    (deckNode m a b v).point = gridDeck m a b v.point := by
  obtain ⟨s, i, j⟩ := v
  by_cases h : a = 0 <;> cases s <;>
    simp [deckNode, GridNode.point, gridDeck, GridNode.offset, h, Prod.ext_iff] <;>
    push_cast <;> (try constructor) <;> ring

private theorem deckHat (m : ℕ) (a b : ℤ) (v : GridNode) (x : ℝ × ℝ) :
    gridHat (deckNode m a b v) (gridDeck m a b x) = gridHat v x := by
  have h₁ : (gridDeck m a b x).1 - (gridDeck m a b v.point).1 = x.1 - v.point.1 := by
    unfold gridDeck
    dsimp
    ring
  have h₂ : |(gridDeck m a b x).2 - (gridDeck m a b v.point).2| = |x.2 - v.point.2| := by
    by_cases h : a = 0
    · simp [gridDeck, h, add_sub_add_right_eq_sub]
    · simp [gridDeck, h, add_sub_add_right_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm]
  simp only [gridHat, deckNode_point, h₁, h₂]
  rfl

private theorem gridShift_unique {d : ℝ} (hd : 2 < d) {a c : ℤ} {x y u v : ℝ}
    (he : u = x + a * d) (he' : v = y + c * d)
    (hxy : |x - y| ≤ 1) (huv : |u - v| ≤ 1) : a = c := by
  have hd' : 0 ≤ d := by linarith
  obtain ⟨h₀, h₁⟩ := abs_le.mp hxy
  obtain ⟨h₂, h₃⟩ := abs_le.mp huv
  by_contra h
  have hh : a + 1 ≤ c ∨ c + 1 ≤ a := by omega
  rcases hh with hh | hh
  · have h' : (a : ℝ) + 1 ≤ c := by exact_mod_cast hh
    have := mul_le_mul_of_nonneg_right h' hd'
    linarith
  · have h' : (c : ℝ) + 1 ≤ a := by exact_mod_cast hh
    have := mul_le_mul_of_nonneg_right h' hd'
    linarith

/- Two matched vertices in each cell determine the same shifts because
the width of the square exceeds twice the width of a cell. -/
private theorem gridDeck_unique {d : ℝ} (hd : 2 < d) {a b c e : ℤ}
    {x y u v : ℝ × ℝ} (h : gridDeck d a b x = u) (h' : gridDeck d c e y = v)
    (hx : |x.1 - y.1| ≤ 1 ∧ |x.2 - y.2| ≤ 1)
    (hu : |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1) : a = c ∧ b = e := by
  have ha : a = c := gridShift_unique hd (congrArg Prod.fst h).symm
    (congrArg Prod.fst h').symm hx.1 hu.1
  subst c
  refine ⟨rfl, gridShift_unique hd (congrArg Prod.snd h).symm (congrArg Prod.snd h').symm ?_ hu.2⟩
  change |(if a = 0 then x.2 else d - x.2) - (if a = 0 then y.2 else d - y.2)| ≤ 1
  by_cases hh : a = 0
  · simpa [hh] using hx.2
  · simpa [hh, sub_sub_sub_cancel_left, abs_sub_comm] using hx.2


private theorem gridNode_point_injective : Function.Injective GridNode.point := by
  rintro ⟨s, i, j⟩ ⟨t, k, l⟩ h
  obtain ⟨hx, hy⟩ := Prod.ext_iff.mp h
  cases s <;> cases t <;> norm_num [GridNode.point, GridNode.offset] at hx hy
  · have hi : i = k := by exact_mod_cast hx
    have hj : j = l := by exact_mod_cast hy
    simp [hi, hj]
  · have h' : (2 : ℝ) * i = 2 * k + 1 := by linarith
    have h'' : 2 * i = 2 * k + 1 := by exact_mod_cast h'
    omega
  · have h' : (2 : ℝ) * k = 2 * i + 1 := by linarith
    have h'' : 2 * k = 2 * i + 1 := by exact_mod_cast h'
    omega
  · simp [hx, hy]

private theorem gridNodes_near {m : ℕ} (t : GridTriangle m) (a b : Fin 3) :
    |(gridNode t a).point.1 - (gridNode t b).point.1| ≤ 1 ∧
      |(gridNode t a).point.2 - (gridNode t b).point.2| ≤ 1 := by
  simp only [gridNode, gridPlace_point]
  exact gridFrame_near t (stdNode_bounds _) (stdNode_bounds _)

private noncomputable def gridVertex {m : ℕ} (hm : 0 < m) (t : GridTriangle m) (v : Fin 3) :
    KleinBottle :=
  squareQuot (gridSquare m hm (gridNode t v).point (gridNode_bounds t v))

private theorem gridVertex_eq {m : ℕ} (hm : 0 < m) {s t : GridTriangle m} {a b : Fin 3} :
    gridVertex hm s a = gridVertex hm t b ↔ ∃ k l : ℤ,
      gridDeck m k l (gridNode s a).point = (gridNode t b).point :=
  gridSquare_quot_eq hm _ _

private theorem gridVertex_inj {m : ℕ} (hm : 2 < m) (t : GridTriangle m) :
    Function.Injective (gridVertex (show 0 < m by omega) t) := by
  intro a b h
  obtain ⟨k, l, hkl⟩ := (gridVertex_eq _).mp h
  have hId : gridDeck m 0 0 (gridNode t a).point = (gridNode t a).point := by
    simp [gridDeck]
  have h' := gridDeck_unique (show (2 : ℝ) < m by exact_mod_cast hm) hkl hId
    (gridNodes_near t a a) (gridNodes_near t b a)
  rw [h'.1, h'.2, hId] at hkl
  exact gridNode_inj t (gridNode_point_injective hkl)

private def gridFace {m n : ℕ} (lab : GridTriangle m → Fin 3 → Fin n) (t : GridTriangle m) :
    Finset (Fin n) := Finset.univ.image (lab t)

private theorem gridFace_mem {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} {v : Fin n} : v ∈ gridFace lab t ↔ ∃ a, lab t a = v := by
  simp [gridFace]

private theorem face_sum {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} (hl : Function.Injective (lab t)) (z : simplexSet (gridFace lab t))
    (f : Fin n → ℝ) :
    (∑ v, z.val v * f v) = ∑ a, z.val (lab t a) * f (lab t a) := by
  have hz := (simplexSet_mem _ _).mp z.property
  calc
    (∑ v, z.val v * f v) = ∑ v ∈ gridFace lab t, z.val v * f v :=
      (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by rw [hz.2.2 v hv, zero_mul])).symm
    _ = _ := Finset.sum_image hl.injOn

private noncomputable def faceWeight {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} (hl : Function.Injective (lab t)) (z : simplexSet (gridFace lab t)) :
    GridWeight :=
  let hz := (simplexSet_mem _ _).mp z.property
  ⟨fun a => z.val (lab t a), fun a => hz.1 _, by
    simpa only [mul_one, hz.2.1] using (face_sum hl z (fun _ => 1)).symm⟩

private noncomputable def extendWeight {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} (hl : Function.Injective (lab t)) (w : GridWeight) :
    simplexSet (gridFace lab t) := by
  classical
  let f (v : Fin n) := ∑ a : Fin 3, if lab t a = v then w.val a else 0
  refine ⟨f, (simplexSet_mem _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro v
    exact Finset.sum_nonneg (fun a _ => by
      by_cases h : lab t a = v
      · simpa only [h, if_true] using w.property.1 a
      · simp only [h, if_false, le_refl])
  · dsimp [f]
    rw [Finset.sum_comm]
    simpa using w.property.2
  · intro v hv
    have hv' (a : Fin 3) : lab t a ≠ v := fun h => hv (gridFace_mem.mpr ⟨a, h⟩)
    simp [f, hv']

private theorem faceWeight_extend {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} (hl : Function.Injective (lab t)) (w : GridWeight) :
    faceWeight hl (extendWeight hl w) = w := by
  apply Subtype.ext
  funext a
  change (∑ b : Fin 3, if lab t b = lab t a then w.val b else 0) = w.val a
  simp [hl.eq_iff]

private noncomputable def gridParam {m n : ℕ} (hm : 0 < m)
    {lab : GridTriangle m → Fin 3 → Fin n} {t : GridTriangle m}
    (hl : Function.Injective (lab t)) (z : simplexSet (gridFace lab t)) : KleinBottle :=
  squareQuot (gridSquare m hm (gridPosition t (faceWeight hl z)) (gridPosition_bounds _ _))

private theorem gridParam_continuous {m n : ℕ} (hm : 0 < m)
    {lab : GridTriangle m → Fin 3 → Fin n} {t : GridTriangle m}
    (hl : Function.Injective (lab t)) : Continuous (gridParam hm hl) := by
  have hw : Continuous (fun (z : simplexSet (gridFace lab t)) (a : Fin 3) => z.val (lab t a)) :=
    continuous_pi (fun a => (continuous_apply (lab t a)).comp continuous_subtype_val)
  have h : Continuous (faceWeight hl) := hw.subtype_mk _
  have h' := (gridPosition_continuous t).comp h
  apply squareQuot_isQuotientMap.continuous.comp
  exact ((h'.fst.div_const _).subtype_mk _).prodMk ((h'.snd.div_const _).subtype_mk _)

private theorem gridPosWeight {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} {z : simplexSet (gridFace lab t)} {v : Fin n} (hv : 0 < z.val v) :
    ∃ a, lab t a = v := by
  by_contra hn
  exact (ne_of_gt hv) ((simplexSet_mem _ _).mp z.property |>.2.2 v (fun h => hn (gridFace_mem.mp h)))

private noncomputable def gridLiftLabel {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    (t : GridTriangle m) (v : Fin n) : GridNode := gridNode t (Function.invFun (lab t) v)

private theorem gridLiftLabel_apply {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} (hl : Function.Injective (lab t)) (a : Fin 3) :
    gridLiftLabel (lab := lab) t (lab t a) = gridNode t a :=
  congrArg (gridNode t) (Function.leftInverse_invFun hl a)

private theorem gridPosition_labelSum {m n : ℕ} {lab : GridTriangle m → Fin 3 → Fin n}
    {t : GridTriangle m} (hl : Function.Injective (lab t)) (z : simplexSet (gridFace lab t)) :
    (gridPosition t (faceWeight hl z)).1 =
      ∑ v, z.val v * (gridLiftLabel (lab := lab) t v).point.1 ∧
    (gridPosition t (faceWeight hl z)).2 =
      ∑ v, z.val v * (gridLiftLabel (lab := lab) t v).point.2 := by
  obtain ⟨hx, hy⟩ := gridPosition_sum t (faceWeight hl z)
  constructor
  · rw [hx, face_sum hl]
    simp only [gridLiftLabel_apply hl, faceWeight]
  · rw [hy, face_sum hl]
    simp only [gridLiftLabel_apply hl, faceWeight]

private theorem gridDeck_sum {n : ℕ} {d : ℝ} (a b : ℤ) (w : Fin n → ℝ)
    (hw : ∑ v, w v = 1) (x y : Fin n → ℝ × ℝ)
    (h : ∀ v, 0 < w v → gridDeck d a b (x v) = y v) (hn : ∀ v, 0 ≤ w v) :
    gridDeck d a b (∑ v, w v * (x v).1, ∑ v, w v * (x v).2) =
      (∑ v, w v * (y v).1, ∑ v, w v * (y v).2) := by
  have hf (f : (ℝ × ℝ) → ℝ) :
      (∑ v, w v * f (gridDeck d a b (x v))) = ∑ v, w v * f (y v) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : 0 < w v
    · rw [h v hv]
    · rw [le_antisymm (le_of_not_gt hv) (hn v), zero_mul, zero_mul]
  apply Prod.ext
  · have he := hf Prod.fst
    simp only [gridDeck, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul] at he
    exact he
  · have he := hf Prod.snd
    by_cases ha : a = 0
    · simp only [gridDeck, ha, if_true, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw,
        one_mul] at he ⊢
      exact he
    · simp only [gridDeck, ha, if_false, mul_add, mul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul] at he ⊢
      exact he

private theorem gridParam_overlap {m n : ℕ} (hm : 2 < m)
    (lab : GridTriangle m → Fin 3 → Fin n)
    (hl : ∀ t, Function.Injective (lab t))
    (he : ∀ s t a b, lab s a = lab t b ↔ gridVertex (show 0 < m by omega) s a = gridVertex (show 0 < m by omega) t b)
    (s t : GridTriangle m) (x : simplexSet (gridFace lab s)) (y : simplexSet (gridFace lab t)) :
    gridParam (show 0 < m by omega) (hl s) x = gridParam (show 0 < m by omega) (hl t) y ↔ x.val = y.val := by
  have hm₀ : 0 < m := by omega
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have hpt (s t : GridTriangle m) (x : simplexSet (gridFace lab s)) (y : simplexSet (gridFace lab t))
      (h : gridParam hm₀ (hl s) x = gridParam hm₀ (hl t) y) {v : Fin n} (hv : 0 < x.val v) :
      x.val v = y.val v := by
    let X := gridPosition s (faceWeight (hl s) x)
    let Y := gridPosition t (faceWeight (hl t) y)
    obtain ⟨k, l, hkl⟩ := (gridSquare_quot_eq hm₀ (gridPosition_bounds s _) (gridPosition_bounds t _)).mp h
    obtain ⟨a, ha⟩ := gridPosWeight hv
    have hw : gridHat (deckNode m k l (gridNode s a)) Y = x.val v := by
      change gridDeck (m : ℝ) k l X = Y at hkl
      rw [← hkl, deckHat, gridPosition_hat_of_node]
      change x.val (lab s a) = x.val v
      rw [ha]
    obtain ⟨b, hb⟩ := gridPosition_hat_pos t (faceWeight (hl t) y) (hw.symm ▸ hv)
    have hq : lab s a = lab t b := (he _ _ _ _).mpr ((gridVertex_eq hm₀).mpr
      ⟨k, l, (deckNode_point _ _ _ _).symm.trans (congrArg GridNode.point hb).symm⟩)
    rw [← hb, gridPosition_hat_of_node] at hw
    change y.val (lab t b) = x.val v at hw
    rwa [← hq, ha, eq_comm] at hw
  constructor
  · intro h
    funext v
    by_cases hx : 0 < x.val v
    · exact hpt s t x y h hx
    · by_cases hy : 0 < y.val v
      · exact (hpt t s y x h.symm hy).symm
      · exact (le_antisymm (le_of_not_gt hx) ((simplexSet_mem _ _).mp x.property |>.1 v)).trans
          (le_antisymm (le_of_not_gt hy) ((simplexSet_mem _ _).mp y.property |>.1 v)).symm
  · intro h
    have hx := (simplexSet_mem _ _).mp x.property
    obtain ⟨v, hv⟩ : ∃ v, 0 < x.val v := by
      by_contra! hn
      have h0 : ∑ v, x.val v = 0 := Finset.sum_eq_zero (fun v _ => le_antisymm (hn v) (hx.1 v))
      linarith [hx.2.1]
    obtain ⟨a, ha⟩ := gridPosWeight hv
    obtain ⟨b, hb⟩ := gridPosWeight (show 0 < y.val v from h ▸ hv)
    obtain ⟨k, l, hkl⟩ := (gridVertex_eq hm₀).mp ((he _ _ _ _).mp (ha.trans hb.symm))
    have hmatch (u : Fin n) (hu : 0 < x.val u) :
        gridDeck m k l (gridLiftLabel (lab := lab) s u).point =
          (gridLiftLabel (lab := lab) t u).point := by
      obtain ⟨c, hc⟩ := gridPosWeight hu
      obtain ⟨d, hd⟩ := gridPosWeight (show 0 < y.val u from h ▸ hu)
      obtain ⟨k', l', hkl'⟩ := (gridVertex_eq hm₀).mp ((he _ _ _ _).mp (hc.trans hd.symm))
      obtain ⟨rfl, rfl⟩ := gridDeck_unique hm' hkl hkl' (gridNodes_near s a c) (gridNodes_near t b d)
      have h₁ := gridLiftLabel_apply (hl s) c
      have h₂ := gridLiftLabel_apply (hl t) d
      rw [hc] at h₁
      rw [hd] at h₂
      rwa [h₁, h₂]
    have hsum := gridDeck_sum k l x.val hx.2.1 _ _ hmatch hx.1
    obtain ⟨hx₁, hx₂⟩ := gridPosition_labelSum (hl s) x
    obtain ⟨hy₁, hy₂⟩ := gridPosition_labelSum (hl t) y
    apply (gridSquare_quot_eq hm₀ (gridPosition_bounds s _) (gridPosition_bounds t _)).mpr
    refine ⟨k, l, ?_⟩
    have hh (z : ℝ × ℝ) : z = (z.1, z.2) := (Prod.eta z).symm
    rw [hh (gridPosition s _), hh (gridPosition t _), hx₁, hx₂, hy₁, hy₂, ← h]
    exact hsum


private theorem gridSquare_near {m : ℕ} (hm : 0 < m) (t : GridTriangle m) (w : GridWeight) (a : Fin 3) :
    dist (gridSquare m hm (gridPosition t w) (gridPosition_bounds t w))
      (gridSquare m hm (gridNode t a).point (gridNode_bounds t a)) ≤ 1 / (m : ℝ) := by
  have h := gridFrame_near t (stdGridPoint_box w) (stdNode_bounds a)
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdist (x y : ℝ) (h : |x - y| ≤ 1) : |x / m - y / m| ≤ 1 / (m : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right h hp.le
  rw [Prod.dist_eq, max_le_iff]
  simp only [Subtype.dist_eq, Real.dist_eq]
  exact ⟨hdist _ _ (by simpa only [gridPosition, gridNode, gridPlace_point] using h.1),
    hdist _ _ (by simpa only [gridPosition, gridNode, gridPlace_point] using h.2)⟩

private theorem gridParam_cover {m n : ℕ} (hm : 0 < m)
    (lab : GridTriangle m → Fin 3 → Fin n) (hl : ∀ t, Function.Injective (lab t)) :
    ∀ b : KleinBottle, ∃ t, ∃ z : simplexSet (gridFace lab t), gridParam hm (hl t) z = b := by
  intro b
  obtain ⟨z, rfl⟩ := squareQuot_isQuotientMap.surjective b
  have hb : GridBounds m (gridScale m (squareVec z)) := by
    have h : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    obtain ⟨h₁, h₂⟩ := z.1.property
    obtain ⟨h₃, h₄⟩ := z.2.property
    exact ⟨mul_nonneg h h₁, mul_le_of_le_one_right h h₂, mul_nonneg h h₃, mul_le_of_le_one_right h h₄⟩
  obtain ⟨t, w, hw⟩ := gridPosition_cover hm hb
  refine ⟨t, extendWeight (hl t) w, congrArg squareQuot ?_⟩
  have h' (u : Square) : gridScale m (squareVec u) = gridScale m (squareVec z) → u = z := by
    intro hu
    have he := gridScale_injective (Nat.cast_pos.mpr hm).ne' hu
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  apply h'
  rw [gridScale_square, faceWeight_extend, hw]

private theorem existsGridBase (U : KleinBottle → Set KleinBottle)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : ∀ z : Square, ∃ b, squareQuot '' Metric.ball z δ ⊆ U b) :
    ∃ n k : ℕ, Nonempty (PrismBase n k U) := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (1 / δ))
  have hm₂ : 2 < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm : (2 : ℝ) < m)
  have hm₀ : 0 < m := by omega
  have hd : 1 / (m : ℝ) < δ := by
    have h := (div_lt_iff₀ hδ).mp ((le_max_right 2 _).trans_lt hm)
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hm₀)).mpr (by rwa [mul_comm])
  let V := Set.range (fun u : GridTriangle m × Fin 3 => gridVertex hm₀ u.1 u.2)
  letI : Fintype V := (Set.finite_range _).fintype
  let ve : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let te : GridTriangle m ≃ Fin (Fintype.card (GridTriangle m)) := Fintype.equivFin _
  let lab (t : GridTriangle m) (v : Fin 3) :=
    prismMiddle (ve ⟨gridVertex hm₀ t v, ⟨(t, v), rfl⟩⟩)
  have hmid : Function.Injective (prismMiddle (n := Fintype.card V)) := by
    intro a b h
    exact (prismIndex_middle a).symm.trans ((congrArg prismIndex h).trans (prismIndex_middle b))
  have he (s t : GridTriangle m) (a b : Fin 3) :
      lab s a = lab t b ↔ gridVertex hm₀ s a = gridVertex hm₀ t b := by
    exact (hmid.eq_iff.trans ve.injective.eq_iff).trans Subtype.ext_iff
  have hl (t : GridTriangle m) : Function.Injective (lab t) :=
    fun a b h => gridVertex_inj hm₂ t ((he _ _ _ _).mp h)
  let start (t : GridTriangle m) := gridSquare m hm₀ (gridNode t 0).point (gridNode_bounds t 0)
  choose c hc using fun t => hsmall (start t)
  refine ⟨Fintype.card V, Fintype.card (GridTriangle m), ⟨{
    face := fun i => gridFace lab (te.symm i)
    face_middle := ?_
    param := fun i => ⟨gridParam hm₀ (hl (te.symm i)), gridParam_continuous hm₀ _⟩
    cover := ?_
    overlap := fun i j => gridParam_overlap hm₂ lab hl he (te.symm i) (te.symm j)
    domain := fun i => c (te.symm i)
    in_domain := ?_ }⟩⟩
  · intro i v hv
    obtain ⟨a, rfl⟩ := gridFace_mem.mp hv
    exact congrArg prismMiddle (prismIndex_middle _)
  · intro b
    obtain ⟨t, z, hz⟩ := gridParam_cover hm₀ lab hl b
    obtain ⟨i, hi⟩ := te.symm.surjective t
    subst t
    exact ⟨i, z, hz⟩
  · intro i z
    apply hc (te.symm i)
    refine ⟨_, Metric.mem_ball.mpr ?_, rfl⟩
    exact (gridSquare_near hm₀ _ _ 0).trans_lt hd


private theorem existsHalfPrismAtlas {X : Type*} [TopologicalSpace X]
    (p : C(X, KleinBottle)) (C : KleinBottle → BundleIntervalChart p)
    (hcover : ∀ b, b ∈ (C b).base) (hlinear : ∀ a b, (C a).LinearOverlap (C b)) :
    ∃ (n k : ℕ) (A : HalfPrismAtlas X n (Fin k))
      (b : KleinBottle ≃ₜ Realization A.middleComplex),
      ∀ i (z : simplexSet (A.core i)), p (A.chart i (z, 0)) = b.symm (A.corePoint i z) := by
  obtain ⟨δ, hδ, hsmall⟩ := linearCharts_lebesgue C hcover
  obtain ⟨n, k, ⟨B⟩⟩ := existsGridBase _ δ hδ hsmall
  obtain ⟨A, b, hb⟩ := B.toHalfPrismAtlas hcover hlinear
  exact ⟨n * 3, k * 2, A, b, hb⟩

private theorem prismTriangulation {X : Type*} [TopologicalSpace X]
    (p : C(X, KleinBottle)) (hp : IsIntervalBundle p) :
    ∃ (n : ℕ) (K : FiniteComplex n) (V : Finset (Fin n)) (π : Fin n → Fin n)
      (e : X ≃ₜ Realization K) (b : KleinBottle ≃ₜ Realization (inducedComplex K V)),
      (∀ v ∉ V, π v ∈ V) ∧
      (∀ s ∈ K.faces, ∀ v ∈ s, v ∉ V →
        (∀ w ∈ s, w ∉ V → v ≤ w) → insert (π v) s ∈ K.faces) ∧
      (∀ x : Realization (inducedComplex K V), p (e.symm (inclusion (inducedSubset K V) x)) = b.symm x) := by
  letI := intervalBundle_t2 p hp
  obtain ⟨C, hcover, hlinear⟩ := linearBundleAtlas p hp
  obtain ⟨n, k, A, b, hb⟩ := existsHalfPrismAtlas p C hcover hlinear
  obtain ⟨e, hsection⟩ := A.markedMiddle p b hb
  exact ⟨n, A.complex, A.middle, A.project, e.symm, b, A.project_outer,
    fun _ hs _ hv hvo hmin => A.domination hs hv hvo hmin, hsection⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_314975.main := by
  intro X _ p hp _
  obtain ⟨n, K, V, π, e, b, hπ, hdom, hsection⟩ := OMA.prismTriangulation p hp
  obtain ⟨h, r, hr, hhom⟩ := OMA.collapseSequenceRetraction (OMA.rankedCollapse K V π hπ hdom)
  let f : C(Realization K, Realization (OMA.inducedComplex K V)) :=
    ⟨fun x => b (p (e.symm x)), b.continuous.comp (p.continuous.comp e.symm.continuous)⟩
  have hf : f.comp (inclusion h) = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    change b (p (e.symm (inclusion (OMA.inducedSubset K V) x))) = x
    rw [hsection, b.apply_symm_apply]
  have hcomp := (ContinuousMap.Homotopic.refl f).comp hhom
  rw [← ContinuousMap.comp_assoc, hf, ContinuousMap.id_comp, ContinuousMap.comp_id] at hcomp
  exact ⟨n, K, OMA.inducedComplex K V, e, b, r, hr, hcomp.symm⟩
