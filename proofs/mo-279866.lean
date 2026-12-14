import OMAStatements.S_mo_279866

/-
Crux. Put Interval = OMA.S_mo_279866.UnitInterval and Index = ℕ → Equiv.Perm Interval.
For every f : ℝ → Index → Bool, the following two hypotheses
  (∀ (t : ℝ) (i : Index), HasCardinalLT {x : ℝ | f (x + t) i ≠ f x i} continuum.{0})
  (∀ (B : Set ℝ), MeasurableSet B → volume B ≠ 0 →
    ∀ (J : Set Index), J.Countable → ∀ (b : Index → Bool) (N : Set ℝ),
    HasCardinalLT N continuum.{0} → ∃ x ∈ B \ N, ∀ i ∈ J, f x i = b i)
imply
  ∃ (m : MeasurableSpace Interval) (lam : @Measure Interval m),
    OMA.S_mo_279866.IsLebesgueExtension m lam ∧
    OMA.S_mo_279866.IsTranslationInvariant m lam ∧
    ∀ (i : Index) (B : Set Interval),
      NullMeasurableSet (Subtype.val '' B) (volume : Measure ℝ) →
      @MeasurableSet Interval m {x | f x i = true} ∧
      lam ({x | f x i = true} ∩ B) = (1 / 2 : ENNReal) * lam B.
-/

namespace OMA.Mo279866

open Set Function Filter MeasureTheory ProbabilityTheory Cardinal Ordinal Order
open scoped ENNReal Pointwise

noncomputable section

abbrev Interval := OMA.S_mo_279866.UnitInterval
abbrev Index := ℕ → Equiv.Perm Interval

private abbrev Stage := (Cardinal.continuum.{0}).ord.ToType

open scoped Classical in
/- Orbits of the initial seeds under the allowed translations and permutations. -/
private def action (e : Stage ≃ ℝ) (i : Index) {a : Stage}
    (k : (Iic a ⊕ ℕ) × Bool) : Equiv.Perm ℝ :=
  let g : Equiv.Perm ℝ := Sum.elim (fun t : Iic a => Equiv.addRight (e t))
    (fun n => Equiv.Perm.subtypeCongr (i n) (Equiv.refl _)) k.1
  if k.2 then g else g.symm

private def layer (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (a : Stage) : Set ℝ :=
  range fun data : (Iic a × Bool) × List ((Iic a ⊕ ℕ) × Bool) =>
    data.2.foldr (fun k x => action e i k x)
      (if data.1.2 then w data.1.1 else e data.1.1)

private lemma layer_mono (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) :
    Monotone (layer e w i) := by
  intro a b hab x hx
  obtain ⟨⟨⟨j, jkind⟩, ks⟩, rfl⟩ := hx
  let inc : Iic a → Iic b := fun t => ⟨t, t.2.trans hab⟩
  let up : (Iic a ⊕ ℕ) × Bool → (Iic b ⊕ ℕ) × Bool :=
    fun k => (k.1.map inc id, k.2)
  refine ⟨⟨⟨inc j, jkind⟩, ks.map up⟩, ?_⟩
  simp only [List.foldr_map]
  have h (k : (Iic a ⊕ ℕ) × Bool) : action e i (up k) = action e i k := by
    rcases k with ⟨k | k, j⟩ <;> rfl
  simp only [h]
  rfl

private lemma layer_seed (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (a : Stage) :
    e a ∈ layer e w i a ∧ w a ∈ layer e w i a := by
  constructor
  · exact ⟨(⟨⟨a, mem_Iic.mpr le_rfl⟩, false⟩, []), rfl⟩
  · exact ⟨(⟨⟨a, mem_Iic.mpr le_rfl⟩, true⟩, []), rfl⟩

private lemma layer_apply (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (a : Stage)
    (k : (Iic a ⊕ ℕ) × Bool) (x : ℝ) :
    action e i k x ∈ layer e w i a ↔ x ∈ layer e w i a := by
  have hforward (j : (Iic a ⊕ ℕ) × Bool) :
      ∀ y ∈ layer e w i a, action e i j y ∈ layer e w i a := by
    rintro y ⟨⟨seed, ks⟩, rfl⟩
    exact ⟨(seed, j :: ks), rfl⟩
  constructor
  · intro hx
    have h := hforward (k.1, !k.2) _ hx
    have heq : action e i (k.1, !k.2) = (action e i k).symm := by
      rcases k with ⟨v, j⟩
      cases j <;> rfl
    rwa [heq, Equiv.symm_apply_apply] at h
  · exact hforward k x

private lemma layer_card (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (a : Stage) :
    Cardinal.mk (layer e w i a) ≤ max aleph0 (Cardinal.mk (Iic a)) := by
  let c : Cardinal.{0} := max aleph0 (Cardinal.mk (Iic a))
  have hc : aleph0 ≤ c := le_max_left _ _
  refine Cardinal.mk_range_le.trans ?_
  simp only [Cardinal.mk_list_eq_max_mk_aleph0, Cardinal.mk_prod, Cardinal.mk_sum,
    Cardinal.lift_id, Cardinal.mk_nat, Cardinal.mk_bool]
  have h₂ : (2 : Cardinal) ≤ c := ((Cardinal.natCast_le_aleph0 : ((2 : ℕ) : Cardinal) ≤ aleph0)).trans hc
  apply Cardinal.mul_le_of_le hc
  · exact Cardinal.mul_le_of_le hc (le_max_right _ _) h₂
  · apply max_le _ hc
    exact Cardinal.mul_le_of_le hc (Cardinal.add_le_of_le hc (le_max_right _ _) hc) h₂

private def layerRank (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (x : ℝ) : Stage :=
  wellFounded_lt.min {a | x ∈ layer e w i a}
    ⟨e.symm x, by simpa using (layer_seed e w i (e.symm x)).1⟩

private lemma layerRank_le (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (x : ℝ) (a : Stage) :
    layerRank e w i x ≤ a ↔ x ∈ layer e w i a := by
  unfold layerRank
  constructor
  · intro h
    exact layer_mono e w i h (wellFounded_lt.min_mem {b : Stage | x ∈ layer e w i b} _)
  · intro h
    exact le_of_not_gt (wellFounded_lt.not_lt_min {b : Stage | x ∈ layer e w i b} (x := a) h)

private lemma layerRank_perm (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index)
    (n : ℕ) (x : Interval) :
    layerRank e w i (i n x : ℝ) = layerRank e w i x := by
  classical
  have h (a : Stage) : (i n x : ℝ) ∈ layer e w i a ↔ (x : ℝ) ∈ layer e w i a := by
    simpa [action, Equiv.Perm.subtypeCongr, Equiv.sumCompl_symm_apply_pos] using
      layer_apply e w i a (Sum.inr n, true) x
  apply le_antisymm
  · apply (layerRank_le ..).2
    exact (h _).2 ((layerRank_le ..).1 le_rfl)
  · apply (layerRank_le ..).2
    exact (h _).1 ((layerRank_le ..).1 le_rfl)

private lemma layerRank_add (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (t x : ℝ)
    (hx : x ∉ layer e w i (e.symm t)) :
    layerRank e w i (x + t) = layerRank e w i x := by
  have h (a : Stage) (ha : e.symm t ≤ a) :
      x + t ∈ layer e w i a ↔ x ∈ layer e w i a := by
    simpa [action] using layer_apply e w i a (Sum.inl ⟨e.symm t, ha⟩, true) x
  have hxt : x + t ∉ layer e w i (e.symm t) := mt (h _ le_rfl).1 hx
  have hrank : e.symm t ≤ layerRank e w i x :=
    (lt_of_not_ge (mt (layerRank_le ..).1 hx)).le
  have hrank' : e.symm t ≤ layerRank e w i (x + t) :=
    (lt_of_not_ge (mt (layerRank_le ..).1 hxt)).le
  apply le_antisymm
  · exact (layerRank_le ..).2 ((h _ hrank).2 ((layerRank_le ..).1 le_rfl))
  · exact (layerRank_le ..).2 ((h _ hrank').1 ((layerRank_le ..).1 le_rfl))

private lemma layer_lt_continuum (e : Stage ≃ ℝ) (w : Stage → ℝ) (i : Index) (a : Stage) :
    HasCardinalLT (layer e w i a) continuum.{0} := by
  rw [hasCardinalLT_iff_cardinal_mk_lt]
  refine (layer_card e w i a).trans_lt (max_lt_iff.mpr ⟨aleph0_lt_continuum, ?_⟩)
  simpa using Cardinal.mk_Iic_lt a (by simp) (by simpa using aleph0_le_continuum)


private abbrev Stages (c : Cardinal.{0}) := c.ord.ToType

private lemma stage_lt_iff {c : Cardinal.{0}} {x y : Stages c} :
    (x : Ordinal) < (y : Ordinal) ↔ x < y :=
  (Ordinal.ToType.mk.symm.lt_iff_lt)

private lemma stage_mk_lt {c : Cardinal.{0}} {x : Ordinal} (hx : x < c.ord) (y : Stages c) :
    Ordinal.ToType.mk ⟨x, hx⟩ < y ↔ x < (y : Ordinal) := by
  rw [← stage_lt_iff]
  change ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨x, hx⟩) : Iio c.ord) : Ordinal) < _ ↔ _
  rw [OrderIso.symm_apply_apply]

private lemma stage_lt_mk {c : Cardinal.{0}} {y : Ordinal} (hy : y < c.ord) (x : Stages c) :
    x < Ordinal.ToType.mk ⟨y, hy⟩ ↔ (x : Ordinal) < y := by
  rw [← stage_lt_iff]
  change _ < ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨y, hy⟩) : Iio c.ord) : Ordinal) ↔ _
  rw [OrderIso.symm_apply_apply]

private lemma stage_bound {c : Cardinal.{0}} (hc : c.IsRegular) {α : Type}
    (hα : Cardinal.mk α < c) (f : α → Stages c) :
    ∃ a : Stages c, ∀ i, f i < a := by
  let g : α → Ordinal := fun i => f i
  have hsup : (⨆ i, g i + 1) < c.ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof (by simpa [hc.cof_ord] using hα)
      (fun i => (f i).toOrd.2)
  exact ⟨Ordinal.ToType.mk ⟨_, hsup⟩, fun i =>
    (stage_lt_mk hsup _).2 (Ordinal.lt_iSup_add_one g i)⟩

private lemma stage_closed {c : Cardinal.{0}} (hc : c.IsRegular) (hω : aleph0 < c)
    (f : Stages c → Stages c) (b : Stages c) :
    ∃ a : Stages c, b < a ∧ ∀ u < a, f u < a := by
  have h (a : Stages c) : ∃ d : Stages c, a < d ∧ ∀ u ≤ a, f u < d := by
    obtain ⟨d, hd⟩ := stage_bound hc
      (by simpa using Cardinal.mk_Iic_lt a (by simp) (by simpa using hω.le))
      (fun u : Iic a => max a (f u))
    exact ⟨d, (le_max_left _ (f a)).trans_lt (hd ⟨a, mem_Iic.2 le_rfl⟩),
      fun u hu => (le_max_right a _).trans_lt (hd ⟨u, hu⟩)⟩
  choose next hnext hstep using h
  let seq : ℕ → Stages c := fun n => next^[n] b
  have hseq (n : ℕ) : seq (n + 1) = next (seq n) := by
    simp [seq, Function.iterate_succ_apply']
  let g : ℕ → Ordinal := fun n => seq n
  have hsup : (⨆ n, g n) < c.ord :=
    Ordinal.iSup_lt_of_lt_cof (by simpa [hc.cof_ord] using hω) (fun n => (seq n).toOrd.2)
  refine ⟨Ordinal.ToType.mk ⟨_, hsup⟩, (stage_lt_mk hsup _).2 ?_, fun u hu => ?_⟩
  · exact Ordinal.lt_iSup_iff.2 ⟨1, stage_lt_iff.2 (by simpa [seq] using hnext b)⟩
  · obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ((stage_lt_mk hsup u).1 hu)
    apply (stage_lt_mk hsup _).2
    refine (stage_lt_iff.2 ?_).trans_le (Ordinal.le_iSup g (n + 1))
    rw [hseq]
    exact hstep (seq n) u (stage_lt_iff.1 hn).le

/- The Ulam matrix provides a fiber meeting every closed unbounded set for each label. -/
private lemma local_schedule {c : Cardinal.{0}} (hc : aleph0 ≤ c) :
    ∃ label : Stages (Order.succ c) → Option (Stages (Order.succ c)),
      ∀ (k : Stages (Order.succ c)) (f : Stages (Order.succ c) → Stages (Order.succ c))
        (b : Stages (Order.succ c)),
        ∃ a, b < a ∧ (∀ u < a, f u < a) ∧ label a = some k := by
  classical
  let T := Stages (Order.succ c)
  let R := Stages c
  have hreg := Cardinal.isRegular_succ hc
  have hω : aleph0 < Order.succ c := hc.trans_lt (Order.lt_succ c)
  have hrow (a : T) : Nonempty (Iio a ↪ R) := by
    apply (Cardinal.le_def _ _).1
    rw [Cardinal.mk_ord_toType]
    exact Order.le_of_lt_succ (Cardinal.mk_Iio_toType_ord_lt a)
  let row (a : T) : Iio a ↪ R := Classical.choice (hrow a)
  have hgood (k : T) :
      ∃ j : R, ∀ f : T → T, ∃ (a : T) (ha : k < a),
        (∀ u < a, f u < a) ∧ row a ⟨k, ha⟩ = j := by
    by_contra! h
    choose f hf using h
    have hub (u : T) : ∃ d : T, ∀ j : R, f j u < d :=
      stage_bound hreg (by simpa [R] using Order.lt_succ c) (fun j : R => f j u)
    choose g hg using hub
    obtain ⟨a, ha, hag⟩ := stage_closed hreg hω g k
    let j := row a ⟨k, ha⟩
    exact hf j a ha (fun u hu => (hg u j).trans (hag u hu)) rfl
  choose j hj using hgood
  obtain ⟨r, hr⟩ := Cardinal.infinite_pigeonhole j (by simpa [T] using hω.le)
    (by simpa [T, R, hreg.cof_ord] using Order.lt_succ c)
  let e : T ≃ (j ⁻¹' {r} : Set T) := Classical.choice (Cardinal.eq.1 hr.symm)
  let P (a k : T) : Prop := ∃ h : (e k : T) < a, row a ⟨e k, h⟩ = r
  let label (a : T) : Option T := if h : ∃ k, P a k then some (Classical.choose h) else none
  refine ⟨label, fun k f b => ?_⟩
  obtain ⟨a, ha, haf, hcell⟩ := hj (e k) (fun u => max (f u) b)
  have hcell' : row a ⟨e k, ha⟩ = r := hcell.trans (e k).2
  have hex : ∃ k, P a k := ⟨k, ha, hcell'⟩
  refine ⟨a, (le_max_right _ _).trans_lt (haf _ ha), fun u hu =>
    (le_max_left _ _).trans_lt (haf u hu), ?_⟩
  simp only [label, dif_pos hex]
  congr 1
  obtain ⟨hk', hkcell⟩ := Classical.choose_spec hex
  apply e.injective
  apply Subtype.ext
  exact congrArg (fun x : Iio a => x.val) ((row a).injective (hkcell.trans hcell'.symm))


/- Countably many evaluation probes distinguish any prescribed countable family of indices. -/
private abbrev Probe := ℕ × Interval
private abbrev Code := (ℕ → Probe) × (ℕ → Option (ℕ → Interval))
private abbrev PositiveSets := {B : Set ℝ // MeasurableSet B ∧ volume B ≠ 0}

private def observe (d : ℕ → Probe) (i : Index) : ℕ → Interval :=
  fun n => i (d n).1 (d n).2

open scoped Classical in
private def reading (c : Code) (i : Index) : Bool :=
  if some (observe c.1 i) ∈ range c.2 then true else false

private lemma exists_code (J : Set Index) (hJ : J.Countable) (b : Index → Bool) :
    ∃ c : Code, ∀ i ∈ J, reading c i = b i := by
  classical
  have sep (ij : Index × Index) :
      ∃ q : Probe, ij.1 ≠ ij.2 → ij.1 q.1 q.2 ≠ ij.2 q.1 q.2 := by
    by_cases h : ij.1 = ij.2
    · exact ⟨(0, 0), by simp [h]⟩
    · have : ∃ n x, ij.1 n x ≠ ij.2 n x := by
        by_contra! heq
        exact h (funext fun n => Equiv.ext (heq n))
      obtain ⟨n, x, hnx⟩ := this
      exact ⟨(n, x), fun _ => hnx⟩
  choose probe hp using sep
  obtain ⟨d, hd⟩ := countable_iff_exists_subset_range.mp ((hJ.prod hJ).image probe)
  have hinj : InjOn (observe d) J := by
    intro i hi j hj heq
    by_contra hne
    obtain ⟨n, hn⟩ := hd ⟨(i, j), ⟨hi, hj⟩, rfl⟩
    exact hp (i, j) hne (by simpa [observe, hn] using congrFun heq n)
  let Y : Set (Option (ℕ → Interval)) :=
    insert none ((fun i => some (observe d i)) '' (J ∩ {i | b i = true}))
  have hY : Y.Countable := ((hJ.mono inter_subset_left).image _).insert _
  obtain ⟨u, hu⟩ := hY.exists_eq_range (show Y.Nonempty from ⟨none, mem_insert _ _⟩)
  refine ⟨(d, u), fun i hi => ?_⟩
  have hiff : some (observe d i) ∈ range u ↔ b i = true := by
    rw [← hu]
    constructor
    · intro h
      rcases (mem_insert_iff.1 h) with h | ⟨j, hj, heq⟩
      · cases h
      · have hji := hinj hj.1 hi (Option.some.inj heq)
        simpa [hji] using hj.2
    · intro h
      exact Or.inr ⟨i, ⟨hi, h⟩, rfl⟩
  simp only [reading, hiff]
  cases b i <;> simp

private lemma code_card : Cardinal.mk Code ≤ continuum.{0} := by
  have hI : Cardinal.mk Interval = continuum.{0} := Cardinal.mk_Icc_real zero_lt_one
  have hP : Cardinal.mk Probe ≤ continuum.{0} := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_nat, hI]
    exact Cardinal.mul_le_of_le aleph0_le_continuum aleph0_le_continuum le_rfl
  have hNI : Cardinal.mk (ℕ → Interval) = continuum.{0} := by
    simp [Cardinal.mk_arrow, hI, continuum_power_aleph0]
  have hO : Cardinal.mk (Option (ℕ → Interval)) ≤ continuum.{0} := by
    simp [Cardinal.mk_option, hNI, Cardinal.add_one_eq aleph0_le_continuum]
  have harrow (α : Type) (h : Cardinal.mk α ≤ continuum.{0}) :
      Cardinal.mk (ℕ → α) ≤ continuum.{0} := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    calc
      _ ≤ continuum.{0} ^ aleph0 := Cardinal.power_le_power_right h
      _ = _ := continuum_power_aleph0
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact Cardinal.mul_le_of_le aleph0_le_continuum (harrow _ hP) (harrow _ hO)

private lemma positiveSets_card : Cardinal.mk PositiveSets ≤ continuum.{0} := by
  let C := MeasurableSpace.countableGeneratingSet ℝ
  have hc : Cardinal.mk C ≤ continuum.{0} :=
    (Cardinal.le_aleph0_iff_set_countable.2 (MeasurableSpace.countable_countableGeneratingSet (α := ℝ))).trans
      aleph0_le_continuum
  refine (Cardinal.mk_subtype_mono (q := fun B : Set ℝ => MeasurableSet B) (fun _ h => h.1)).trans ?_
  rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := ℝ)]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum hc

private lemma positive_card (B : Set ℝ) (hB : MeasurableSet B) (hp : volume B ≠ 0) :
    continuum.{0} ≤ Cardinal.mk B := by
  have hn : B - B ∈ nhds (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume B hB (pos_iff_ne_zero.2 hp)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hn
  have hε' : -ε < ε := by linarith
  have hball : Cardinal.mk (Metric.ball (0 : ℝ) ε) = continuum.{0} := by
    rw [Real.ball_eq_Ioo]
    simpa using Cardinal.mk_Ioo_real hε'
  have hsurj : Surjective (fun xy : B × B => (⟨xy.1 - xy.2,
      Set.sub_mem_sub xy.1.2 xy.2.2⟩ : (B - B : Set ℝ))) := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, y, hy, h⟩ := Set.mem_sub.1 hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext h⟩
  have hprod : continuum.{0} ≤ Cardinal.mk B * Cardinal.mk B := calc
    continuum.{0} = Cardinal.mk (Metric.ball (0 : ℝ) ε) := hball.symm
    _ ≤ Cardinal.mk (B - B : Set ℝ) := Cardinal.mk_subtype_le_of_subset hsub
    _ ≤ Cardinal.mk (B × B) := Cardinal.mk_le_of_surjective hsurj
    _ = _ := by simp
  have : continuum.{0} ≤ max aleph0 (Cardinal.mk B) :=
    hprod.trans (Cardinal.mul_le_of_le (le_max_left _ _) (le_max_right _ _) (le_max_right _ _))
  exact (le_max_iff.1 this).resolve_left aleph0_lt_continuum.not_ge


private def stageIn {c : Cardinal.{0}} (a : Ordinal.{0}) (ha : a < c.ord) : Stages c :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma stageIn_ord {c : Cardinal.{0}} (a : Ordinal.{0}) (ha : a < c.ord) :
    ((stageIn a ha : Stages c) : Ordinal) = a := by
  change ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨a, ha⟩) : Iio c.ord) : Ordinal) = a
  rw [OrderIso.symm_apply_apply]

private def stageEmbed {c d : Cardinal.{0}} (h : c ≤ d) (a : Stages c) : Stages d :=
  stageIn (a : Ordinal) ((a.toOrd.2).trans_le (Cardinal.ord_le_ord.2 h))

private lemma stageEmbed_ord {c d : Cardinal.{0}} (h : c ≤ d) (a : Stages c) :
    (stageEmbed h a : Ordinal) = (a : Ordinal) :=
  stageIn_ord _ _

private lemma stageEmbed_lt {c d : Cardinal.{0}} (h : c ≤ d) (a b : Stages c) :
    stageEmbed h a < stageEmbed h b ↔ a < b := by
  rw [← stage_lt_iff, stageEmbed_ord, stageEmbed_ord, stage_lt_iff]

private lemma stageEmbed_injective {c d : Cardinal.{0}} (h : c ≤ d) :
    Injective (stageEmbed h) := by
  intro a b hab
  apply le_antisymm
  · exact le_of_not_gt (fun hh => (ne_of_lt ((stageEmbed_lt h b a).2 hh)) hab.symm)
  · exact le_of_not_gt (fun hh => (ne_of_lt ((stageEmbed_lt h a b).2 hh)) hab)

/- Successor cardinal blocks provide regular bounds even when the continuum is singular. -/
private def stageBlock (a : Stage) : Cardinal.{0} := max aleph0 (a : Ordinal).card

private lemma stageBlock_lt (a : Stage) : stageBlock a < continuum.{0} := by
  refine max_lt_iff.2 ⟨aleph0_lt_continuum, ?_⟩
  exact (Cardinal.lt_ord.1 a.toOrd.2)

private def blockSchedule {c : Cardinal.{0}} (h : aleph0 ≤ c) :
    Stages (Order.succ c) → Option (Stages (Order.succ c)) :=
  Classical.choose (local_schedule h)

private def globalLabel (a : Stage) : Option Stage :=
  let h : aleph0 ≤ stageBlock a := le_max_left _ _
  let u : Stages (Order.succ (stageBlock a)) :=
    stageIn (a : Ordinal) (Cardinal.card_le_iff.1 (le_max_right _ _))
  (blockSchedule h u).map (stageEmbed (Order.succ_le_of_lt (stageBlock_lt a)))

private lemma block_label {c : Cardinal.{0}} (hω : aleph0 ≤ c) (hc : c < continuum.{0})
    (u k : Stages (Order.succ c)) (hu : c.ord ≤ (u : Ordinal))
    (hl : blockSchedule hω u = some k) :
    globalLabel (stageEmbed (Order.succ_le_of_lt hc) u) =
      some (stageEmbed (Order.succ_le_of_lt hc) k) := by
  have hblock : stageBlock (stageEmbed (Order.succ_le_of_lt hc) u) = c := by
    unfold stageBlock
    rw [stageEmbed_ord]
    have hcard : (u : Ordinal).card = c := le_antisymm
      (Cardinal.card_le_iff.2 u.toOrd.2)
      (by simpa using Ordinal.card_le_card hu)
    rw [hcard, max_eq_right hω]
  let a := stageEmbed (Order.succ_le_of_lt hc) u
  have ha : (a : Ordinal) = (u : Ordinal) := stageEmbed_ord _ _
  have step (d : Cardinal.{0}) (hd : d = c) (h₁ : aleph0 ≤ d) (h₂ : d < continuum.{0})
      (h₃ : (a : Ordinal) < (Order.succ d).ord) :
      (blockSchedule h₁ (stageIn (a : Ordinal) h₃)).map (stageEmbed (Order.succ_le_of_lt h₂)) =
        some (stageEmbed (Order.succ_le_of_lt hc) k) := by
    subst d
    have he : (stageIn (a : Ordinal) h₃ : Stages (Order.succ c)) = u := by
      apply Ordinal.ToType.mk.symm.injective
      exact Subtype.ext ((stageIn_ord _ _).trans ha)
    rw [he, hl]
    rfl
  exact step _ hblock (le_max_left _ _) (stageBlock_lt _)
    (Cardinal.card_le_iff.1 (le_max_right _ _))

private lemma stageIic_card {c : Cardinal.{0}} (hc : c < continuum.{0})
    (hω : aleph0 ≤ c) (u : Stages (Order.succ c)) :
    Cardinal.mk (Iic (stageEmbed (Order.succ_le_of_lt hc) u)) ≤ c := by
  let h : Order.succ c ≤ continuum.{0} := Order.succ_le_of_lt hc
  have hmk (a : Iic (stageEmbed h u)) : (a.1 : Ordinal) < (Order.succ c).ord := by
    apply lt_of_le_of_lt _ (mem_Iio.1 u.toOrd.2)
    rw [← stageEmbed_ord h u]
    exact Ordinal.ToType.mk.symm.monotone a.2
  let g (a : Iic (stageEmbed h u)) : Iic u :=
    ⟨stageIn (a.1 : Ordinal) (hmk a), by
      apply mem_Iic.2
      apply le_of_not_gt
      intro hh
      rw [← stage_lt_iff, stageIn_ord, ← stageEmbed_ord h u, stage_lt_iff] at hh
      exact (not_lt_of_ge a.2) hh⟩
  have hg : Injective g := by
    intro a b hab
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    have hh := congrArg (fun x : Iic u => (x.1 : Ordinal)) hab
    simpa only [g, stageIn_ord] using hh
  have hcard : aleph0 ≤ Cardinal.mk (Stages (Order.succ c)) := by
    rw [Cardinal.mk_ord_toType]
    exact hω.trans (Order.le_succ c)
  apply (Cardinal.mk_le_of_injective hg).trans
  apply Order.le_of_lt_succ
  simpa only [Stages, Cardinal.mk_ord_toType] using
    Cardinal.mk_Iic_lt u (by simp) hcard


/- Choose an unused witness from the positive Borel set assigned to each stage. -/
private def witnessChoice (B : Stage → Set ℝ) (hB : ∀ a, continuum.{0} ≤ Cardinal.mk (B a))
    (a : Stage) (prev : ∀ b : Stage, b < a → ℝ) : ℝ :=
  Classical.choose (show ∃ x ∈ B a, x ∉ range (fun b : Iio a => prev b b.2) from by
    by_contra! h
    have hc : Cardinal.mk (range (fun b : Iio a => prev b b.2)) < continuum.{0} :=
      Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_toType_ord_lt a)
    exact hc.not_ge ((hB a).trans (Cardinal.mk_subtype_le_of_subset h)))

private def witnesses (B : Stage → Set ℝ) (hB : ∀ a, continuum.{0} ≤ Cardinal.mk (B a)) :
    Stage → ℝ :=
  wellFounded_lt.fix (witnessChoice B hB)

private lemma witnesses_spec (B : Stage → Set ℝ)
    (hB : ∀ a, continuum.{0} ≤ Cardinal.mk (B a)) (a : Stage) :
    witnesses B hB a ∈ B a ∧ ∀ b < a, witnesses B hB a ≠ witnesses B hB b := by
  have hfix : witnesses B hB a = witnessChoice B hB a (fun b _ => witnesses B hB b) :=
    wellFounded_lt.fix_eq (witnessChoice B hB) a
  rw [hfix]
  have h := Classical.choose_spec (show ∃ x ∈ B a,
      x ∉ range (fun b : Iio a => witnesses B hB b) from by
    by_contra! hh
    have hc : Cardinal.mk (range (fun b : Iio a => witnesses B hB b)) < continuum.{0} :=
      Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_toType_ord_lt a)
    exact hc.not_ge ((hB a).trans (Cardinal.mk_subtype_le_of_subset hh)))
  change witnessChoice B hB a (fun b _ => witnesses B hB b) ∈ B a ∧
    witnessChoice B hB a (fun b _ => witnesses B hB b) ∉
      range (fun b : Iio a => witnesses B hB b) at h
  exact ⟨h.1, fun b hb he => h.2 ⟨⟨b, hb⟩, show _ = _ from he.symm⟩⟩

private lemma rank_schedule (e : Stage ≃ ℝ) (w : Stage → ℝ) (hi : Injective w)
    (k : Stage) (J : Set Index) (hJ : J.Countable) (N : Set ℝ)
    (hN : HasCardinalLT N continuum.{0}) :
    ∃ a : Stage, globalLabel a = some k ∧ w a ∉ N ∧
      ∀ i ∈ J, layerRank e w i (w a) = a := by
  classical
  let c : Cardinal.{0} := max (stageBlock k) (Cardinal.mk N)
  have hω : aleph0 ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc : c < continuum.{0} := max_lt_iff.2
    ⟨stageBlock_lt k, (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hN⟩
  let T := Stages (Order.succ c)
  let h := Order.succ_le_of_lt hc
  let emb : T → Stage := stageEmbed h
  have he : Injective emb := stageEmbed_injective h
  have hreg := Cardinal.isRegular_succ hω
  letI : Fact (Order.succ c).IsRegular := ⟨hreg⟩
  let k' : T := stageIn (k : Ordinal) (Cardinal.card_le_iff.1
    ((le_max_right aleph0 _).trans (le_max_left _ _)))
  have hk' : emb k' = k := by
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simp only [emb, stageEmbed_ord, k', stageIn_ord]
  have hbad (u : T) : HasCardinalLT (⋃ i : J, layer e w i (emb u)) (Order.succ c) := by
    apply hasCardinalLT_iUnion (fun i : J => layer e w i (emb u))
    · rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact (Cardinal.le_aleph0_iff_set_countable.2 hJ).trans_lt (hω.trans_lt (Order.lt_succ c))
    · intro i
      rw [hasCardinalLT_iff_cardinal_mk_lt]
      exact ((layer_card e w i (emb u)).trans (max_le hω (stageIic_card hc hω u))).trans_lt
        (Order.lt_succ c)
  have bound (S : Set ℝ) (hS : HasCardinalLT S (Order.succ c)) :
      ∃ v : T, ∀ u : T, w (emb u) ∈ S → u < v := by
    let P := (w ∘ emb) ⁻¹' S
    have hp : HasCardinalLT P (Order.succ c) :=
      hS.of_injective (fun u : P => ⟨w (emb u.1), u.2⟩)
        (fun a b hab => Subtype.ext ((hi.comp he) (congrArg (fun s : S => s.val) hab)))
    obtain ⟨v, hv⟩ := stage_bound hreg ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hp)
      (fun u : P => u.1)
    exact ⟨v, fun u hu => hv ⟨u, hu⟩⟩
  obtain ⟨b, hb⟩ := bound N ((hasCardinalLT_iff_cardinal_mk_lt _ _).2
    ((le_max_right _ _).trans_lt (Order.lt_succ c)))
  choose g hg using fun u => bound _ (hbad u)
  let init : T := stageIn c.ord (Cardinal.ord_lt_ord.2 (Order.lt_succ c))
  obtain ⟨a, ha, hga, hla⟩ :=
    Classical.choose_spec (local_schedule hω) k' g (max b init)
  have hainit : c.ord ≤ (a : Ordinal) := by
    have hlt := stage_lt_iff.2 ((le_max_right b init).trans_lt ha)
    simpa only [init, stageIn_ord] using hlt.le
  refine ⟨emb a, (block_label hω hc a k' hainit hla).trans (congrArg some hk'), ?_, ?_⟩
  · exact fun hN => (not_lt_of_ge ((le_max_left b init).trans ha.le)) (hb a hN)
  · intro i hj
    have hle : layerRank e w i (w (emb a)) ≤ emb a :=
      (layerRank_le ..).2 (layer_seed e w i (emb a)).2
    apply hle.antisymm
    by_contra! hh
    have hord := stage_lt_iff.2 hh
    rw [show (emb a : Ordinal) = (a : Ordinal) from stageEmbed_ord h a] at hord
    let r := layerRank e w i (w (emb a))
    let u : T := stageIn (r : Ordinal) (hord.trans (mem_Iio.1 a.toOrd.2))
    have hu : u < a := by rw [← stage_lt_iff, stageIn_ord]; exact hord
    have hur : emb u = r := by
      apply Ordinal.ToType.mk.symm.injective
      apply Subtype.ext
      simp only [emb, stageEmbed_ord, u, stageIn_ord]
    have hm : w (emb a) ∈ ⋃ j : J, layer e w j (emb u) :=
      mem_iUnion.2 ⟨⟨i, hj⟩, by rw [hur]; exact (layerRank_le ..).1 le_rfl⟩
    exact (lt_irrefl a) ((hg u a hm).trans (hga u hu))

private lemma coloring_exists :
    ∃ f : ℝ → Index → Bool,
      (∀ (i : Index) (n : ℕ) (x : Interval), f ((i n x : Interval) : ℝ) i = f x i) ∧
      (∀ (t : ℝ) (i : Index), HasCardinalLT {x : ℝ | f (x + t) i ≠ f x i} continuum.{0}) ∧
      (∀ (B : Set ℝ), MeasurableSet B → volume B ≠ 0 →
        ∀ (J : Set Index), J.Countable → ∀ (b : Index → Bool) (N : Set ℝ),
        HasCardinalLT N continuum.{0} → ∃ x ∈ B \ N, ∀ i ∈ J, f x i = b i) := by
  classical
  have hc : Cardinal.mk (PositiveSets × Code) ≤ Cardinal.mk Stage := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le aleph0_le_continuum positiveSets_card code_card
  let enc : PositiveSets × Code ↪ Stage := Classical.choice ((Cardinal.le_def _ _).1 hc)
  letI : Nonempty (PositiveSets × Code) :=
    ⟨⟨⟨univ, MeasurableSet.univ, by simp⟩, (fun _ => (0, 0), fun _ => none)⟩⟩
  let dec : Stage → PositiveSets × Code := Function.invFun enc
  have hdec := Function.leftInverse_invFun enc.injective
  let e : Stage ≃ ℝ := Classical.choice (Cardinal.eq.1 (by rw [Cardinal.mk_ord_toType, Cardinal.mk_real]))
  let B (a : Stage) : Set ℝ := ((dec ((globalLabel a).getD a)).1 : Set ℝ)
  have hB (a : Stage) : continuum.{0} ≤ Cardinal.mk (B a) :=
    positive_card _ (dec ((globalLabel a).getD a)).1.2.1 (dec ((globalLabel a).getD a)).1.2.2
  let w := witnesses B hB
  have hi : Injective w := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((witnesses_spec B hB b).2 a h hab.symm)
    · exact h
    · exact False.elim ((witnesses_spec B hB a).2 b h hab)
  let f (x : ℝ) (i : Index) : Bool :=
    let a := layerRank e w i x
    reading (dec ((globalLabel a).getD a)).2 i
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i n x
    simp only [f, layerRank_perm]
  · intro t i
    refine (layer_lt_continuum e w i (e.symm t)).of_injective
      (Set.inclusion (fun x hx => ?_)) (Set.inclusion_injective _)
    by_contra hh
    exact hx (by simp only [f, layerRank_add e w i t x hh])
  · intro P hP hp J hJ b N hN
    obtain ⟨code, hcode⟩ := exists_code J hJ b
    let q : PositiveSets × Code := (⟨P, hP, hp⟩, code)
    obtain ⟨a, hlabel, hav, hrank⟩ := rank_schedule e w hi (enc q) J hJ N hN
    have hq : dec ((globalLabel a).getD a) = q := by simpa only [hlabel, Option.getD_some, dec] using hdec q
    have hm := (witnesses_spec B hB a).1
    change w a ∈ B a at hm
    rw [show B a = P by simp only [B, hq]; rfl] at hm
    refine ⟨w a, ⟨hm, hav⟩, fun i hj => ?_⟩
    simpa only [f, hrank i hj, hq] using hcode i hj


/- Almost every sample contains any fixed permutation among its defining invariances. -/
private def sampleNull (sample : Index → Set Interval) (s : Set (Set Interval)) : Prop :=
  ∃ C : Set (Equiv.Perm Interval), C.Countable ∧
    ∀ i : Index, C ⊆ range i → sample i ∉ s

private lemma sampleNull_mono {sample : Index → Set Interval} {s t : Set (Set Interval)}
    (h : sampleNull sample t) (hst : s ⊆ t) : sampleNull sample s := by
  obtain ⟨C, hC, hi⟩ := h
  exact ⟨C, hC, fun i h => fun hs => hi i h (hst hs)⟩

private lemma sampleNull_iUnion (sample : Index → Set Interval) (s : ℕ → Set (Set Interval))
    (h : ∀ n, sampleNull sample (s n)) : sampleNull sample (⋃ n, s n) := by
  choose C hC hi using h
  refine ⟨⋃ n, C n, countable_iUnion hC, fun i hcov hmem => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  exact hi n i ((subset_iUnion C n).trans hcov) hn

private lemma sampleNull_not_univ (sample : Index → Set Interval) :
    ¬sampleNull sample univ := by
  rintro ⟨C, hC, h⟩
  obtain ⟨i, hi⟩ := countable_iff_exists_subset_range.mp hC
  exact h i hi (mem_univ _)

open scoped Classical in
private def sampleOuter (sample : Index → Set Interval) : OuterMeasure (Set Interval) where
  measureOf s := if sampleNull sample s then 0 else 1
  empty := by
    classical
    have h : sampleNull sample ∅ := ⟨∅, countable_empty, by simp⟩
    simp [h]
  mono := by
    classical
    intro s t hst
    by_cases h : sampleNull sample t
    · simp [h, sampleNull_mono h hst]
    · simp only [h, if_false]
      split <;> simp_all
  iUnion_nat := by
    classical
    intro s _
    by_cases h : ∀ n, sampleNull sample (s n)
    · simp [h, sampleNull_iUnion sample s h]
    · push Not at h
      obtain ⟨n, hn⟩ := h
      refine le_trans ?_ (ENNReal.le_tsum n)
      simp only [hn, if_false]
      split <;> simp_all

private def sampleMeasure (sample : Index → Set Interval) :
    @Measure (Set Interval) (sampleOuter sample).caratheodory :=
  @OuterMeasure.toMeasure _ (sampleOuter sample).caratheodory (sampleOuter sample) le_rfl

private lemma sampleMeasure_univ (sample : Index → Set Interval) :
    sampleMeasure sample univ = 1 := by
  classical
  letI := (sampleOuter sample).caratheodory
  rw [sampleMeasure, toMeasure_apply _ _ MeasurableSet.univ]
  change (if sampleNull sample univ then 0 else 1) = 1
  simp [sampleNull_not_univ]

private lemma sampleMeasure_ae (sample : Index → Set Interval) (p : Set Interval → Prop)
    (pi : Equiv.Perm Interval) (h : ∀ i : Index, pi ∈ range i → p (sample i)) :
    ∀ᵐ A ∂sampleMeasure sample, p A := by
  classical
  have hn : sampleNull sample {A | ¬p A} := by
    refine ⟨{pi}, countable_singleton _, fun i hi => ?_⟩
    exact not_not_intro (h i (hi (mem_singleton _)))
  have hzero (s : Set (Set Interval)) (hs : sampleNull sample s) :
      sampleOuter sample s = 0 := by
    change (if sampleNull sample s then 0 else 1) = 0
    simp [hs]
  have hm : @MeasurableSet _ (sampleOuter sample).caratheodory {A | ¬p A} := by
    change (sampleOuter sample).IsCaratheodory _
    intro t
    rw [hzero _ (sampleNull_mono hn inter_subset_right), zero_add]
    apply le_antisymm
    · simpa only [hzero _ (sampleNull_mono hn inter_subset_right), zero_add] using
        measure_le_inter_add_sdiff (sampleOuter sample) t {A | ¬p A}
    · exact measure_mono sdiff_subset
  letI := (sampleOuter sample).caratheodory
  rw [ae_iff, sampleMeasure, toMeasure_apply _ _ hm, hzero _ hn]

private abbrev Bits := Index → Bool
private abbrev Space := ℝ × Bits
private abbrev SmallSet (s : Set ℝ) := HasCardinalLT s continuum.{0}

private lemma small_empty : SmallSet ∅ :=
  hasCardinalLT_of_finite _ _ aleph0_le_continuum

private lemma small_mono {s t : Set ℝ} (ht : SmallSet t) (h : s ⊆ t) : SmallSet s :=
  ht.of_injective (Set.inclusion h) (Set.inclusion_injective h)

private lemma small_iUnion {s : ℕ → Set ℝ} (h : ∀ n, SmallSet (s n)) :
    SmallSet (⋃ n, s n) := by
  simp only [SmallSet, hasCardinalLT_iff_cardinal_mk_lt] at h ⊢
  have hcof : aleph0 < (continuum.{0}).ord.cof := by
    rw [← two_power_aleph0]
    exact lt_cof_ord_power le_rfl (by norm_num)
  refine (Cardinal.mk_iUnion_le s).trans_lt (Cardinal.mul_lt_of_lt aleph0_le_continuum ?_ ?_)
  · simpa using aleph0_lt_continuum
  · refine Cardinal.iSup_lt_of_lt_cof_ord (by simpa using hcof) h

/- Measurable product events use only countably many bit coordinates. -/
private def supportSpace : MeasurableSpace Space where
  MeasurableSet' D := ∃ J : Set Index, J.Countable ∧
    ∀ (x : ℝ) (a b : Bits), (∀ i ∈ J, a i = b i) → ((x, a) ∈ D ↔ (x, b) ∈ D)
  measurableSet_empty := ⟨∅, countable_empty, by simp⟩
  measurableSet_compl := by
    rintro D ⟨J, hJ, hD⟩
    exact ⟨J, hJ, fun x a b h => not_congr (hD x a b h)⟩
  measurableSet_iUnion := by
    intro D hD
    choose J hJ h using hD
    refine ⟨⋃ n, J n, countable_iUnion hJ, fun x a b hab => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n => h n x a b (fun i hi => hab i (mem_iUnion.2 ⟨n, hi⟩))

private lemma product_support {D : Set Space} (hD : MeasurableSet D) :
    ∃ J : Set Index, J.Countable ∧
      ∀ (x : ℝ) (a b : Bits), (∀ i ∈ J, a i = b i) → ((x, a) ∈ D ↔ (x, b) ∈ D) := by
  suffices (inferInstance : MeasurableSpace Space) ≤ supportSpace from this _ hD
  change MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ) ⊔
    MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace Bits) ≤ _
  refine sup_le ?_ ?_
  · rintro _ ⟨D, _, rfl⟩
    exact ⟨∅, countable_empty, fun _ _ _ _ => Iff.rfl⟩
  · change MeasurableSpace.comap Prod.snd (⨆ i : Index,
      MeasurableSpace.comap (Function.eval i) (inferInstance : MeasurableSpace Bool)) ≤ _
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro i
    rw [MeasurableSpace.comap_comp]
    rintro _ ⟨D, _, rfl⟩
    refine ⟨{i}, countable_singleton _, fun x a b hab => ?_⟩
    change a i ∈ D ↔ b i ∈ D
    rw [hab i (mem_singleton _)]

private def coin : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

private def coins : Measure Bits := Measure.infinitePi (fun _ => coin)
private instance : IsProbabilityMeasure coins := by
  unfold coins
  infer_instance

private def productLaw : Measure Space := (volume : Measure ℝ).prod coins

private def graph (f : ℝ → Bits) (x : ℝ) : Space := (x, f x)

private lemma graph_thick (f : ℝ → Bits)
    (hw : ∀ (B : Set ℝ), MeasurableSet B → volume B ≠ 0 →
      ∀ (J : Set Index), J.Countable → ∀ (b : Bits) (N : Set ℝ),
      SmallSet N → ∃ x ∈ B \ N, ∀ i ∈ J, f x i = b i)
    {D : Set Space} (hD : MeasurableSet D) (hp : productLaw D ≠ 0)
    {N : Set ℝ} (hN : SmallSet N) :
    ∃ x ∈ Nᶜ, graph f x ∈ D := by
  obtain ⟨J, hJ, hcount⟩ := product_support hD
  have hpos : ∃ b : Bits, volume ((fun x : ℝ => (x, b)) ⁻¹' D) ≠ 0 := by
    by_contra! h
    apply hp
    rw [productLaw, Measure.prod_apply_symm hD]
    simp [h]
  obtain ⟨b, hb⟩ := hpos
  obtain ⟨x, hx, h⟩ := hw _ (hD.preimage (by fun_prop)) hb J hJ b N hN
  exact ⟨x, hx.2, (hcount x (f x) b h).2 hx.1⟩

private abbrev Thick (f : ℝ → Bits) : Prop :=
  ∀ (B : Set ℝ), MeasurableSet B → volume B ≠ 0 →
    ∀ (J : Set Index), J.Countable → ∀ (b : Bits) (N : Set ℝ),
    SmallSet N → ∃ x ∈ B \ N, ∀ i ∈ J, f x i = b i

private lemma small_union {S T : Set ℝ} (hS : SmallSet S) (hT : SmallSet T) :
    SmallSet (S ∪ T) := by
  classical
  refine small_mono (small_iUnion (s := fun n => if n = 0 then S else T)
    (fun n => by split <;> assumption)) ?_
  rintro x (hx | hx)
  · exact mem_iUnion.2 ⟨0, by simpa⟩
  · exact mem_iUnion.2 ⟨1, by simpa⟩

/- Trace a product event along the graph, allowing an exceptional set smaller than the continuum. -/
private def Represents (f : ℝ → Bits) (A : Set ℝ) (D : Set Space) : Prop :=
  MeasurableSet D ∧ ∃ N : Set ℝ, SmallSet N ∧ ∀ x ∉ N, x ∈ A ↔ graph f x ∈ D

private def traceSpace (f : ℝ → Bits) : MeasurableSpace ℝ where
  MeasurableSet' A := ∃ D, Represents f A D
  measurableSet_empty := ⟨∅, MeasurableSet.empty, ∅, small_empty, fun _ _ => Iff.rfl⟩
  measurableSet_compl := by
    rintro A ⟨D, hD, N, hN, he⟩
    exact ⟨Dᶜ, hD.compl, N, hN, fun x hx => not_congr (he x hx)⟩
  measurableSet_iUnion := by
    intro A hA
    have hRep : ∀ n, ∃ D, Represents f (A n) D := hA
    choose D hD using hRep
    choose N hN he using fun n => (hD n).2
    refine ⟨⋃ n, D n, MeasurableSet.iUnion (fun n => (hD n).1), ⋃ n, N n, small_iUnion hN,
      fun x hx => ?_⟩
    simp only [mem_iUnion] at hx ⊢
    exact exists_congr (fun n => he n x fun hn => hx ⟨n, hn⟩)

/- Two representatives of the same real set agree almost everywhere in the product. -/
private lemma rep_ae {f : ℝ → Bits} (hw : Thick f) {A : Set ℝ} {D E : Set Space}
    (hD : Represents f A D) (hE : Represents f A E) : D =ᵐ[productLaw] E := by
  obtain ⟨hD, N, hN, eD⟩ := hD
  obtain ⟨hE, M, hM, eE⟩ := hE
  have hzero {U V : Set Space} (hU : MeasurableSet U) (hV : MeasurableSet V)
      (he : ∀ x ∉ N ∪ M, graph f x ∈ U → graph f x ∈ V) : productLaw (U \ V) = 0 := by
    by_contra hh
    obtain ⟨x, hx, hx'⟩ := graph_thick f hw (hU.diff hV) hh (small_union hN hM)
    exact hx'.2 (he x hx hx'.1)
  apply ae_eq_set.2
  exact ⟨hzero hD hE (fun x hx h => (eE x (fun hh => hx (Or.inr hh))).1
    ((eD x (fun hh => hx (Or.inl hh))).2 h)),
    hzero hE hD (fun x hx h => (eD x (fun hh => hx (Or.inl hh))).1
    ((eE x (fun hh => hx (Or.inr hh))).2 h))⟩

private def traceValue (f : ℝ → Bits) (A : Set ℝ) (h : @MeasurableSet ℝ (traceSpace f) A) :
    ℝ≥0∞ :=
  productLaw (Classical.choose h)

private lemma traceValue_eq {f : ℝ → Bits} (hw : Thick f) {A : Set ℝ} {D : Set Space}
    (h : @MeasurableSet ℝ (traceSpace f) A) (hD : Represents f A D) :
    traceValue f A h = productLaw D :=
  measure_congr (rep_ae hw (Classical.choose_spec h) hD)

private def traceMeasure (f : ℝ → Bits) (hw : Thick f) : @Measure ℝ (traceSpace f) := by
  refine @Measure.ofMeasurable ℝ (traceSpace f) (traceValue f) ?_ ?_
  · have h : Represents f ∅ ∅ := ⟨MeasurableSet.empty, ∅, small_empty, fun _ _ => Iff.rfl⟩
    exact (traceValue_eq hw _ h).trans measure_empty
  · intro A hA hdis
    have hRep : ∀ n, ∃ D, Represents f (A n) D := hA
    choose D hD using hRep
    choose N hN he using fun n => (hD n).2
    have hU : Represents f (⋃ n, A n) (⋃ n, D n) := by
      refine ⟨MeasurableSet.iUnion (fun n => (hD n).1), ⋃ n, N n, small_iUnion hN, fun x hx => ?_⟩
      simp only [mem_iUnion] at hx ⊢
      exact exists_congr (fun n => he n x fun hn => hx ⟨n, hn⟩)
    have hp : Pairwise (AEDisjoint productLaw on D) := by
      intro i j hij
      change productLaw (D i ∩ D j) = 0
      by_contra hn
      obtain ⟨x, hx, hi, hj⟩ := graph_thick f hw ((hD i).1.inter (hD j).1)
        hn (small_union (hN i) (hN j))
      exact Set.disjoint_left.1 (hdis hij)
        ((he i x (fun h => hx (Or.inl h))).2 hi)
        ((he j x (fun h => hx (Or.inr h))).2 hj)
    rw [traceValue_eq hw _ hU, measure_iUnion₀ hp (fun n => (hD n).1.nullMeasurableSet)]
    exact tsum_congr (fun n => (traceValue_eq hw _ (hD n)).symm)

private lemma traceMeasure_eq {f : ℝ → Bits} (hw : Thick f) {A : Set ℝ} {D : Set Space}
    (hD : Represents f A D) : traceMeasure f hw A = productLaw D := by
  have h : @MeasurableSet ℝ (traceSpace f) A := ⟨D, hD⟩
  unfold traceMeasure
  exact (@Measure.ofMeasurable_apply ℝ (traceSpace f) _ _ _ _ h).trans (traceValue_eq hw h hD)


private lemma small_preimage {S : Set ℝ} (hS : SmallSet S) {u : ℝ → ℝ} (hu : Injective u) :
    SmallSet (u ⁻¹' S) :=
  hS.of_injective (fun x : u ⁻¹' S => (⟨u x.1, x.2⟩ : S))
    (fun _ _ h => Subtype.ext (hu (congrArg (fun y : S => y.val) h)))

private def translate (t : ℝ) (x : ℝ) : ℝ := x + t

private def productTranslate (t : ℝ) (v : Space) : Space := (translate t v.1, v.2)

private lemma productTranslate_measurable (t : ℝ) : Measurable (productTranslate t) := by
  unfold productTranslate translate
  fun_prop

private lemma productTranslate_value (t : ℝ) {D : Set Space} (hD : MeasurableSet D) :
    productLaw (productTranslate t ⁻¹' D) = productLaw D := by
  rw [productLaw, Measure.prod_apply_symm (hD.preimage (productTranslate_measurable t)),
    Measure.prod_apply_symm hD]
  congr with b
  change volume (translate t ⁻¹' ((fun x : ℝ => (x, b)) ⁻¹' D)) = _
  exact measure_preimage_add_right volume t _

private abbrev AlmostInvariant (f : ℝ → Bits) : Prop :=
  ∀ (t : ℝ) (i : Index), SmallSet {x : ℝ | f (x + t) i ≠ f x i}

private lemma rep_translate {f : ℝ → Bits} (ht : AlmostInvariant f) (t : ℝ)
    {A : Set ℝ} {D : Set Space} (hA : Represents f A D) :
    Represents f (translate t ⁻¹' A) (productTranslate t ⁻¹' D) := by
  obtain ⟨hD, N, hN, he⟩ := hA
  obtain ⟨J, hJ, hDJ⟩ := product_support hD
  obtain ⟨d, hd⟩ := countable_iff_exists_subset_range.1 hJ
  let E := ⋃ n : ℕ, {x : ℝ | f (x + t) (d n) ≠ f x (d n)}
  refine ⟨hD.preimage (productTranslate_measurable t), (translate t ⁻¹' N) ∪ E,
    small_union (small_preimage hN (Equiv.addRight t).injective)
      (small_iUnion (fun n => ht t (d n))), fun x hx => ?_⟩
  have hbits (i : Index) (hi : i ∈ J) : f (x + t) i = f x i := by
    obtain ⟨n, rfl⟩ := hd hi
    by_contra hh
    exact hx (Or.inr (mem_iUnion.2 ⟨n, hh⟩))
  exact (he (translate t x) (fun hh => hx (Or.inl hh))).trans (hDJ (x + t) _ _ hbits)

private lemma trace_preserving {f : ℝ → Bits} (hw : Thick f) (ht : AlmostInvariant f) (t : ℝ) :
    @MeasurePreserving ℝ ℝ (traceSpace f) (traceSpace f) (translate t)
      (traceMeasure f hw) (traceMeasure f hw) := by
  letI : MeasurableSpace ℝ := traceSpace f
  have hm : Measurable (translate t) := by
    rintro A ⟨D, hD⟩
    exact ⟨_, rep_translate ht t hD⟩
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  obtain ⟨D, hD⟩ := hA
  calc
    (traceMeasure f hw).map (translate t) A = traceMeasure f hw (translate t ⁻¹' A) :=
      Measure.map_apply hm ⟨D, hD⟩
    _ = productLaw (productTranslate t ⁻¹' D) := traceMeasure_eq hw (rep_translate ht t hD)
    _ = productLaw D := productTranslate_value t hD.1
    _ = traceMeasure f hw A := (traceMeasure_eq hw hD).symm

private lemma trace_borel {f : ℝ → Bits} (hw : Thick f) {B : Set ℝ} (hB : MeasurableSet B) :
    @MeasurableSet ℝ (traceSpace f) B ∧ traceMeasure f hw B = volume B := by
  have h : Represents f B (B ×ˢ (univ : Set Bits)) := by
    refine ⟨hB.prod MeasurableSet.univ, ∅, small_empty, fun x _ => ?_⟩
    simp [graph]
  refine ⟨⟨_, h⟩, (traceMeasure_eq hw h).trans ?_⟩
  simp [productLaw, Measure.prod_prod]

private lemma trace_lebesgue {f : ℝ → Bits} (hw : Thick f)
    {B : Set ℝ} (hB : NullMeasurableSet B (volume : Measure ℝ)) :
    @NullMeasurableSet ℝ (traceSpace f) B (traceMeasure f hw) ∧ traceMeasure f hw B = volume B := by
  obtain ⟨S, hS, hSB⟩ := hB
  let N := toMeasurable volume ((B \ S) ∪ (S \ B))
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hn : volume N = 0 := by
    rw [measure_toMeasurable]
    exact measure_union_null (ae_eq_set.1 hSB).1 (ae_eq_set.1 hSB).2
  have hnull : traceMeasure f hw N = 0 := (trace_borel hw hN).2.trans hn
  have he : B =ᵐ[traceMeasure f hw] S := by
    apply ae_eq_set.2
    have hsub := subset_toMeasurable volume ((B \ S) ∪ (S \ B))
    exact ⟨measure_mono_null (union_subset_iff.1 hsub).1 hnull,
      measure_mono_null (union_subset_iff.1 hsub).2 hnull⟩
  exact ⟨⟨S, (trace_borel hw hS).1, he⟩,
    (measure_congr he).trans ((trace_borel hw hS).2.trans (measure_congr hSB.symm))⟩

private def cylinder (i : Index) : Set Bits := {b | b i = true}

private lemma measurable_cylinder (i : Index) : MeasurableSet (cylinder i) :=
  (measurableSet_singleton true).preimage (measurable_pi_apply i)

private lemma coin_true : coin {true} = 1 / 2 := by
  unfold coin
  rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
    (mem_singleton _) (by simp)]
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  change ENNReal.ofReal ((1 : ℝ) / 2) = _
  norm_num [ENNReal.ofReal_div_of_pos]

private lemma coins_cylinder (i : Index) : coins (cylinder i) = 1 / 2 := by
  have h := (measurePreserving_eval_infinitePi (fun _ : Index => coin) i).measure_preimage
    (measurableSet_singleton true).nullMeasurableSet
  exact h.trans coin_true

private def colorSet (f : ℝ → Bits) (i : Index) : Set ℝ := {x | f x i = true}

private lemma trace_color {f : ℝ → Bits} (i : Index) :
    @MeasurableSet ℝ (traceSpace f) (colorSet f i) :=
  ⟨(Set.univ : Set ℝ) ×ˢ cylinder i, MeasurableSet.univ.prod (measurable_cylinder i),
    ∅, small_empty, by simp [graph, colorSet, cylinder]⟩

private lemma trace_half {f : ℝ → Bits} (hw : Thick f) (i : Index)
    {B : Set ℝ} (hB : NullMeasurableSet B (volume : Measure ℝ)) :
    traceMeasure f hw (colorSet f i ∩ B) = (1 / 2 : ENNReal) * traceMeasure f hw B := by
  obtain ⟨S, hS, hSB⟩ := hB
  have hSB' : B =ᵐ[traceMeasure f hw] S := by
    apply ae_eq_set.2
    exact ⟨(trace_lebesgue hw (NullMeasurableSet.of_null (ae_eq_set.1 hSB).1)).2.trans
      (ae_eq_set.1 hSB).1,
      (trace_lebesgue hw (NullMeasurableSet.of_null (ae_eq_set.1 hSB).2)).2.trans
        (ae_eq_set.1 hSB).2⟩
  have hr : Represents f (colorSet f i ∩ S) (S ×ˢ cylinder i) := by
    refine ⟨hS.prod (measurable_cylinder i), ∅, small_empty, ?_⟩
    simp [graph, colorSet, cylinder, and_comm]
  have he : (colorSet f i ∩ B : Set ℝ) =ᵐ[traceMeasure f hw] (colorSet f i ∩ S : Set ℝ) := by
    filter_upwards [hSB'] with x hx
    change (x ∈ colorSet f i ∧ x ∈ B) = (x ∈ colorSet f i ∧ x ∈ S)
    rw [show (x ∈ B) = (x ∈ S) from hx]
  calc
    traceMeasure f hw (colorSet f i ∩ B) = traceMeasure f hw (colorSet f i ∩ S) :=
      measure_congr he
    _ = productLaw (S ×ˢ cylinder i) := traceMeasure_eq hw hr
    _ = (1 / 2 : ENNReal) * volume S := by
      rw [productLaw, Measure.prod_prod, coins_cylinder, mul_comm]
    _ = (1 / 2 : ENNReal) * traceMeasure f hw B := by
      rw [measure_congr hSB', (trace_borel hw hS).2]

/- Complete the real trace measure and pull it back along the interval inclusion. -/
private lemma interval_extension (f : ℝ → Index → Bool)
    (ht : AlmostInvariant f) (hw : Thick f) :
    ∃ (m : MeasurableSpace Interval) (lam : @Measure Interval m),
      OMA.S_mo_279866.IsLebesgueExtension m lam ∧
      OMA.S_mo_279866.IsTranslationInvariant m lam ∧
      ∀ (i : Index) (B : Set Interval),
        NullMeasurableSet (Subtype.val '' B) (volume : Measure ℝ) →
        @MeasurableSet Interval m {x | f x i = true} ∧
        lam ({x | f x i = true} ∩ B) = (1 / 2 : ENNReal) * lam B := by
  let μ := traceMeasure f hw
  let mR : MeasurableSpace ℝ := @NullMeasurableSpace.instMeasurableSpace ℝ (traceSpace f) μ
  let m := MeasurableSpace.comap (Subtype.val : Interval → ℝ) mR
  let lam := @Measure.comap Interval ℝ m mR Subtype.val (@Measure.completion ℝ (traceSpace f) μ)
  have hI : @MeasurableSet ℝ mR (Icc 0 1) :=
    @MeasurableSet.nullMeasurableSet ℝ (traceSpace f) μ _
      (trace_borel hw measurableSet_Icc).1
  have hemb : @MeasurableEmbedding Interval ℝ m mR Subtype.val :=
    @MeasurableEmbedding.subtype_coe ℝ _ mR hI
  have hval (A : Set Interval) : lam A = μ (Subtype.val '' A) :=
    hemb.comap_apply _ _
  refine ⟨m, lam, ?_, ?_, ?_⟩
  · intro B hB
    have h := trace_lebesgue hw hB
    exact ⟨hemb.measurableSet_image.1 h.1, (hval B).trans h.2⟩
  · intro A t hA shifted hs
    have hAi : @NullMeasurableSet ℝ (traceSpace f) (Subtype.val '' A) μ := hemb.measurableSet_image.2 hA
    have hshift : shifted = translate (-t) ⁻¹' (Subtype.val '' A) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by simp [translate]⟩
      · rintro ⟨y, hy, heq⟩
        exact ⟨y, hy, by change (y : ℝ) + t = x; simp [heq, translate]⟩
    have hp := trace_preserving hw ht (-t)
    have hM : @MeasurableSet ℝ mR shifted := by
      rw [hshift]
      letI : MeasurableSpace ℝ := traceSpace f
      exact hAi.preimage hp.quasiMeasurePreserving
    have hV : μ shifted = μ (Subtype.val '' A) := by
      rw [hshift]
      letI : MeasurableSpace ℝ := traceSpace f
      exact hp.measure_preimage hAi
    refine ⟨hemb.measurable hM, ?_⟩
    have hIm : Subtype.val '' (Subtype.val ⁻¹' shifted : Set Interval) = shifted := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact inter_eq_left.2 hs
    rw [hval, hval, hIm, hV]
  · intro i B hB
    have hm : @MeasurableSet ℝ mR (colorSet f i) :=
      @MeasurableSet.nullMeasurableSet ℝ (traceSpace f) μ _ (trace_color i)
    refine ⟨hemb.measurable hm, ?_⟩
    have him : Subtype.val '' ({x : Interval | f x i = true} ∩ B) =
        colorSet f i ∩ (Subtype.val '' B) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy.1, ⟨y, hy.2, rfl⟩⟩
      · rintro ⟨hx, y, hy, rfl⟩
        exact ⟨y, ⟨hx, hy⟩, rfl⟩
    rw [hval, hval, him]
    exact trace_half hw i hB

end

end OMA.Mo279866

open Set MeasureTheory OMA.Mo279866

theorem OMA.solution : type_of% @OMA.S_mo_279866.main := by
  obtain ⟨f, hperm, ht, hw⟩ := coloring_exists
  obtain ⟨m, lam, hext, hinv, hhalf⟩ := interval_extension f ht hw
  let sample : Index → Set Interval := fun i => {x | f x i = true}
  refine ⟨_, sampleMeasure sample, m, lam, sampleMeasure_univ sample, hext, hinv, ?_⟩
  intro pi B hB
  apply sampleMeasure_ae sample _ pi
  rintro i ⟨n, rfl⟩
  have heq : i n '' sample i = sample i := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hperm i n y).trans hy
    · intro hx
      refine ⟨(i n).symm x, ?_, (i n).apply_symm_apply x⟩
      change f (((i n).symm x : Interval) : ℝ) i = true
      rw [← hperm i n ((i n).symm x), Equiv.apply_symm_apply]
      exact hx
  simpa only [heq] using hhalf i B hB
