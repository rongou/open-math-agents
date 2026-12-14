import OMAStatements.S_mo_130866

-- Credit: @AgenticEdge-CA

/-!
Nonattainment in dimension two.

For each K we construct a smaller convex set L with K contained in L ∪ -L.
This preserves exclusion of nonzero lattice points in the direction we need.
A small closed thickening restores the interior condition while keeping the
strict area gain. Minkowski applied to an inscribed ball gives positivity
of the critical determinant.

Choose coordinates with horizontal section [-1,1] at height zero and with
P = (0,1) in K at maximum absolute height. Fold the lower half through zero.
Write A for the upper half, B for the reflected lower half, and C for the
convex hull of A and B. The key estimate compares each horizontal slice of
C with the corresponding slices of A and of the hull of B and P.

If C has not saved area, two applications of the triangle estimate in fan
force both A and B to be triangles. In this case a different line through
zero cuts off positive area whose reflection lies in the retained half.
-/
open MeasureTheory OMA.S_mo_130866
open scoped Pointwise ENNReal

namespace CriticalBody

variable {n : ℕ} {K L : Set (E n)}

private theorem exists_admissible (hc : IsCompact K) :
    ∃ b, IsAdmissible K b := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let c := |R| + 1
  have hcpos : 0 < c := by unfold c; positivity
  have hRc : R < c := by unfold c; linarith [le_abs_self R]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine ⟨b.isUnitSMul (fun _ => hcpos.ne'.isUnit), ?_⟩
  intro v hv hvK
  unfold lattice at hv
  rw [← ZSpan.smul b hcpos.ne', Submodule.mem_smul_pointwise_iff_exists] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hu1 : ‖u‖ < 1 := by
    have h := (hR _ hvK).trans_lt hRc
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos] at h
    exact (mul_lt_mul_iff_right₀ hcpos).mp (by simpa using h)
  have hu0 : u = 0 := by
    ext i
    obtain ⟨z, hz⟩ := (b.mem_span_iff_repr_mem ℤ u).mp hu i
    have he : (z : ℝ) = u i := by
      simpa [b] using hz
    have hzi := (PiLp.norm_apply_le u i).trans_lt hu1
    rw [Real.norm_eq_abs, ← he, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt,
      Int.abs_lt_one_iff] at hzi
    simpa [hzi] using he.symm
  simp [hu0]

private theorem fundamental_volume (b : Module.Basis (Fin n) ℝ (E n)) :
    volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (latticeDet b) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have he : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume)]
    exact e.volume_parallelepiped
  rw [ZSpan.measure_fundamentalDomain b volume e.toBasis, he, mul_one]
  congr 1
  change |e.toBasis.det b| = Real.sqrt (Matrix.gram ℝ b).det
  have hm : Matrix.gram ℝ b = (e.toBasis.toMatrix b).conjTranspose * e.toBasis.toMatrix b := by
    have hmat : e.toBasis.toMatrix b = Matrix.of (fun i j => e.repr (b j) i) := by
      ext i j
      exact e.coe_toBasis_repr_apply _ _
    rw [hmat]
    exact Matrix.gram_eq_conjTranspose_mul e b
  rw [hm, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, ← sq, Real.sqrt_sq_eq_abs,
    Module.Basis.det_apply]

private theorem det_pos (hK : IsConvexBodyAroundOrigin K) : 0 < criticalDet K := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK.2.2)
  obtain ⟨b, hb⟩ := exists_admissible hK.1
  have hvol : 0 < (volume (Metric.ball (0 : E n) r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  apply lt_of_lt_of_le (show 0 < (volume (Metric.ball (0 : E n) r)).toReal /
    2 ^ Module.finrank ℝ (E n) by positivity)
  refine le_csInf ⟨_, b, hb, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  have hle : volume (Metric.ball (0 : E n) r) ≤
      volume (ZSpan.fundamentalDomain a) * 2 ^ Module.finrank ℝ (E n) := by
    by_contra! h
    let _ : Countable (Submodule.span ℤ (Set.range a)).toAddSubgroup :=
      inferInstanceAs (Countable (Submodule.span ℤ (Set.range a)))
    obtain ⟨x, hx, hxb⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' a volume)
      (fun y hy => by simpa [Metric.mem_ball] using hy) (convex_ball _ _) h
    exact hx (Subtype.ext (ha x x.property (hsub hxb)))
  rw [fundamental_volume] at hle
  apply (div_le_iff₀ (by positivity)).mpr
  have ht := ENNReal.toReal_mono (by finiteness) hle
  simpa [ENNReal.toReal_ofReal (show 0 ≤ latticeDet a from Real.sqrt_nonneg _)] using ht

private theorem det_compare (hL : IsCompact L) (h : ∀ x ∈ K, x ∈ L ∨ -x ∈ L) :
    criticalDet K ≤ criticalDet L := by
  obtain ⟨b, hb⟩ := exists_admissible hL
  refine le_csInf ⟨_, b, hb, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  refine csInf_le ⟨0, ?_⟩ ⟨a, ?_, rfl⟩
  · rintro _ ⟨b', _, rfl⟩
    exact Real.sqrt_nonneg _
  · intro v hv hvK
    rcases h v hvK with hl | hl
    · exact ha _ hv hl
    · exact neg_eq_zero.mp (ha _ ((lattice a).neg_mem hv) hl)

private theorem better (hK : IsConvexBodyAroundOrigin K) (hL : IsCompact L)
    (h : ∀ x ∈ K, x ∈ L ∨ -x ∈ L) (hv : volume L < volume K) :
    ratio L < ratio K := by
  have hp := det_pos hK
  have hd := det_compare hL h
  have hv' := (ENNReal.toReal_lt_toReal (hL.measure_lt_top.ne) (hK.1.measure_lt_top.ne)).mpr hv
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hp hd)
    ((div_lt_div_iff_of_pos_right hp).mpr hv')

private theorem improve_cover (hK : IsConvexBodyAroundOrigin K) (hc : IsCompact L)
    (hl : Convex ℝ L) (h : ∀ x ∈ K, x ∈ L ∨ -x ∈ L) (hv : volume L < volume K) :
    ∃ B : Set (E n), IsConvexBodyAroundOrigin B ∧ ratio B < ratio K := by
  have h0 : (0 : E n) ∈ L := by
    simpa using h 0 (interior_subset hK.2.2)
  have ht := (tendsto_measure_cthickening_of_isCompact (μ := volume) hc).eventually
    (gt_mem_nhds hv)
  obtain ⟨r, hr, hvol⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < r)
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨Metric.cthickening r L, ⟨hc.cthickening, ?_, ?_⟩, better hK hc.cthickening ?_ hvol⟩
  · rw [← hc.add_closedBall_zero hr.le]
    exact hl.add (convex_closedBall _ _)
  · exact Metric.thickening_subset_interior_cthickening r L (Metric.self_subset_thickening hr L h0)
  · intro x hx
    exact (h x hx).imp (fun h => Metric.self_subset_cthickening L h) (fun h => Metric.self_subset_cthickening L h)

-- Continuity of the gauge on the punctured plane gives a chord bisected by zero.
private theorem chord {S : Set (E 2)} (hS : IsConvexBodyAroundOrigin S) :
    ∃ u : E 2, gauge S u = 1 ∧ gauge S (-u) = 1 := by
  have hn := mem_interior_iff_mem_nhds.mp hS.2.2
  have hc := continuous_gauge hS.2.1 hn
  have hrank : 1 < Module.rank ℝ (E 2) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [E]
  have hs := isConnected_compl_singleton_of_one_lt_rank hrank (0 : E 2)
  obtain ⟨w, hw⟩ := hs.nonempty
  change w ≠ 0 at hw
  obtain ⟨v, hv, hle⟩ : ∃ v : E 2, v ≠ 0 ∧ gauge S v ≤ gauge S (-v) := by
    rcases le_total (gauge S w) (gauge S (-w)) with h | h
    · exact ⟨w, hw, h⟩
    · exact ⟨-w, neg_ne_zero.mpr hw, by simpa using h⟩
  have hm : -v ∈ ({0} : Set (E 2))ᶜ := neg_ne_zero.mpr hv
  obtain ⟨x, hx, he⟩ := hs.isPreconnected.intermediate_value₂
    (show v ∈ ({0} : Set (E 2))ᶜ from hv) hm hc.continuousOn
    (hc.comp continuous_neg).continuousOn hle (by simpa using hle)
  change gauge S x = gauge S (-x) at he
  have hp : 0 < gauge S x :=
    (gauge_pos (absorbent_nhds_zero hn)
      (NormedSpace.isVonNBounded_of_isBounded ℝ hS.1.isBounded)).mpr hx
  refine ⟨(gauge S x)⁻¹ • x, ?_, ?_⟩
  · rw [gauge_smul_of_nonneg (inv_nonneg.mpr hp.le), smul_eq_mul, inv_mul_cancel₀ hp.ne']
  · rw [← smul_neg, gauge_smul_of_nonneg (inv_nonneg.mpr hp.le), ← he, smul_eq_mul,
      inv_mul_cancel₀ hp.ne']

private abbrev Plane := ℝ × ℝ

private def slice (S : Set Plane) (y : ℝ) := (fun x => (x,y)) ⁻¹' S

private theorem interval_slice {S : Set Plane} (hs : IsCompact S) (hc : Convex ℝ S)
    {y : ℝ} (hn : (slice S y).Nonempty) :
    ∃ l r : ℝ, l ≤ r ∧ slice S y = Set.Icc l r := by
  have hk : IsCompact (slice S y) := by
    have he : slice S y = Prod.fst '' (S ∩ {p | p.2 = y}) := by
      ext x
      exact ⟨fun h => ⟨(x,y), ⟨h, rfl⟩, rfl⟩, by
        rintro ⟨⟨a,b⟩, ⟨hab, hb⟩, ha⟩
        change b = y at hb
        change a = x at ha
        subst a b
        exact hab⟩
    rw [he]
    exact (hs.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
  have hconv : Convex ℝ (slice S y) := by
    intro x hx z hz a b ha hb hab
    have hm := hc (show (x,y) ∈ S from hx) (show (z,y) ∈ S from hz) ha hb hab
    change (a * x + b * z, a * y + b * y) ∈ S at hm
    rwa [← add_mul, hab, one_mul] at hm
  exact ⟨_, _, csInf_le_csSup hn hk.bddBelow hk.bddAbove,
    eq_Icc_of_connected_compact ⟨hn, Real.convex_iff_isPreconnected.mp hconv⟩ hk⟩

private theorem slice_bound {A B C D : Set ℝ}
    (ha : ∃ l r, l ≤ r ∧ A = Set.Icc l r) (hb : ∃ l r, l ≤ r ∧ B = Set.Icc l r)
    (hc : ∃ l r, l ≤ r ∧ C = Set.Icc l r) (hd : ∃ l r, l ≤ r ∧ D = Set.Icc l r)
    (hs : A + B ⊆ C + D) :
    volume A + volume B ≤ volume C + volume D := by
  obtain ⟨a,b,hab,rfl⟩ := ha
  obtain ⟨c,d,hcd,rfl⟩ := hb
  obtain ⟨e,f,hef,rfl⟩ := hc
  obtain ⟨g,h,hgh,rfl⟩ := hd
  obtain ⟨x, ⟨hx, _⟩, y, ⟨hy, _⟩, hxy⟩ := hs
    (Set.add_mem_add (Set.left_mem_Icc.mpr hab) (Set.left_mem_Icc.mpr hcd))
  obtain ⟨z, ⟨_, hz⟩, w, ⟨_, hw⟩, hzw⟩ := hs
    (Set.add_mem_add (Set.right_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hcd))
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem area_slices {A B C D : Set Plane}
    (ha : IsCompact A) (hb : IsCompact B) (hc : IsCompact C) (hd : IsCompact D)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (cc : Convex ℝ C) (cd : Convex ℝ D)
    (hs : ∀ y, (slice A y).Nonempty ↔ (slice B y).Nonempty)
    (h : ∀ y, slice A y + slice B y ⊆ slice C y + slice D y) :
    volume A + volume B ≤ volume C + volume D := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm ha.measurableSet,
    Measure.prod_apply_symm hb.measurableSet, Measure.prod_apply_symm hc.measurableSet,
    Measure.prod_apply_symm hd.measurableSet,
    ← lintegral_add_left (measurable_measure_prodMk_right ha.measurableSet),
    ← lintegral_add_left (measurable_measure_prodMk_right hc.measurableSet)]
  apply lintegral_mono
  intro y
  change volume (slice A y) + volume (slice B y) ≤ volume (slice C y) + volume (slice D y)
  by_cases he : (slice A y).Nonempty
  · have he' := (hs y).mp he
    obtain ⟨x, hx, z, hz, _⟩ := h y (Set.add_mem_add he.choose_spec he'.choose_spec)
    exact slice_bound (interval_slice ha ca he) (interval_slice hb cb he')
      (interval_slice hc cc ⟨x,hx⟩) (interval_slice hd cd ⟨z,hz⟩) (h y)
  · simp [Set.not_nonempty_iff_eq_empty.mp he, Set.not_nonempty_iff_eq_empty.mp (mt (hs y).mpr he)]

private theorem compact_join {A B : Set Plane} (ha : IsCompact A) (hb : IsCompact B) :
    IsCompact (convexJoin ℝ A B) := by
  let f : Plane × Plane × ℝ → Plane := fun p => (1-p.2.2) • p.1 + p.2.2 • p.2.1
  have he : convexJoin ℝ A B = f '' (A ×ˢ B ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext p
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,a,b,ha',hb',hab,rfl⟩
      exact ⟨(x,y,b), ⟨hx,hy,hb',by linarith⟩, by simp [f, show 1 - b = a by linarith]⟩
    · rintro ⟨⟨x,y,t⟩, ⟨hx,hy,ht⟩, rfl⟩
      exact ⟨x,hx,y,hy,1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
  rw [he]
  exact (ha.prod (hb.prod isCompact_Icc)).image (by unfold f; fun_prop)

private def tent : Set Plane := {p | 0 ≤ p.2 ∧ |p.1| ≤ 1 - p.2}

private theorem tent_slice {y x : ℝ} (h : (x,y) ∈ tent) :
    ∃ u : ℝ, |u| ≤ 1 ∧ (1-y) * u = x := by
  change 0 ≤ y ∧ |x| ≤ 1 - y at h
  have hn := (abs_nonneg _).trans h.2
  rcases hn.eq_or_lt with he | hp
  · refine ⟨0, by simp, ?_⟩
    have hx := abs_eq_zero.mp (le_antisymm (h.2.trans he.ge) (abs_nonneg _))
    simp [hx]
  · exact ⟨x / (1-y), by rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]; exact h.2,
      mul_div_cancel₀ _ hp.ne'⟩

-- A point in the tent at height y has abscissa (1-y)u for some fixed |u| ≤ 1.
-- Split that expression using the same weights as the point in the join.
-- Swapping the two second summands gives the inclusion of interval sums.
private theorem slice_inclusion {A B D : Set Plane} (ca : Convex ℝ A) (cd : Convex ℝ D)
    (ht : tent ⊆ A) (ht' : tent ⊆ D) (hb : B ⊆ D)
    (haY : ∀ p ∈ A, p.2 ∈ Set.Icc (0 : ℝ) 1) (hbY : ∀ p ∈ B, p.2 ∈ Set.Icc (0 : ℝ) 1)
    (y : ℝ) : slice (convexJoin ℝ A B) y + slice tent y ⊆ slice A y + slice D y := by
  rintro _ ⟨x,hx,z,hz,rfl⟩
  obtain ⟨u, hu, huz⟩ := tent_slice hz
  obtain ⟨p,hp,q,hq,a,b,h1,h2,h3,he⟩ :=
    mem_convexJoin.mp (show (x,y) ∈ convexJoin ℝ A B from hx)
  have ht0 (t : ℝ) (h : t ∈ Set.Icc (0 : ℝ) 1) : ((1-t)*u,t) ∈ tent :=
    ⟨h.1, by
      change |(1-t)*u| ≤ 1-t
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h.2)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr h.2) hu⟩
  have hx' : a * p.1 + b * q.1 = x := congrArg Prod.fst he
  have hy' : a * p.2 + b * q.2 = y := congrArg Prod.snd he
  refine ⟨a*p.1+b*((1-q.2)*u), ?_, a*((1-p.2)*u)+b*q.1, ?_, ?_⟩
  · have H := ca hp (ht (ht0 _ (hbY _ hq))) h1 h2 h3
    change (a*p.1+b*((1-q.2)*u), a*p.2+b*q.2) ∈ A at H
    rwa [hy'] at H
  · have H := cd (ht' (ht0 _ (haY _ hp))) (hb hq) h1 h2 h3
    change (a*((1-p.2)*u)+b*q.1, a*p.2+b*q.2) ∈ D at H
    rwa [hy'] at H
  · linear_combination hx' + huz + u * h3 - u * hy'

private theorem tent_compact : IsCompact tent := by
  have hc : IsClosed tent := (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_fst.abs (continuous_const.sub continuous_snd))
  refine (isCompact_Icc (a := ((-1,0) : Plane)) (b := (1,1))).of_isClosed_subset hc ?_
  rintro ⟨x,y⟩ ⟨hy,hx⟩
  change 0 ≤ y at hy
  change |x| ≤ 1-y at hx
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  exact ⟨⟨by change -1 ≤ x; linarith, hy⟩, ⟨by change x ≤ 1; linarith,
    by change y ≤ 1; linarith [abs_nonneg x]⟩⟩

private theorem tent_convex : Convex ℝ tent := by
  rintro ⟨x,y⟩ ⟨hy,hx⟩ ⟨u,v⟩ ⟨hv,hu⟩ a b ha hb hab
  change 0 ≤ y at hy
  change 0 ≤ v at hv
  change |x| ≤ 1-y at hx
  change |u| ≤ 1-v at hu
  change 0 ≤ a*y+b*v ∧ |a*x+b*u| ≤ 1-(a*y+b*v)
  refine ⟨by positivity, (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hu hb]

private theorem tent_subset {S : Set Plane} (hs : Convex ℝ S)
    (hp : ((0,1) : Plane) ∈ S) (hb : ∀ x : ℝ, |x| ≤ 1 → (x,0) ∈ S) : tent ⊆ S := by
  rintro ⟨x,y⟩ h
  obtain ⟨u,hu,he⟩ := tent_slice h
  have hy : 0 ≤ y := h.1
  have hy' : 0 ≤ 1-y := (abs_nonneg x).trans h.2
  have hm := hs (hb u hu) hp hy' hy (by ring)
  simpa [Prod.smul_mk, he] using hm

private theorem fold_area {A B : Set Plane} (ha : IsCompact A) (hb : IsCompact B)
    (ca : Convex ℝ A) (cb : Convex ℝ B)
    (ht : tent ⊆ A) (hbase : ∀ x : ℝ, |x| ≤ 1 → (x,0) ∈ B)
    (haY : ∀ p ∈ A, p.2 ∈ Set.Icc (0 : ℝ) 1) (hbY : ∀ p ∈ B, p.2 ∈ Set.Icc (0 : ℝ) 1) :
    volume (convexJoin ℝ A B) + volume tent ≤
      volume A + volume (convexJoin ℝ {(0,1)} B) := by
  have hnb : B.Nonempty := ⟨_,hbase 0 (by simp)⟩
  have hd : Convex ℝ (convexJoin ℝ {((0,1) : Plane)} B) := (convex_singleton _).convexJoin cb
  have hs : B ⊆ convexJoin ℝ {((0,1) : Plane)} B :=
    subset_convexJoin_right (Set.singleton_nonempty _)
  have htd := tent_subset hd (subset_convexJoin_left hnb rfl) (fun x hx => hs (hbase x hx))
  refine area_slices (compact_join ha hb) tent_compact ha (compact_join isCompact_singleton hb)
    (ca.convexJoin cb) tent_convex ca hd ?_ (slice_inclusion ca hd ht htd hs haY hbY)
  intro y
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨p,hp,q,hq,a,b,h1,h2,h3,he⟩ :=
      mem_convexJoin.mp (show (x,y) ∈ convexJoin ℝ A B from hx)
    have hy : a*p.2+b*q.2 = y := congrArg Prod.snd he
    obtain ⟨hp0,hp1⟩ := haY p hp
    obtain ⟨hq0,hq1⟩ := hbY q hq
    refine ⟨0, ?_⟩
    change 0 ≤ y ∧ |(0:ℝ)| ≤ 1-y
    rw [abs_zero, ← hy]
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, subset_convexJoin_left hnb (ht hx)⟩

private def wedge (p u v : Plane) : ℝ :=
  (u.1-p.1)*(v.2-p.2) - (v.1-p.1)*(u.2-p.2)

private def tri (p u v : Plane) : Set Plane :=
  {z | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ z = p + a • (u-p) + b • (v-p)}

private def columns (u v : Plane) : Plane →ₗ[ℝ] Plane where
  toFun x := x.1 • u + x.2 • v
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_add, smul_smul]

private theorem columns_det (u v : Plane) :
    (columns u v).det = u.1*v.2 - v.1*u.2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] Plane := LinearEquiv.finTwoArrow ℝ ℝ
  rw [← LinearMap.det_conj _ e.symm, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [e, LinearMap.toMatrix'_apply, columns, LinearEquiv.finTwoArrow, finTwoArrowEquiv]

private def param : Set Plane := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 ≤ 1}

private theorem tri_volume (p u v : Plane) :
    volume (tri p u v) = ENNReal.ofReal |wedge p u v| * volume param := by
  have he : tri p u v = (fun x => -p + x) ⁻¹' ((columns (u-p) (v-p)) '' param) := by
    ext z
    constructor
    · rintro ⟨a,b,ha,hb,hab,rfl⟩
      exact ⟨(a,b), ⟨ha,hb,hab⟩, by simp [columns]; abel⟩
    · rintro ⟨⟨a,b⟩, ⟨ha,hb,hab⟩, he⟩
      change a • (u-p) + b • (v-p) = -p + z at he
      exact ⟨a,b,ha,hb,hab, by rw [add_assoc, he]; abel⟩
  rw [he, measure_preimage_add, Measure.addHaar_image_linearMap, columns_det]
  rfl

private theorem tent_eq : tent = tri (0,1) (-1,0) (1,0) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hy,hx⟩
    change 0 ≤ y at hy
    change |x| ≤ 1-y at hx
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    refine ⟨(1-y-x)/2,(1-y+x)/2,by linarith,by linarith,by linarith,?_⟩
    ext <;> simp <;> ring
  · rintro ⟨a,b,ha,hb,hab,he⟩
    rw [he]
    simp only [tent, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, abs_le]
    constructor
    · linarith
    · constructor <;> linarith

-- Normalize rays from p by a strictly separating functional. The minimum
-- and maximum of the resulting slope on S give two supporting rays.
private theorem rays {S : Set Plane} {p o q : Plane} (hs : IsCompact S) (cs : Convex ℝ S)
    (hp : p ∉ S) (ho : o ∈ S) (hq : q ∈ S) (hpos : 0 < wedge p o q) :
    ∃ u ∈ S, ∃ v ∈ S, 0 < wedge p u v ∧ ∀ z ∈ S, 0 ≤ wedge p u z ∧ 0 ≤ wedge p z v := by
  obtain ⟨f,t,h1,h2⟩ := geometric_hahn_banach_point_closed cs hs.isClosed hp
  have hf (x) (hx : x ∈ S) : 0 < f (x-p) := by rw [map_sub]; exact sub_pos.mpr (h1.trans (h2 x hx))
  let g := fun z => wedge p o z / f (z-p)
  have hc : ContinuousOn g S := by
    unfold g wedge
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => (hf x hx).ne')
  obtain ⟨u,hu,hmin⟩ := hs.exists_isMinOn ⟨o, ho⟩ hc
  obtain ⟨v,hv,hmax⟩ := hs.exists_isMaxOn ⟨o, ho⟩ hc
  have hi (x y : Plane) :
      wedge p o y * f (x-p) - wedge p o x * f (y-p) = wedge p x y * f (o-p) := by
    have he : wedge p o y • (x-p) - wedge p o x • (y-p) = wedge p x y • (o-p) := by
      ext <;> simp [wedge] <;> ring
    simpa only [map_sub, map_smul, smul_eq_mul] using congrArg f he
  have hlt : g u < g v := by
    have h : g o < g q := by
      have he : wedge p o o = 0 := by unfold wedge; ring
      simpa only [g,he,zero_div] using div_pos hpos (hf q hq)
    exact (hmin ho).trans_lt (h.trans_le (hmax hq))
  refine ⟨u,hu,v,hv,?_,?_⟩
  · apply pos_of_mul_pos_left _ (hf o ho).le
    rw [← hi]
    exact sub_pos.mpr ((div_lt_div_iff₀ (hf u hu) (hf v hv)).mp hlt)
  · intro z hz
    constructor
    · apply nonneg_of_mul_nonneg_left _ (hf o ho)
      rw [← hi]
      exact sub_nonneg.mpr ((div_le_div_iff₀ (hf u hu) (hf z hz)).mp (hmin hz))
    · apply nonneg_of_mul_nonneg_left _ (hf o ho)
      rw [← hi]
      exact sub_nonneg.mpr ((div_le_div_iff₀ (hf z hz) (hf v hv)).mp (hmax hz))

private theorem bary {p u v z : Plane} (h : 0 < wedge p u v)
    (h1 : 0 ≤ wedge p u z) (h2 : 0 ≤ wedge p z v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = p + a • (u-p) + b • (v-p) := by
  refine ⟨wedge p z v / wedge p u v, wedge p u z / wedge p u v,
    div_nonneg h2 h.le, div_nonneg h1 h.le, ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp <;> unfold wedge <;> ring

private theorem cone_cover {S : Set Plane} {p u v : Plane} (cs : Convex ℝ S)
    (hu : u ∈ S) (hv : v ∈ S) (h : 0 < wedge p u v)
    (hw : ∀ z ∈ S, 0 ≤ wedge p u z ∧ 0 ≤ wedge p z v) :
    convexJoin ℝ {p} S ⊆ S ∪ tri p u v := by
  intro x hx
  obtain ⟨p', hp', z,hz,c,d,hc,hd,hcd,rfl⟩ := mem_convexJoin.mp hx
  change p' = p at hp'
  subst p'
  obtain ⟨a,b,ha,hb,he⟩ := bary h (hw z hz).1 (hw z hz).2
  rcases le_total (d*(a+b)) 1 with hl | hl
  · right
    refine ⟨d*a,d*b,by positivity,by positivity,by linarith,?_⟩
    rw [he, show c = 1-d by linarith]
    module
  left
  have hab : 0 < a+b := pos_of_mul_pos_right (by linarith : 0 < d*(a+b)) hd
  let m := (a+b)⁻¹
  have hm : 0 < m := inv_pos.mpr hab
  have hmd : m ≤ d := (inv_le_iff_one_le_mul₀ hab).mpr (by linarith)
  have hsum : m * (a+b) = 1 := inv_mul_cancel₀ hab.ne'
  have hq := cs hu hv (mul_nonneg hm.le ha) (mul_nonneg hm.le hb) (by linarith)
  have heq : (m*a) • u + (m*b) • v = (1-m) • p + m • z := by
    rw [he]
    have hid : (m*(a+b)) • p = p := by rw [hsum, one_smul]
    calc
      _ = (1-m) • p + m • (p + a • (u-p) + b • (v-p)) + ((m*(a+b)) • p - p) := by module
      _ = _ := by rw [hid, sub_self, add_zero]
  rw [heq] at hq
  by_cases hm1 : m = 1
  · have hd1 : d = 1 := by linarith
    simp [hd1, show c = 0 by linarith, hz]
  have hlt : 0 < 1-m := sub_pos.mpr (lt_of_le_of_ne (by linarith) hm1)
  have ht := cs hq hz (div_nonneg hc hlt.le) (div_nonneg (sub_nonneg.mpr hmd) hlt.le)
    (by field_simp; linarith)
  rwa [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
    div_mul_cancel₀ _ hlt.ne', show c/(1-m)*m+(d-m)/(1-m) = d by
      field_simp; linear_combination m*hcd] at ht

private theorem tri_subset {p u v : Plane} {S : Set Plane} (cs : Convex ℝ S)
    (hp : p ∈ S) (hu : u ∈ S) (hv : v ∈ S) : tri p u v ⊆ S := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · simpa [show a = 0 by linarith, show b = 0 by linarith] using hp
  have e := cs hu hv (div_nonneg ha h.le) (div_nonneg hb h.le)
    (by rw [← add_div, div_self h.ne'])
  have e' := cs hp e (sub_nonneg.mpr hab) h.le (sub_add_cancel _ _)
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne'] at e'
  convert e' using 1
  module

private theorem tri_convex (p u v : Plane) : Convex ℝ (tri p u v) := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩ _ ⟨c,d,hc,hd,hcd,rfl⟩ s t hs ht hst
  refine ⟨s*a+t*c,s*b+t*d,by positivity,by positivity, by nlinarith, ?_⟩
  calc
    _ = (s+t) • p + (s*a+t*c) • (u-p) + (s*b+t*d) • (v-p) := by module
    _ = _ := by rw [hst, one_smul]

private theorem param_volume : volume param ≠ 0 ∧ volume param ≠ ∞ := by
  have hs : Set.Ioo (0:ℝ) (1/2) ×ˢ Set.Ioo (0:ℝ) (1/2) ⊆ param := by
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
    change x < 1/2 at hx'
    change y < 1/2 at hy'
    exact ⟨hx.le,hy.le,by change x+y ≤ 1; linarith⟩
  have ht : param ⊆ Set.Icc ((0,0) : Plane) (1,1) := by
    rintro ⟨x,y⟩ ⟨hx,hy,hxy⟩
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    change x+y ≤ 1 at hxy
    exact ⟨⟨hx,hy⟩, ⟨by change x ≤ 1; linarith,by change y ≤ 1; linarith⟩⟩
  exact ⟨ne_of_gt (lt_of_lt_of_le ((isOpen_Ioo.prod isOpen_Ioo).measure_pos volume
    ⟨(1/4,1/4),by norm_num⟩) (measure_mono hs)),
    (measure_mono ht).trans_lt isCompact_Icc.measure_lt_top |>.ne⟩

-- The area added by adjoining p is at most the area of the triangle
-- spanned by p and the two contact points u, v. Equality forces S to lie
-- across the line uv from p, since any overlap triangle has positive area.
private theorem fan {S : Set Plane} {p o q : Plane} (hs : IsCompact S) (cs : Convex ℝ S)
    (ho : o ∈ S) (hq : q ∈ S) (hpos : 0 < wedge p o q)
    {m : ℝ} (hm : 0 < m)
    (hlarge : volume S + ENNReal.ofReal m * volume param ≤ volume (convexJoin ℝ {p} S)) :
    ∃ u ∈ S, ∃ v ∈ S, m ≤ wedge p u v ∧ (∀ z ∈ S, 0 ≤ wedge p u z ∧ 0 ≤ wedge p z v) ∧
      (wedge p u v = m → ∀ z ∈ S, wedge u v z ≤ 0) := by
  have hp : p ∉ S := by
    intro hp
    have he : convexJoin ℝ {p} S ⊆ S := by
      intro x hx
      obtain ⟨a,ha,b,hb,hx'⟩ := mem_convexJoin.mp hx
      exact cs.segment_subset (Set.singleton_subset_iff.mpr hp ha) hb hx'
    have hl := hlarge.trans (measure_mono he)
    have ht : ENNReal.ofReal m * volume param ≤ 0 :=
      (ENNReal.add_le_add_iff_left hs.measure_lt_top.ne).mp (by simpa using hl)
    exact (not_lt_of_ge ht) (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' param_volume.1)
  obtain ⟨u,hu,v,hv,h,hw⟩ := rays hs cs hp ho hq hpos
  have hvol := hlarge.trans (measure_mono (cone_cover cs hu hv h hw))
  have he := measure_union_add_inter' (μ := volume) hs.measurableSet (tri p u v)
  have hle := (le_add_right hvol).trans_eq he
  rw [ENNReal.add_le_add_iff_left hs.measure_lt_top.ne, tri_volume, abs_of_pos h,
    ENNReal.mul_le_mul_iff_left param_volume.1 param_volume.2,
    ENNReal.ofReal_le_ofReal_iff h.le] at hle
  refine ⟨u,hu,v,hv,hle,hw,?_⟩
  intro heq z hz
  by_contra! hz'
  obtain ⟨a,b,ha,hb,hab⟩ := bary h (hw z hz).1 (hw z hz).2
  have hs' : a+b ≤ 1 := by
    have hid : wedge u v z = (1-a-b)*wedge p u v := by
      rw [hab]
      simp [wedge]
      ring
    nlinarith
  have hsub : tri z u v ⊆ S ∩ tri p u v := by
    refine Set.subset_inter (tri_subset cs hz hu hv) (tri_subset (tri_convex _ _ _)
      ⟨a,b,ha,hb,hs',hab⟩ ?_ ?_)
    · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by module⟩
    · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by module⟩
  have hgt : 0 < volume (tri z u v) := by
    rw [tri_volume, show wedge z u v = wedge u v z by unfold wedge; ring]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz'.ne')).ne' param_volume.1
  rw [tri_volume, abs_of_pos h, heq] at he
  have hsum := (add_le_add hvol (measure_mono hsub)).trans_eq he
  have hfin : volume S + ENNReal.ofReal m * volume param ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hs.measure_lt_top.ne,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top param_volume.2⟩
  exact (not_lt_of_ge hsum) (by simpa using (ENNReal.add_lt_add_iff_left hfin).mpr hgt)

private structure Caps (A B : Set Plane) : Prop where
  ka : IsCompact A
  kb : IsCompact B
  ca : Convex ℝ A
  cb : Convex ℝ B
  ba : ∀ x : ℝ, |x| ≤ 1 → (x,0) ∈ A
  bb : ∀ x : ℝ, |x| ≤ 1 → (x,0) ∈ B
  peak : ((0,1) : Plane) ∈ A
  ya : ∀ p ∈ A, p.2 ∈ Set.Icc (0 : ℝ) 1
  yb : ∀ p ∈ B, p.2 ∈ Set.Icc (0 : ℝ) 1
  cross : ∀ a ∈ A, ∀ b ∈ B, |a.1*b.2-b.1*a.2| ≤ a.2+b.2
  large : volume A + volume B ≤ volume (convexJoin ℝ A B)

private theorem Caps.wide {A B : Set Plane} (h : Caps A B) (z : Plane) (hz : z ∈ B) :
    |z.1| ≤ 1 + z.2 := by simpa using h.cross _ h.peak z hz

private theorem low_edge {u v : Plane}
    (hu : u.2 ∈ Set.Icc (0 : ℝ) 1) (hv : v.2 ∈ Set.Icc (0 : ℝ) 1)
    (hx : |u.1| ≤ 1 + u.2) (hy : |v.1| ≤ 1 + v.2)
    (hw : 2 ≤ wedge (0,1) u v)
    (hf : wedge (0,1) u v = 2 → wedge u v (-1,0) ≤ 0 ∧ wedge u v (1,0) ≤ 0) :
    wedge (0,1) u v = 2 ∧
    ((u = (-1,0) ∧ v.1 = 1 + v.2) ∨ (v = (1,0) ∧ u.1 = -(1+u.2))) := by
  obtain ⟨hu0,hu1⟩ := hu
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  obtain ⟨h3,h4⟩ := abs_le.mp hy
  simp only [wedge, sub_zero] at hw ⊢
  have i := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hv1)
  have j := mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr hu1)
  have huv := mul_nonneg hu0 hv0
  obtain ⟨hl,hr⟩ := hf (by simp only [wedge, sub_zero]; linarith)
  simp only [wedge] at hl hr
  refine ⟨by linarith, ?_⟩
  rcases mul_eq_zero.mp (show u.2*v.2 = 0 by linarith) with h | h
  · left
    rw [h] at hw hl h1
    have he : u.1 = -1 := by linarith
    exact ⟨Prod.ext he h, by rw [he] at hw; linarith⟩
  · right
    rw [h] at hw hr h4
    have he : v.1 = 1 := by linarith
    exact ⟨Prod.ext he h, by rw [he] at hw; linarith⟩

-- If the fold saves no area, adjoining the peak to B must add at least
-- the whole tent. The cross-section bound forces a contact at a base
-- endpoint and the other at (s*(1+t),t), where s chooses the side.
private theorem one_triangle {A B : Set Plane} (h : Caps A B)
    (hpos : ∃ z ∈ B, 0 < z.2) :
    ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ 0 < t ∧ t ≤ 1 ∧ (s*(1+t),t) ∈ B ∧
      ∀ z ∈ B, (2+t)*z.2 ≤ t*(1+s*z.1) := by
  have hh := fold_area h.ka h.kb h.ca h.cb (tent_subset h.ca h.peak h.ba) h.bb h.ya h.yb
  have ht := (add_le_add_left h.large (volume tent)).trans hh
  rw [add_assoc, ENNReal.add_le_add_iff_left h.ka.measure_lt_top.ne, tent_eq, tri_volume] at ht
  have he : |wedge (0,1) (-1,0) (1,0)| = 2 := by norm_num [wedge]
  rw [he] at ht
  have hl := h.bb (-1) (by norm_num)
  have hr := h.bb 1 (by norm_num)
  obtain ⟨u,hu,v,hv,hw,_,hf⟩ := fan h.kb h.cb hl hr
    (p := (0,1)) (by norm_num [wedge]) (by norm_num) ht
  obtain ⟨he',hc⟩ := low_edge (h.yb _ hu) (h.yb _ hv) (h.wide _ hu) (h.wide _ hv) hw
    (fun e => ⟨hf e _ hl, hf e _ hr⟩)
  obtain ⟨z,hz,hz'⟩ := hpos
  specialize hf he'
  rcases hc with ⟨rfl,hv'⟩ | ⟨rfl,hu'⟩
  · have g (w) (hw : w ∈ B) := hf w hw
    simp only [wedge, hv'] at g
    refine ⟨1,v.2,Or.inl rfl,?_,?_,?_,?_⟩
    · have hv0 : 0 ≤ v.2 := (Caps.yb ‹Caps A B› _ hv).1
      by_contra! hneg
      have he0 : v.2 = 0 := le_antisymm hneg hv0
      specialize g z hz
      rw [he0] at g
      linarith
    · exact (Caps.yb ‹Caps A B› _ hv).2
    · rwa [one_mul, ← hv', Prod.mk.eta]
    · intro w hw
      linarith [g w hw]
  · have g (w) (hw : w ∈ B) := hf w hw
    simp only [wedge,hu'] at g
    refine ⟨-1,u.2,Or.inr rfl,?_,(h.yb _ hu).2,?_,?_⟩
    · by_contra! hneg
      have he0 := le_antisymm hneg (h.yb _ hu).1
      specialize g z hz
      rw [he0] at g
      linarith
    · rwa [neg_one_mul, ← hu', Prod.mk.eta]
    · intro w hw
      linarith [g w hw]

private theorem high_edge {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {u w : Plane}
    (hu1 : u.2 ≤ 1) (hu : u.2 - 1 ≤ u.1) (hw : 0 ≤ w.2) (hw0 : w.2 = 0 → w.1 ≤ 1)
    (h1 : 0 ≤ wedge (1+t,t) u (0,1)) (h2 : 0 ≤ wedge (1+t,t) u (1,0))
    (h3 : 0 ≤ wedge (1+t,t) (0,1) w) (h4 : 0 ≤ wedge (1+t,t) (1,0) w)
    (hm : 2*t ≤ wedge (1+t,t) u w) : u = (0,1) ∧ w = (1,0) := by
  simp only [wedge] at h1 h2 h3 h4 hm
  have hx : u.1 ≤ 1 + u.2 := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  have hy : 1 + w.2 ≤ w.1 := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  have hyu : t ≤ u.2 := by nlinarith
  have hyw : w.2 ≤ t := by nlinarith
  have hw' : w.2 = 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hyw),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hyu)]
  have hwx : w.1 = 1 := by linarith [hw0 hw']
  rw [hw',hwx] at hm
  have huu : u.1 = u.2 - 1 := by nlinarith
  rw [huu] at h1
  have huy : 1 ≤ u.2 := by linarith
  have hue : u.2 = 1 := by linarith
  exact ⟨Prod.ext (by change u.1 = 0; linarith) hue, Prod.ext hwx hw'⟩

private theorem tri_of_wedges {p u v z : Plane} (h : 0 < wedge p u v)
    (h1 : 0 ≤ wedge p u z) (h2 : 0 ≤ wedge p z v) (h3 : 0 ≤ wedge u v z) :
    z ∈ tri p u v := by
  obtain ⟨a,b,ha,hb,he⟩ := bary h h1 h2
  refine ⟨a,b,ha,hb,?_,he⟩
  have hid : wedge u v z = (1-a-b)*wedge p u v := by rw [he]; simp [wedge]; ring
  nlinarith

private theorem upper_gain {A B : Set Plane} (h : Caps A B) {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : 0 < t) (hv : (s*(1+t),t) ∈ B)
    (hg : ∀ z ∈ B, (2+t)*z.2 ≤ t*(1+s*z.1)) :
    volume A + ENNReal.ofReal (2*t) * volume param ≤
      volume (convexJoin ℝ {(s*(1+t),t)} A) := by
  let v := (s*(1+t),t)
  have hvol : ENNReal.ofReal (2*t) * volume param ≤ volume B := by
    have hl := h.bb (-1) (by norm_num)
    have hr := h.bb 1 (by norm_num)
    have he := measure_mono (μ := volume) (tri_subset h.cb hv hl hr)
    rwa [tri_volume, show wedge (s*(1+t),t) (-1,0) (1,0) = 2*t by simp [wedge]; ring,
      abs_of_pos (by positivity : 0 < 2*t)] at he
  have hc : Convex ℝ (convexJoin ℝ {v} A) := (convex_singleton _).convexJoin h.ca
  have ha : A ⊆ convexJoin ℝ {v} A := subset_convexJoin_right (Set.singleton_nonempty _)
  have hv' : v ∈ convexJoin ℝ {v} A := subset_convexJoin_left ⟨_,h.peak⟩ rfl
  refine ((add_le_add_right hvol (volume A)).trans h.large).trans
    (measure_mono (convexJoin_subset ha ?_ hc))
  refine (show B ⊆ tri v (-1,0) (1,0) from ?_).trans
    (tri_subset hc hv' (ha (h.ba (-1) (by norm_num))) (ha (h.ba 1 (by norm_num))))
  intro z hz
  have hy := (h.yb z hz).1
  have hx := abs_le.mp (h.wide z hz)
  have hh := hg z hz
  apply tri_of_wedges
  all_goals rcases hs with rfl | rfl <;> simp only [v, wedge] at * <;> nlinarith [hx.1,hx.2]

-- Now adjoin the apex of B to A and apply the same area bound in reverse.
private theorem upper_triangle {A B : Set Plane} (h : Caps A B) {s t : ℝ}
    (hs : s = 1 ∨ s = -1) (ht : 0 < t) (ht1 : t ≤ 1) (hv : (s*(1+t),t) ∈ B)
    (hg : ∀ z ∈ B, (2+t)*z.2 ≤ t*(1+s*z.1)) : A ⊆ tent := by
  have hl := upper_gain h hs ht hv hg
  have hc (z) (hz : z ∈ A) : z.2 - 1 ≤ s*z.1 := by
    have he := abs_le.mp (h.cross z hz _ hv)
    apply le_of_mul_le_mul_left _ ht
    rcases hs with rfl | rfl <;> linarith [he.1,he.2]
  have hc0 (z) (hz : z ∈ A) (hy : z.2 = 0) : s*z.1 ≤ 1 := by
    have he := abs_le.mp (h.cross z hz _ hv)
    rw [hy] at he
    apply le_of_mul_le_mul_left _ ht
    rcases hs with rfl | rfl <;> linarith [he.1,he.2]
  have he : ∀ z ∈ A, s*z.1 ≤ 1-z.2 := by
    rcases hs with rfl | rfl
    · simp only [one_mul] at hc hc0 hl ⊢
      obtain ⟨u,hu,w,hw,hm,hh,hf⟩ := fan h.ka h.ca h.peak (h.ba 1 (by simp))
        (p := (1+t,t)) (by simp [wedge]; linarith) (by positivity) hl
      obtain ⟨rfl,rfl⟩ := high_edge ht ht1 (h.ya _ hu).2 (hc u hu) (h.ya _ hw).1 (hc0 w hw)
        (hh _ h.peak).1 (hh _ (h.ba 1 (by simp))).1
        (hh _ h.peak).2 (hh _ (h.ba 1 (by simp))).2 hm
      specialize hf (by simp [wedge]; ring)
      intro z hz
      specialize hf z hz
      simp only [wedge] at hf
      linarith
    · simp only [neg_one_mul] at hc hc0 hl ⊢
      have hb := h.ba (-1) (by norm_num)
      obtain ⟨w,hw,u,hu,hm,hh,hf⟩ := fan h.ka h.ca hb h.peak
        (p := (-(1+t),t)) (by simp [wedge]; linarith) (by positivity) hl
      have hx : (-u.1,u.2) = ((0,1) : Plane) ∧ (-w.1,w.2) = ((1,0) : Plane) := by
        refine high_edge ht ht1 (h.ya _ hu).2 (hc u hu) (h.ya _ hw).1 (hc0 w hw) ?_ ?_ ?_ ?_ ?_
        all_goals
          have h1 := hh _ h.peak
          have h2 := hh _ hb
          simp only [wedge] at h1 h2 hm ⊢
          linarith [h1.1,h1.2,h2.1,h2.2]
      have hu' : u = ((0,1) : Plane) := by
        simp only [Prod.mk.injEq,neg_eq_zero] at hx
        exact Prod.ext hx.1.1 hx.1.2
      have hw' : w = ((-1,0) : Plane) := by
        simp only [Prod.mk.injEq] at hx
        exact Prod.ext (neg_eq_iff_eq_neg.mp hx.2.1) hx.2.2
      subst u w
      specialize hf (by simp [wedge]; ring)
      intro z hz
      specialize hf z hz
      simp only [wedge] at hf
      linarith
  intro z hz
  refine ⟨(h.ya _ hz).1, abs_le.mpr ?_⟩
  specialize he z hz
  specialize hc z hz
  rcases hs with rfl | rfl <;> constructor <;> linarith

-- In the equality case the line y = t*s*x separates the two regions
-- where one of the triangular caps extends beyond the other.
private theorem cut_caps {A B : Set Plane} (h : Caps A B)
    (hpos : ∃ z ∈ B, 0 < z.2) :
    ∃ d : ℝ, (∀ z ∈ A, z.2 < d*z.1 → z ∈ B) ∧ (∀ z ∈ B, d*z.1 < z.2 → z ∈ A) := by
  obtain ⟨s,t,hs,ht,ht1,hv,hg⟩ := one_triangle h hpos
  have ha := upper_triangle h hs ht ht1 hv hg
  refine ⟨t*s, ?_, ?_⟩
  · intro z hz hl
    obtain ⟨hy,hx⟩ := ha hz
    have hzx : s*z.1 ≤ 1-z.2 := by
      rcases hs with rfl | rfl <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
    have he : (2+t)*z.2 ≤ t*(1+s*z.1) := by
      linarith [mul_le_mul_of_nonneg_left hzx ht.le]
    refine tri_subset h.cb hv (h.bb (-1) (by norm_num)) (h.bb 1 (by norm_num)) ?_
    apply tri_of_wedges
    all_goals rcases hs with rfl | rfl <;> simp only [wedge] <;>
      nlinarith [(abs_le.mp hx).1,(abs_le.mp hx).2]
  · intro z hz hl
    have he := hg z hz
    have hy := (h.yb z hz).1
    have hh : s*z.1 ≤ 1-z.2 := by
      apply le_of_mul_le_mul_left _ ht
      linarith
    have hh' : -(1-z.2) ≤ s*z.1 := by
      apply le_of_mul_le_mul_left _ ht
      linarith
    apply tent_subset h.ca h.peak h.ba
    refine ⟨hy, abs_le.mpr ?_⟩
    rcases hs with rfl | rfl <;> constructor <;> linarith

private def topCap (S : Set Plane) := S ∩ {z | 0 ≤ z.2}

private theorem cap_compact {S : Set Plane} (hs : IsCompact S) : IsCompact (topCap S) :=
  hs.inter_right (isClosed_le continuous_const continuous_snd)

private theorem cap_convex {S : Set Plane} (hs : Convex ℝ S) : Convex ℝ (topCap S) := by
  refine hs.inter ?_
  intro x hx y hy a b ha hb _
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem cap_area {S : Set Plane} (hs : IsCompact S) :
    volume (topCap S) + volume (topCap (-S)) = volume S := by
  have he : topCap (-S) = -(S ∩ {z | z.2 ≤ 0}) := by
    ext z
    simp [topCap]
  have he' : topCap S ∪ (S ∩ {z | z.2 ≤ 0}) = S := by
    ext z
    simp only [topCap, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rcases le_total z.2 0 with h | h <;> tauto
  have hn : volume (topCap S ∩ (S ∩ {z | z.2 ≤ 0})) = 0 := by
    let F := LinearMap.snd ℝ ℝ ℝ
    refine measure_mono_null ?_ (Measure.addHaar_submodule volume (LinearMap.ker F) ?_)
    · rintro z ⟨⟨_,hz⟩,_,hz'⟩
      exact le_antisymm hz' hz
    · intro h
      have h1 : ((0,1) : Plane) ∈ LinearMap.ker F := by rw [h]; trivial
      exact one_ne_zero (show (1 : ℝ) = 0 from h1)
  rw [he, Measure.measure_neg, ← measure_union_add_inter' (cap_compact hs).measurableSet, he', hn, add_zero]

private theorem cut_smaller {S : Set Plane} (hs : IsCompact S) (cs : Convex ℝ S)
    (hi : (0 : Plane) ∈ interior S) (h : Caps (topCap S) (topCap (-S))) :
    ∃ L : Set Plane, IsCompact L ∧ Convex ℝ L ∧ (∀ z ∈ S, z ∈ L ∨ -z ∈ L) ∧
      volume L < volume S := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  have hm : ((0,-(r/2)) : Plane) ∈ interior S := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    simp [abs_of_pos hr, Real.norm_eq_abs]
    linarith
  have hb : ((0,r/2) : Plane) ∈ topCap (-S) :=
    ⟨by simpa using interior_subset hm, by change 0 ≤ r/2; positivity⟩
  obtain ⟨d,ha,hb'⟩ := cut_caps h ⟨_,hb,by change 0 < r/2; positivity⟩
  let L := S ∩ {z | d*z.1 ≤ z.2}
  have hk : IsCompact L := hs.inter_right (isClosed_le (by fun_prop) continuous_snd)
  refine ⟨L,hk,cs.inter ?_,?_,?_⟩
  · intro x hx y hy a b h1 h2 _
    change d*x.1 ≤ x.2 at hx
    change d*y.1 ≤ y.2 at hy
    change d*(a*x.1+b*y.1) ≤ a*x.2+b*y.2
    linarith [mul_le_mul_of_nonneg_left hx h1,mul_le_mul_of_nonneg_left hy h2]
  · intro z hz
    rcases le_or_gt (d*z.1) z.2 with hl | hl
    · exact Or.inl ⟨hz,hl⟩
    right
    refine ⟨?_,by change d*(-z.1) ≤ -z.2; linarith⟩
    rcases le_total 0 z.2 with h0 | h0
    · exact (ha z ⟨hz,h0⟩ hl).1
    · exact (hb' (-z) ⟨by simpa using hz, neg_nonneg.mpr h0⟩
        (by change d*(-z.1) < -z.2; linarith)).1
  · let U := interior S ∩ {z | z.2 < d*z.1}
    have ho : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_snd (by fun_prop))
    have hp : 0 < volume U := ho.measure_pos _ ⟨_,hm,by change -(r/2) < d*0; linarith⟩
    have hd : Disjoint L U := Set.disjoint_left.mpr fun z hz hu =>
      not_lt_of_ge (show d*z.1 ≤ z.2 from hz.2) hu.2
    have he : L ∪ U ⊆ S := Set.union_subset Set.inter_subset_left
      (Set.inter_subset_left.trans interior_subset)
    have ht := measure_mono (μ := volume) he
    rw [measure_union hd ho.measurableSet] at ht
    exact lt_of_lt_of_le (by simpa using (ENNReal.add_lt_add_iff_left hk.measure_lt_top.ne).mpr hp) ht

private theorem normalized {S : Set Plane} (hs : IsCompact S) (cs : Convex ℝ S)
    (hi : (0 : Plane) ∈ interior S) (hp : ((0,1) : Plane) ∈ S)
    (hbase : ∀ x : ℝ, (x,0) ∈ S ↔ |x| ≤ 1)
    (hy : ∀ z ∈ S, |z.2| ≤ 1) :
    ∃ L : Set Plane, IsCompact L ∧ Convex ℝ L ∧ (∀ z ∈ S, z ∈ L ∨ -z ∈ L) ∧
      volume L < volume S := by
  have ha := cap_compact hs
  have hb := cap_compact hs.neg
  have ca := cap_convex cs
  have cb := cap_convex cs.neg
  have ba : ∀ x : ℝ, |x| ≤ 1 → (x,0) ∈ topCap S :=
    fun x hx => ⟨(hbase x).mpr hx, le_refl (0 : ℝ)⟩
  have bb : ∀ x : ℝ, |x| ≤ 1 → (x,0) ∈ topCap (-S) := by
    intro x hx
    exact ⟨by simpa using (hbase (-x)).mpr (by rwa [abs_neg]),le_refl (0 : ℝ)⟩
  let L := convexJoin ℝ (topCap S) (topCap (-S))
  by_cases hl : volume L < volume S
  · refine ⟨L,compact_join ha hb,ca.convexJoin cb,?_,hl⟩
    intro z hz
    rcases le_total 0 z.2 with he | he
    · exact Or.inl (subset_convexJoin_left ⟨_,bb 0 (by simp)⟩ ⟨hz,he⟩)
    · exact Or.inr (subset_convexJoin_right ⟨_,ba 0 (by simp)⟩
        ⟨by simpa using hz,neg_nonneg.mpr he⟩)
  apply cut_smaller hs cs hi
  refine ⟨ha,hb,ca,cb,ba,bb,⟨hp,by norm_num⟩,?_,?_,?_,by rw [cap_area hs]; exact le_of_not_gt hl⟩
  · intro z hz
    exact ⟨hz.2,(abs_le.mp (hy _ hz.1)).2⟩
  · intro z hz
    have hh := hy (-z) hz.1
    simpa using And.intro (show 0 ≤ z.2 from hz.2)
      (show z.2 ≤ 1 by simpa using (abs_le.mp hh).1)
  · intro a ha' b hb'
    have h1 : 0 ≤ a.2 := ha'.2
    have h2 : 0 ≤ b.2 := hb'.2
    rcases (add_nonneg h1 h2).eq_or_lt with he | he
    · rw [show a.2 = 0 by linarith,show b.2 = 0 by linarith]
      simp
    have hm := cs ha'.1 (show -b ∈ S from hb'.1) (div_nonneg h2 he.le)
      (div_nonneg h1 he.le) (by rw [← add_div, add_comm b.2, div_self he.ne'])
    have hx : (b.2 / (a.2+b.2)) • a + (a.2 / (a.2+b.2)) • -b =
        ((a.1*b.2-b.1*a.2)/(a.2+b.2), 0) := by
      ext <;> simp <;> field_simp <;> ring
    rwa [hx, hbase, abs_div, abs_of_pos he, div_le_iff₀ he, one_mul] at hm

private noncomputable def coords : E 2 ≃ₗ[ℝ] Plane :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)

private theorem coords_preserving : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem peak_exists {K : Set (E 2)} (h : IsConvexBodyAroundOrigin K)
    {u : E 2} (hu : gauge K u = 1) :
    ∃ p ∈ K, (columns (coords u) (coords p)).det ≠ 0 ∧
      ∀ z ∈ K, |(columns (coords u) (coords z)).det| ≤ |(columns (coords u) (coords p)).det| := by
  let U := coords u
  let f := fun z => |(columns U (coords z)).det|
  have hc : Continuous f := by
    simp only [f,columns_det]
    have hc := coords.toLinearMap.continuous_of_finiteDimensional
    change Continuous (fun z => |U.1 * (coords.toLinearMap z).2 - (coords.toLinearMap z).1 * U.2|)
    fun_prop
  obtain ⟨p,hp,hmax⟩ := h.1.exists_isMaxOn ⟨0,interior_subset h.2.2⟩ hc.continuousOn
  refine ⟨p,hp,?_,fun z hz => hmax hz⟩
  have hU : U ≠ 0 := by
    intro e
    have he : u = 0 := coords.injective (e.trans (map_zero coords).symm)
    simp [he] at hu
  let z := coords.symm (-U.2,U.1)
  obtain ⟨r,hr,hrK⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.2.2)
  obtain ⟨c,hc',hc''⟩ := exists_pos_mul_lt hr ‖z‖
  have hz : c • z ∈ K := hrK (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,abs_of_pos hc',mul_comm]
    exact hc'')
  have hp' : 0 < U.1^2 + U.2^2 := by
    by_contra! h'
    exact hU (Prod.ext (show U.1 = 0 by nlinarith [sq_nonneg U.2])
      (show U.2 = 0 by nlinarith [sq_nonneg U.1]))
  have hh : 0 < f (c • z) := by
    simp only [f, columns_det, map_smul, z, LinearEquiv.apply_symm_apply, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    exact abs_pos.mpr (by nlinarith [mul_pos hc' hp'])
  exact abs_pos.mp (hh.trans_le (hmax hz))

private theorem axis_mem {K : Set (E 2)} (h : IsConvexBodyAroundOrigin K)
    {u : E 2} (hu : gauge K u = 1) (hu' : gauge K (-u) = 1) (x : ℝ) :
    x • u ∈ K ↔ |x| ≤ 1 := by
  have hn := mem_interior_iff_mem_nhds.mp h.2.2
  have hx : gauge K (x • u) = |x| := by
    rcases le_total 0 x with he | he
    · rw [abs_of_nonneg he, gauge_smul_of_nonneg he, hu, smul_eq_mul, mul_one]
    · rw [abs_of_nonpos he, ← neg_smul_neg x u, gauge_smul_of_nonneg (neg_nonneg.mpr he),
        hu', smul_eq_mul, mul_one]
  rw [← hx, gauge_le_one_iff_mem_closure h.2.1 hn, h.1.isClosed.closure_eq]

private theorem chart_volume (f : Plane ≃ₗ[ℝ] Plane) {L : Set Plane} (hl : IsCompact L) :
    volume ((f.trans coords.symm) '' L) = ENNReal.ofReal |f.toLinearMap.det| * volume L := by
  have he : (f.trans coords.symm) '' L = coords ⁻¹' (f.toLinearMap '' L) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(coords.apply_symm_apply (f z)).symm⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,coords.symm_apply_eq.mpr he⟩
  rw [he, coords_preserving.measure_preimage
    (hl.image f.toLinearMap.continuous_of_finiteDimensional).measurableSet.nullMeasurableSet,
    Measure.addHaar_image_linearMap]

private theorem smaller_plane {K : Set (E 2)} (h : IsConvexBodyAroundOrigin K) :
    ∃ L : Set (E 2), IsConvexBodyAroundOrigin L ∧ ratio L < ratio K := by
  obtain ⟨u,hu,hu'⟩ := chord h
  obtain ⟨p,hp,hdet,hmax⟩ := peak_exists h hu
  let f := (columns (coords u) (coords p)).equivOfDetNeZero hdet
  let g := f.trans coords.symm
  let S := g ⁻¹' K
  have hg (z : Plane) : g z = z.1 • u + z.2 • p := by
    change coords.symm (columns (coords u) (coords p) z) = _
    simp [columns]
  have hcont : Continuous g := g.toLinearMap.continuous_of_finiteDimensional
  have hs : IsCompact S := g.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr h.1
  have cs : Convex ℝ S := h.2.1.linear_preimage g.toLinearMap
  have hi : (0 : Plane) ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    apply hcont.continuousAt.preimage_mem_nhds
    rw [map_zero]
    exact mem_interior_iff_mem_nhds.mp h.2.2
  have hp' : ((0,1) : Plane) ∈ S := by
    change g (0,1) ∈ K
    simpa [hg] using hp
  have hbase (x : ℝ) : (x,0) ∈ S ↔ |x| ≤ 1 := by
    change g (x,0) ∈ K ↔ _
    simpa [hg] using axis_mem h hu hu' x
  have hy (z : Plane) (hz : z ∈ S) : |z.2| ≤ 1 := by
    have hh := hmax (g z) hz
    have he : (columns (coords u) (coords (g z))).det =
        z.2 * (columns (coords u) (coords p)).det := by
      simp [hg, columns_det]
      ring
    rw [he, abs_mul] at hh
    exact (mul_le_mul_iff_left₀ (abs_pos.mpr hdet)).mp (by simpa using hh)
  obtain ⟨L,hl,cl,hcover,hvol⟩ := normalized hs cs hi hp' hbase hy
  refine improve_cover h (hl.image hcont) (cl.linear_image g.toLinearMap) ?_ ?_
  · intro z hz
    obtain ⟨x,rfl⟩ := g.surjective z
    rcases hcover x hz with hx | hx
    · exact Or.inl ⟨x,hx,rfl⟩
    · exact Or.inr ⟨-x,hx,map_neg g x⟩
  · have he : g '' S = K := Set.image_preimage_eq K g.surjective
    have hh : volume (g '' L) < volume (g '' S) := by
      rw [chart_volume f hl, chart_volume f hs]
      exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne'
        ENNReal.ofReal_ne_top).mpr hvol
    rwa [he] at hh

end CriticalBody

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130866.main) := by
  intro h
  obtain ⟨K,hK,hmin⟩ := h 2 le_rfl
  obtain ⟨L,hL,hlt⟩ := CriticalBody.smaller_plane hK
  exact (not_lt_of_ge (hmin L hL)) hlt
