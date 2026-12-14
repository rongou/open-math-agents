import OMAStatements.S_mo_374289
open Set Topology Filter Metric
noncomputable section
namespace OMA.S_mo_374289
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {D : Set E} {r : E → ℝ} {p v w : E}

omit [FiniteDimensional ℂ E] in
private lemma lc (hr : Defining D r) (hw : w ∈ frontier D) {g : E → E}
    (hg : Continuous g) : ContinuousAt (fun x => L r x (g x)) w := by
  have h := (hr w hw).1.continuousAt_fderiv one_ne_zero
  simp only [L, StrongDual.extendRCLike_apply]
  exact (h.clm_apply hg.continuousAt).ofReal.sub (continuousAt_const.mul
    (h.clm_apply (continuousAt_const.smul hg.continuousAt)).ofReal)

omit [FiniteDimensional ℂ E] in
private lemma finiteRadius (ho : IsOpen D) (hc : IsConnected D) (hs : Strong D)
    (h : D ≠ univ) : Bornology.IsBounded D := by
  obtain ⟨w,hw⟩ : (frontier D).Nonempty := by
    by_contra hn
    have cl : IsClosed D := by
      apply isClosed_of_closure_subset
      intro x hx
      by_contra h'
      exact hn ⟨x,by rw [ho.frontier_eq]; exact ⟨hx,h'⟩⟩
    exact h (IsClopen.eq_univ ⟨cl,ho⟩ hc.1)
  obtain ⟨r,hr⟩ := hs.1
  obtain ⟨c,hc',g⟩ := hs.2 r hr
  refine (Metric.isBounded_iff_subset_closedBall w).mpr ⟨‖L r w‖ / (2*c),?_⟩
  intro z hz
  have hp : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro e; subst z; rw [ho.frontier_eq] at hw; exact hw.2 hz))
  rw [mem_closedBall,dist_comm,dist_eq_norm,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  nlinarith [g w hw z (subset_closure hz),(L r w).le_opNorm (w-z)]

omit [FiniteDimensional ℂ E] in
private lemma sep (ho : IsOpen D) (hs : Strong D) (hr : Defining D r)
    (hw : w ∈ frontier D) (hp : p ∈ D) : L r w (w - p) ≠ 0 := by
  obtain ⟨C, hc, h⟩ := hs.2 r hr
  have hn : w ≠ p := fun e => (show w ∉ D from (ho.frontier_eq ▸ hw : w ∈ closure D \ D).2) (e.symm ▸ hp)
  have ht := h w hw p (subset_closure hp)
  have hpos : 0 < ‖w - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  intro he
  rw [he, norm_zero, zero_div] at ht
  exact (not_lt.mpr ht) (by positivity)

/- The reciprocal of a supporting affine functional blows up at a proposed boundary limit of hull points. -/
private lemma hull (ho : IsOpen D) (hs : Strong D)
    {K : Set E} (hk : IsCompact K) (hkD : K ⊆ D) : IsCompact (Hull D K) := by
  obtain ⟨r,hr⟩ := hs.1
  have sub : Hull D K ⊆ D := fun _ h => h.1
  obtain ⟨M,hM⟩ := hk.isBounded.exists_norm_le
  have hu : Bornology.IsBounded (Hull D K) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max M 0,?_⟩
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_cases h : ‖x‖ = 0
    · rw [h]; exact le_max_right _ _
    obtain ⟨f,hf,hx'⟩ := exists_dual_vector ℂ x h
    have he := hx.2 f f.differentiable.differentiableOn M (fun y hy =>
      (f.le_opNorm y).trans (by rw [hf,one_mul]; exact hM y hy))
    change f x = (↑‖x‖ : ℂ) at hx'
    rw [hx',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at he
    exact he.trans (le_max_left _ _)
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_,hu⟩
  apply isClosed_of_closure_subset
  intro w hw
  have freq := mem_closure_iff_frequently.mp hw
  have hwd : w ∈ D := by
    by_contra hn
    have hf : w ∈ frontier D := ⟨closure_mono sub hw, fun h => hn (interior_subset h)⟩
    let f := fun x => L r w (w - x)
    have df : Differentiable ℂ f := by unfold f; fun_prop
    have nz : ∀ x ∈ D, f x ≠ 0 := fun x hx => sep ho hs hr hf hx
    have di : DifferentiableOn ℂ (fun x => (f x)⁻¹) D := df.differentiableOn.inv nz
    obtain ⟨b,hb'⟩ := hk.exists_bound_of_continuousOn (di.continuousOn.mono hkD)
    have ev : ∀ᶠ x in 𝓝 w, ‖f x‖ * b < 1 :=
      (df.continuous.continuousAt.norm.mul continuousAt_const).eventually
        (gt_mem_nhds (by simp [f]))
    obtain ⟨x,hx,hlt⟩ := (freq.and_eventually ev).exists
    have hi := hx.2 _ di b hb'
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (norm_pos_iff.mpr (nz x hx.1)), mul_comm] at hi
    exact hlt.not_ge hi
  refine ⟨hwd, fun f hd b h => ?_⟩
  exact isClosed_Iic.mem_of_frequently_of_tendsto
    (freq.mono fun _ hx => hx.2 f hd b h)
    ((hd.continuousOn.continuousAt (ho.mem_nhds hwd)).norm)

/- Strict differentiability gives a single inward direction that works at all nearby points. -/
omit [FiniteDimensional ℂ E] in
private lemma decrease (hr : Defining D r) (hw : w ∈ frontier D)
    {u : E} (hu : fderiv ℝ r w u < 0) :
    ∀ᶠ q : E × ℝ in 𝓝 (w, 0), 0 < q.2 → r (q.1 + q.2 • u) < r q.1 := by
  let A := fderiv ℝ r w
  obtain ⟨c,hc,hcu⟩ : ∃ c : ℝ, 0 < c ∧ c * ‖u‖ < -A u := by
    simpa only [mul_comm] using exists_pos_mul_lt (neg_pos.mpr hu) ‖u‖
  have lim : Tendsto (fun q : E × ℝ => (q.1 + q.2 • u, q.1)) (𝓝 (w,0)) (𝓝 (w,w)) := by
    simpa using (show Continuous (fun q : E × ℝ => (q.1 + q.2 • u, q.1)) by fun_prop).tendsto (w,0)
  filter_upwards [lim.eventually (((hr w hw).1.hasStrictFDerivAt one_ne_zero).isLittleO.bound hc)]
    with q h hq
  change ‖r (q.1 + q.2 • u) - r q.1 - A (q.1 + q.2 • u - q.1)‖ ≤ c * ‖q.1 + q.2 • u - q.1‖ at h
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs q.2,
    abs_of_pos hq, Real.norm_eq_abs] at h
  nlinarith [le_abs_self (r (q.1 + q.2 • u) - r q.1 - q.2 * A u),
    mul_lt_mul_of_pos_left hcu hq]

omit [FiniteDimensional ℂ E] in
private lemma inward (h : L r w v ≠ 0) :
    ∃ a : ℂ, fderiv ℝ r w (a • v) < 0 := by
  refine ⟨-(L r w v)⁻¹, ?_⟩
  have e : L r w (-(L r w v)⁻¹ • v) = -1 := by rw [map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ h]
  rw [← StrongDual.re_extendRCLike_apply (𝕜 := ℂ)]
  change (L r w _).re < 0
  rw [e]
  simp

omit [FiniteDimensional ℂ E] in
private lemma transv (ho : IsOpen D) (hs : Strong D) (hr : Defining D r)
    (hp : p ∈ D) {t : ℂ} (ht : line p v t ∈ frontier D) : L r (line p v t) v ≠ 0 := by
  intro hz
  apply sep ho hs hr ht hp
  unfold line at hz ⊢
  rw [add_sub_cancel_left, map_smul, hz, smul_zero]

omit [FiniteDimensional ℂ E] in
private lemma move (hr : Defining D r) (hw : w ∈ frontier D)
    {u : E} (hu : fderiv ℝ r w u < 0) {R : ℝ → Prop} (hR : ∀ᶠ t in 𝓝 0, R t) :
    ∃ b : ℝ, 0 < b ∧ R b ∧ w + b • u ∈ D ∧
      ∀ᶠ x in 𝓝 w, x ∈ D → ∀ t ∈ Icc (0:ℝ) b, x + t • u ∈ D := by
  have h := (hr w hw).2.2
  have near : Tendsto (fun q : E × ℝ => q.1 + q.2 • u) (𝓝 (w,0)) (𝓝 w) := by
    simpa using (show Continuous (fun q : E × ℝ => q.1 + q.2 • u) by fun_prop).tendsto (w,0)
  have ev := (decrease hr hw hu).and (near.eventually h)
  rw [nhds_prod_eq, eventually_prod_iff] at ev
  obtain ⟨P,hP,Q,hQ,hpq⟩ := ev
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp (hQ.and hR)
  obtain ⟨b,hb,hba⟩ := exists_between ha
  have hq : ∀ t ∈ Icc (0:ℝ) b, Q t := fun t ht => (ha' (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hba)).1
  have g := hpq hP.self_of_nhds (hq b (right_mem_Icc.mpr hb.le))
  refine ⟨b,hb,(ha' (y := b) (by simpa [Real.dist_eq,abs_of_pos hb] using hba)).2,g.2.1.mpr ((g.1 hb).trans_eq (h.self_of_nhds.2.mp hw)), ?_⟩
  filter_upwards [hP,h] with x hx hx' hd t ht
  rcases ht.1.eq_or_lt with e|e
  · simpa [← e]
  have k := hpq hx (hq t ht)
  exact k.2.1.mpr ((k.1 e).trans (hx'.1.mp hd))

omit [FiniteDimensional ℂ E] in
private lemma lineCont (p v : E) : Continuous (line p v) := by unfold line; fun_prop

/- Translate nearby interior parameters by a common step, then join inside the open slice. -/
omit [FiniteDimensional ℂ E] in
private lemma localJoin (ho : IsOpen D) (hs : Strong D) (hp : p ∈ D)
    {t : ℂ} (ht : line p v t ∈ closure D) :
    ∃ c ∈ line p v ⁻¹' D, ∀ᶠ s in 𝓝 t, s ∈ line p v ⁻¹' D → JoinedIn (line p v ⁻¹' D) s c := by
  let S := line p v ⁻¹' D
  have op : IsOpen S := ho.preimage (lineCont p v)
  have nb (c : ℂ) (hc : c ∈ S) : ∀ᶠ s in 𝓝 c, JoinedIn S s c := by
    filter_upwards [(op.pathComponentIn c).mem_nhds (show c ∈ pathComponentIn S c from JoinedIn.refl hc)]
      with s h
    exact (show JoinedIn S c s from h).symm
  by_cases h : line p v t ∈ D
  · exact ⟨t,h,(nb t h).mono fun _ g _ => g⟩
  have hf : line p v t ∈ frontier D := ho.frontier_eq.symm ▸ (show line p v t ∈ closure D \ D from ⟨ht,h⟩)
  obtain ⟨r,hr⟩ := hs.1
  obtain ⟨a,ha⟩ := inward (transv ho hs hr hp hf)
  obtain ⟨b,hb,_,hc,hm⟩ := move hr hf ha (Eventually.of_forall fun _ => trivial)
  have eq (s : ℂ) (u : ℝ) : line p v (s + u • a) = line p v s + u • (a • v) := by
    unfold line
    rw [add_smul, add_assoc, smul_assoc]
  rw [← eq] at hc
  refine ⟨_,hc,?_⟩
  have g := (show Continuous (fun s : ℂ => s + b • a) by fun_prop).tendsto t
  filter_upwards [g.eventually (nb _ hc), ((lineCont p v).tendsto t).eventually hm] with s hj hk hd
  apply JoinedIn.trans _ hj
  let f := fun u : ℝ => s + u • a
  have pa : IsPathConnected (f '' Icc 0 b) :=
    (convex_Icc (0:ℝ) b).isPathConnected (nonempty_Icc.mpr hb.le) |>.image' (show Continuous f by unfold f; fun_prop).continuousOn
  apply (pa.joinedIn s (show s ∈ f '' Icc 0 b from ⟨0,left_mem_Icc.mpr hb.le,by simp [f]⟩)
    _ (show s + b • a ∈ f '' Icc 0 b from ⟨b,right_mem_Icc.mpr hb.le,rfl⟩)).mono
  rintro _ ⟨u,hu,rfl⟩
  change line p v (s + u • a) ∈ D
  rw [eq]
  exact hk hd u hu

omit [FiniteDimensional ℂ E] in
private lemma denseLine (ho : IsOpen D) (hs : Strong D) (hp : p ∈ D) :
    line p v ⁻¹' closure D ⊆ closure (line p v ⁻¹' D) := by
  intro t ht
  by_cases h : line p v t ∈ D
  · exact subset_closure h
  have hf : line p v t ∈ frontier D := by rw [ho.frontier_eq]; exact ⟨ht,h⟩
  obtain ⟨r,hr⟩ := hs.1
  obtain ⟨a,ha⟩ := inward (transv ho hs hr hp hf)
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have g : Tendsto (fun b : ℝ => t + b • a) (𝓝 0) (𝓝 t) := by
    simpa using (show Continuous (fun b : ℝ => t + b • a) by fun_prop).tendsto 0
  obtain ⟨b,_,hu,hc,_⟩ := move hr hf ha (g.eventually (eventually_mem_set.mpr hU))
  refine ⟨t + b • a,hu,?_⟩
  change p + (t + b • a) • v ∈ D
  rw [add_smul, ← add_assoc, smul_assoc]
  exact hc

private lemma tube {F : Type} [TopologicalSpace F] {K : Set ℂ} (hk : IsCompact K)
    {U : Set (F × ℂ)} (hu : IsOpen U) {x : F} (hx : ∀ t ∈ K, (x,t) ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, (y,t) ∈ U := by
  obtain ⟨A,B,ha,_,hx',hk',hab⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hk hu (by rintro ⟨y,t⟩ ⟨hy,ht⟩; change y = x at hy; subst y; exact hx t ht)
  filter_upwards [ha.mem_nhds (hx' rfl)] with y hy t ht
  exact hab ⟨hy,hk' ht⟩

/- Boundedness makes the closed fibers upper semicontinuous away from the zero direction. -/
private lemma upper (hb : Bornology.IsBounded D) (hv : v ≠ 0)
    {U : Set ℂ} (hu : IsOpen U) (hs : line p v ⁻¹' closure D ⊆ U) :
    ∀ᶠ y in 𝓝 v, line p y ⁻¹' D ⊆ U := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (show Continuous (fun z : E => z - p) by fun_prop).continuousOn
  let W := {q : E × ℂ | q.2 ∈ U ∨ line p q.1 q.2 ∉ closure D}
  have op : IsOpen W := (hu.preimage continuous_snd).union
    (isClosed_closure.isOpen_compl.preimage (show Continuous (fun q : E × ℂ => line p q.1 q.2) by unfold line; fun_prop))
  have hpos := half_pos (norm_pos_iff.mpr hv)
  have ev := tube (isCompact_closedBall (0:ℂ) (M / (‖v‖ / 2))) op
    (x := v) (fun t _ => or_iff_not_imp_right.mpr fun hn => hs (not_not.mp hn))
  filter_upwards [ev, continuous_norm.continuousAt.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hv)))]
    with y hy hy' t ht
  apply (hy t ?_).resolve_right (not_not.mpr (subset_closure ht))
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ hpos]
  have h := hM _ (subset_closure ht)
  change ‖p + t • y - p‖ ≤ M at h
  rw [add_sub_cancel_left,norm_smul] at h
  exact (mul_le_mul_of_nonneg_left hy'.le (norm_nonneg t)).trans h

omit [FiniteDimensional ℂ E] in
private lemma stable {v : E} (ho : IsOpen D) (h : JoinedIn (line p v ⁻¹' D) 0 1) :
    ∀ᶠ y in 𝓝 v, JoinedIn (line p y ⁻¹' D) 0 1 := by
  have op := ho.preimage (show Continuous (fun q : E × ℂ => line p q.1 q.2) by unfold line; fun_prop)
  have ev := tube (isCompact_range h.somePath.continuous) op (x := v)
    (by rintro _ ⟨t,rfl⟩; exact h.somePath_mem t)
  filter_upwards [ev] with y hy
  exact ⟨h.somePath, fun t => hy _ ⟨t,rfl⟩⟩

/- Two path components cannot meet even at the boundary. Separate their closures and use the tube argument. -/
private lemma unstable (ho : IsOpen D) (hs : Strong D) (hb : Bornology.IsBounded D)
    (hp : p ∈ D) (hq : p + v ∈ D) (hn : ¬ JoinedIn (line p v ⁻¹' D) 0 1) :
    ∀ᶠ y in 𝓝 v, ¬ JoinedIn (line p y ⁻¹' D) 0 1 := by
  let S := line p v ⁻¹' D
  have h0 : (0:ℂ) ∈ S := by simp [S,line,hp]
  have h1 : (1:ℂ) ∈ S := by simp [S,line,hq]
  have hv : v ≠ 0 := by
    intro e
    apply hn
    have he : line p v ⁻¹' D = univ := by ext; simp [e,line,hp]
    rw [he]
    exact (convex_univ (𝕜 := ℝ)).isPathConnected univ_nonempty |>.joinedIn _ trivial _ trivial
  let A := {t ∈ S | JoinedIn S 0 t}
  let B := S \ A
  have dis : Disjoint (closure A) (closure B) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    have hd : line p v t ∈ closure D :=
      closure_minimal (show A ⊆ line p v ⁻¹' closure D from fun _ h => subset_closure h.1)
        (isClosed_closure.preimage (lineCont p v)) ht
    obtain ⟨c,_,hc⟩ := localJoin ho hs hp hd
    obtain ⟨x,hx,hxc⟩ := ((mem_closure_iff_frequently.mp ht).and_eventually hc).exists
    obtain ⟨y,hy,hyc⟩ := ((mem_closure_iff_frequently.mp ht').and_eventually hc).exists
    exact hy.2 ⟨hy.1,(hx.2.trans (hxc hx.1)).trans (hyc hy.1).symm⟩
  obtain ⟨U,V,hu,hv',ha,hb',huv⟩ := normal_separation isClosed_closure isClosed_closure dis
  have sub : line p v ⁻¹' closure D ⊆ U ∪ V := by
    apply (denseLine ho hs hp).trans
    have e : S = A ∪ B := by unfold B A; grind
    change closure S ⊆ _
    rw [e,closure_union]
    exact union_subset_union ha hb'
  filter_upwards [upper hb hv (hu.union hv') sub] with y hy hj
  have hU : (0:ℂ) ∈ U := ha (subset_closure ⟨h0,JoinedIn.refl h0⟩)
  have hV : (1:ℂ) ∈ V := hb' (subset_closure ⟨h1,fun h => hn h.2⟩)
  have hsub : range hj.somePath ⊆ U ∪ V := by rintro _ ⟨t,rfl⟩; exact hy (hj.somePath_mem t)
  have hh := (isPreconnected_range hj.somePath.continuous).subset_left_of_subset_union hu hv' huv hsub
    ⟨0,⟨0,hj.somePath.source⟩,hU⟩
  exact Set.disjoint_left.mp huv (hh ⟨1,hj.somePath.target⟩) hV

/- Continue the relation joining parameters zero and one over the connected set of admissible displacements. -/
private lemma join (ho : IsOpen D) (hs : Strong D) (hb : Bornology.IsBounded D)
    (hc : IsPreconnected D) (hp : p ∈ D) (hq : p + v ∈ D) :
    JoinedIn (line p v ⁻¹' D) 0 1 := by
  let A := {y : E | JoinedIn (line p y ⁻¹' D) 0 1}
  let B := {y : E | p + y ∈ D}
  have op : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ h => stable ho h
  have op' : IsOpen (B \ A) := by
    have ob : IsOpen B := ho.preimage (continuous_const.add continuous_id)
    exact isOpen_iff_mem_nhds.mpr fun _ h =>
      inter_mem (ob.mem_nhds h.1) (unstable ho hs hb hp h.1 h.2)
  have pc : IsPreconnected B := by
    have e : B = (fun x => x - p) '' D := by
      ext y
      constructor
      · intro h
        exact ⟨p+y,h,add_sub_cancel_left _ _⟩
      · rintro ⟨x,hx,rfl⟩
        change p + (x - p) ∈ D
        simpa using hx
    rw [e]
    exact hc.image _ (by fun_prop)
  have ha : (0:E) ∈ A := by
    change JoinedIn (line p 0 ⁻¹' D) 0 1
    rw [show line p (0:E) ⁻¹' D = univ by ext; simp [line,hp]]
    exact (convex_univ (𝕜 := ℝ)).isPathConnected univ_nonempty |>.joinedIn _ trivial _ trivial
  exact pc.subset_left_of_subset_union op op' (by grind) (by grind)
    ⟨0,by simpa [B],ha⟩ hq

private lemma slices (ho : IsOpen D) (hs : Strong D) (hb : Bornology.IsBounded D)
    (hc : IsPreconnected D) (p v : E) : IsPreconnected (line p v ⁻¹' D) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hu hv hcov hdis
  by_cases ne : (line p v ⁻¹' D).Nonempty
  · obtain ⟨s,hs'⟩ := ne
    have all (t : ℂ) (ht : line p v t ∈ D) : JoinedIn (line p v ⁻¹' D) s t := by
      have eq (z : ℂ) : line (line p v s) ((t-s) • v) z = line p v (s + z * (t-s)) := by
        unfold line; rw [add_smul,mul_smul,add_assoc]
      have j := join (v := (t-s) • v) ho hs hb hc hs' (by
        simpa [line, sub_smul, ← add_assoc, add_comm, add_left_comm] using ht)
      have m := j.map (show Continuous (fun z : ℂ => s + z * (t-s)) by fun_prop)
      simp only [zero_mul,add_zero,one_mul,add_sub_cancel] at m
      apply m.mono
      rintro _ ⟨z,hz,rfl⟩
      change line p v (s + z * (t-s)) ∈ D
      rw [← eq]; exact hz
    have pa : IsPathConnected (line p v ⁻¹' D) := ⟨s,hs',fun t ht => all t ht⟩
    exact isPreconnected_iff_subset_of_disjoint.mp pa.isConnected.2 U V hu hv hcov hdis
  · exact Or.inl (fun x hx => (ne ⟨x,hx⟩).elim)

omit [FiniteDimensional ℂ E] in
private lemma signs (hr : Defining D r) (hw : w ∈ frontier D)
    {u : E} (hu : fderiv ℝ r w u < 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → r (w + t • u) < 0 ∧ 0 < r (w + (-t) • u) := by
  have h0 := (hr w hw).2.2.self_of_nhds.2.mp hw
  have h1 := (show Continuous (fun t : ℝ => (w,t)) by fun_prop).tendsto 0
  have h2 : Tendsto (fun t : ℝ => (w + (-t) • u,t)) (𝓝 0) (𝓝 (w,0)) := by
    simpa using (show Continuous (fun t : ℝ => (w + (-t) • u,t)) by fun_prop).tendsto 0
  have dec := decrease hr hw hu
  filter_upwards [h1.eventually dec,h2.eventually dec] with t ha hb ht
  exact ⟨(ha ht).trans_eq h0, by simpa [neg_smul,h0] using hb ht⟩

/- At a local boundary maximum of Re f the complex tangent contains ker f. Otherwise moving along a kernel direction restores the boundary after increasing Re f. -/
omit [FiniteDimensional ℂ E] in
private lemma critical (hr : Defining D r) (hw : w ∈ frontier D)
    (f : E →L[ℂ] ℂ) (hf : f v = 0) {m : E} (hm : f m = 1)
    (hmax : ∀ᶠ x in 𝓝 w, x ∈ frontier D → (f x).re ≤ (f w).re) :
    L r w v = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := inward hn
  let u := a • v
  let g := fun q : ℝ × ℝ => w + q.1 • m + q.2 • u
  have cg : Continuous g := by unfold g; fun_prop
  have hg : Tendsto g (𝓝 (0,0)) (𝓝 w) := by simpa [g] using cg.tendsto (0,0)
  have cn : ∀ᶠ x in 𝓝 w, ContinuousAt r x :=
    ((hr w hw).1.eventually (by simp)).mono fun _ h => h.continuousAt
  have ev := hg.eventually ((hmax.and (hr w hw).2.2).and cn)
  rw [nhds_prod_eq,eventually_prod_iff] at ev
  obtain ⟨P,hP,Q,hQ,hpq⟩ := ev
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp hQ
  obtain ⟨b,hb,hs,hbd⟩ := ((signs hr hw ha).and (gt_mem_nhds hd)).exists_gt
  have hq (s : ℝ) (h : s ∈ Icc (-b) b) : Q s := by
    apply hd'
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [h.1,h.2]
  have cc (s : ℝ) (h : s ∈ Icc (-b) b) : ContinuousAt (fun t => r (g (t,s))) 0 :=
    (hpq hP.self_of_nhds (hq s h)).2.comp (f := fun t => g (t,s)) (by fun_prop)
  have hb' : -b ≤ b := by linarith
  have ec := (cc b (right_mem_Icc.mpr hb')).eventually
    (gt_mem_nhds (show r (g (0,b)) < 0 by simpa [g,u] using (hs hb).1))
  have ed := (cc (-b) (left_mem_Icc.mpr hb')).eventually
    (lt_mem_nhds (show 0 < r (g (0,-b)) by simpa [g,u] using (hs hb).2))
  obtain ⟨t,ht,htP,htc,htd⟩ := (hP.and (ec.and ed)).exists_gt
  have cr : ContinuousOn (fun s => r (g (t,s))) (Icc (-b) b) :=
    fun s h => ((hpq htP (hq s h)).2.comp (f := fun s => g (t,s)) (by fun_prop)).continuousWithinAt
  obtain ⟨s,hse,he⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr hb') (left_mem_Icc.mpr hb') cr (show (0:ℝ) ∈ Icc _ _ from ⟨htc.le,htd.le⟩)
  have hh := (hpq htP (hq s hse)).1
  have hle := hh.1 (hh.2.2.mpr he)
  simp [g,u, map_add, f.map_smul_of_tower, hf, hm, Complex.real_smul] at hle
  linarith

private lemma dual {v : E} (hn : 1 < Module.finrank ℂ E) (hv : v ≠ 0) :
    ∃ f : E →L[ℂ] ℂ, f v = 0 ∧ ∃ m, f m = 1 := by
  let N := Submodule.span ℂ ({v} : Set E)
  have lt : N < ⊤ := Submodule.lt_top_of_finrank_lt_finrank (by
    unfold N; rw [finrank_span_singleton hv]; exact hn)
  obtain ⟨f,hf,hker⟩ := N.exists_le_ker_of_lt_top lt
  obtain ⟨m,hm⟩ : ∃ m, f m ≠ 0 := by
    by_contra! h
    exact hf (by ext x; exact h x)
  refine ⟨f.toContinuousLinearMap, hker (Submodule.subset_span (mem_singleton v)), (f m)⁻¹ • m, ?_⟩
  change f _ = 1
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hm]

private lemma far {S U V : Set ℂ} (hS : Bornology.IsBounded S)
    (hu : IsOpen U) (hv : IsOpen V) (cov : Sᶜ ⊆ U ∪ V) (dis : Sᶜ ∩ (U ∩ V) = ∅) :
    Bornology.IsBounded (Sᶜ ∩ U) ∨ Bornology.IsBounded (Sᶜ ∩ V) := by
  obtain ⟨R,hR⟩ := hS.exists_norm_le
  let T := Complex.ofReal '' Ioi (max R 0)
  have pc : IsPreconnected T := isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn
  have sub : T ⊆ Sᶜ := by
    rintro _ ⟨r,hr,rfl⟩ h
    have h' := hR _ h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_of_le_of_lt (le_max_right _ _) hr)] at h'
    exact (lt_of_le_of_lt (le_max_left _ _) hr).not_ge h'
  have bound (A B : Set ℂ) (ha : IsOpen A) (hb : IsOpen B)
      (c : Sᶜ ⊆ A ∪ B) (d : Sᶜ ∩ (A ∩ B) = ∅) (h : T ⊆ A) :
      Bornology.IsBounded (Sᶜ ∩ B) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max R 0, ?_⟩
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_contra! g
    have ss : sphere (0:ℂ) ‖z‖ ⊆ Sᶜ := by
      intro x hx hx'
      rw [mem_sphere,dist_zero_right] at hx
      exact (lt_of_le_of_lt (le_max_left _ _) g).not_ge (hx ▸ hR x hx')
    have dz : ∀ x ∈ Sᶜ, x ∈ A → x ∉ B := fun x hx h1 h2 =>
      Set.notMem_empty x (d ▸ (show x ∈ Sᶜ ∩ (A ∩ B) from ⟨hx,h1,h2⟩))
    have sp := isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ) ‖z‖
    have alt := isPreconnected_iff_subset_of_disjoint.mp sp A B ha hb (ss.trans c)
      (eq_empty_of_forall_notMem fun x h' => dz x (ss h'.1) h'.2.1 h'.2.2)
    rcases alt with l|l
    · exact dz z hz.1 (l (by simp)) hz.2
    · have e : (↑‖z‖ : ℂ) ∈ sphere (0:ℂ) ‖z‖ := by simp
      exact dz _ (ss e) (h ⟨_,g,rfl⟩) (l e)
  rcases isPreconnected_iff_subset_of_disjoint.mp pc U V hu hv (sub.trans cov)
    (eq_empty_of_forall_notMem fun x h => Set.notMem_empty x
      (dis ▸ (show x ∈ Sᶜ ∩ (U ∩ V) from ⟨sub h.1,h.2⟩))) with h|h
  · exact Or.inr (bound U V hu hv cov dis h)
  · exact Or.inl (bound V U hv hu (by rwa [union_comm]) (by rwa [inter_comm V]) h)

/- A bounded side K of a separation of the plane complement meets the boundary. Maximize Re f on pairs of boundary points and parameters in K incident to their complex tangent hyperplanes. The intersection parameter varies continuously near the maximizer, so this is a local boundary maximum, contradicting transversality. -/
private lemma noHole (ho : IsOpen D) (hb : Bornology.IsBounded D) (hs : Strong D)
    (hn : 1 < Module.finrank ℂ E) (hv : v ≠ 0) {s : ℂ} (hs' : line p v s ∈ D)
    {U V : Set ℂ} (hu : IsOpen U) (hv' : IsOpen V)
    (cov : (line p v ⁻¹' D)ᶜ ⊆ U ∪ V)
    (dis : (line p v ⁻¹' D)ᶜ ∩ (U ∩ V) = ∅)
    (bd : Bornology.IsBounded ((line p v ⁻¹' D)ᶜ ∩ V)) :
    (line p v ⁻¹' D)ᶜ ⊆ U := by
  let S := line p v ⁻¹' D
  let K := Sᶜ ∩ V
  have op : IsOpen S := ho.preimage (lineCont p v)
  have ck : IsClosed K := by
    have e : K = Sᶜ \ U := by
      ext x
      exact ⟨fun h => ⟨h.1,fun g => Set.notMem_empty x
        (dis ▸ (show x ∈ (line p v ⁻¹' D)ᶜ ∩ (U ∩ V) from ⟨h.1,g,h.2⟩))⟩,
        fun h => ⟨h.1,(cov h.1).resolve_left h.2⟩⟩
    rw [e]
    exact op.isClosed_compl.sdiff hu
  by_contra nsub
  obtain ⟨z,hz,hnz⟩ := Set.not_subset.mp nsub
  have ne : K.Nonempty := ⟨z,hz,(cov hz).resolve_left hnz⟩
  obtain ⟨t,ht,hcl⟩ : ∃ t ∈ K, t ∈ closure S := by
    by_contra! neg
    have ok : IsOpen K := by
      apply isOpen_iff_mem_nhds.mpr
      intro x hx
      exact inter_mem (mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds (neg x hx))
        (compl_subset_compl.mpr subset_closure)) (hv'.mem_nhds hx.2)
    have h : s ∈ K := (IsClopen.eq_univ ⟨ck,ok⟩ ne).symm ▸ mem_univ s
    exact h.1 hs'
  have ht' : line p v t ∈ frontier D := by
    rw [ho.frontier_eq]
    exact ⟨closure_minimal (show S ⊆ line p v ⁻¹' closure D from fun _ h => subset_closure h)
      (isClosed_closure.preimage (lineCont p v)) hcl,ht.1⟩
  obtain ⟨r,hr⟩ := hs.1
  let F := frontier D ×ˢ K
  let A := fun q : E × ℂ => L r q.1 (q.1 - p)
  let B := fun q : E × ℂ => q.2 * L r q.1 v
  have ca : ContinuousOn A F := fun q h =>
    ((lc hr h.1 (show Continuous (fun x => x - p) by fun_prop)).comp
      (f := Prod.fst) continuousAt_fst).continuousWithinAt
  have cb : ContinuousOn B F := fun q h =>
    (continuousAt_snd.mul ((lc hr h.1 (continuous_const (y := v))).comp
      (f := Prod.fst) continuousAt_fst)).continuousWithinAt
  have cf : IsCompact F :=
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod
      (Metric.isCompact_iff_isClosed_bounded.mpr ⟨ck,bd⟩)
  let M := {q ∈ F | A q = B q}
  have cm : IsCompact M := cf.of_isClosed_subset (cf.isClosed.isClosed_eq ca cb) (fun _ h => h.1)
  have nm : M.Nonempty := by
    refine ⟨(line p v t,t),⟨ht',ht⟩,?_⟩
    simp [A,B,line]
  obtain ⟨f,hf,m,hm⟩ := dual hn hv
  obtain ⟨⟨w,b⟩,⟨⟨hw,hb'⟩,he⟩,hmax⟩ := cm.exists_isMaxOn nm
    (show Continuous (fun q : E × ℂ => (f q.1).re) by fun_prop).continuousOn
  change L r w (w - p) = b * L r w v at he
  have nz : L r w v ≠ 0 := by
    intro h
    apply sep ho hs hr hw hs'
    rw [line, ← sub_sub, map_sub, map_smul, he,h]
    simp
  have rat := (lc hr hw (show Continuous (fun x => x - p) by fun_prop)).div
    (lc hr hw (continuous_const (y := v))) nz
  have val : L r w (w - p) / L r w v ∈ V := by rw [he,mul_div_cancel_right₀ _ nz]; exact hb'.2
  apply nz
  apply critical hr hw f hf hm
  filter_upwards [rat.eventually (hv'.eventually_mem val),
    (lc hr hw (continuous_const (y := v))).eventually_ne nz] with x hx hx' hxf
  let c := L r x (x - p) / L r x v
  have ec : L r x (x - p) = c * L r x v := (div_mul_cancel₀ _ hx').symm
  have hc : c ∈ K := by
    refine ⟨fun h => sep ho hs hr hxf (show line p v c ∈ D from h) ?_,hx⟩
    rw [line, ← sub_sub, map_sub, map_smul, ec, smul_eq_mul, sub_self]
  exact hmax (show (x,c) ∈ M from ⟨⟨hxf,hc⟩,ec⟩)

private lemma outside (ho : IsOpen D) (hb : Bornology.IsBounded D) (hs : Strong D)
    (hn : 1 < Module.finrank ℂ E) (p v : E) (hv : v ≠ 0) :
    IsPreconnected (line p v ⁻¹' D)ᶜ := by
  by_cases ne : (line p v ⁻¹' D).Nonempty
  · obtain ⟨s,hs'⟩ := ne
    obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
      (show Continuous (fun x : E => x - p) by fun_prop).continuousOn
    have bd : Bornology.IsBounded (line p v ⁻¹' D) := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M / ‖v‖,?_⟩
      intro t ht
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ (norm_pos_iff.mpr hv)]
      have hh := hM (line p v t) (subset_closure ht)
      simpa [line,norm_smul] using hh
    rw [isPreconnected_iff_subset_of_disjoint]
    intro U V hu hv' cov dis
    rcases far bd hu hv' cov dis with h|h
    · exact Or.inr (noHole ho hb hs hn hv (p := p) (s := s) hs' hv' hu
        (by rwa [union_comm]) (by rwa [inter_comm V]) h)
    · exact Or.inl (noHole ho hb hs hn hv (p := p) (s := s) hs' hu hv' cov dis h)
  · rw [Set.not_nonempty_iff_eq_empty.mp ne,compl_empty]
    exact isPreconnected_univ

private def ann : Set ℂ := {z | ‖z‖ ∈ Ioo (1:ℝ) 2}

private lemma oa : IsOpen ann := isOpen_Ioo.preimage continuous_norm

private lemma ac : closure ann = {z : ℂ | ‖z‖ ∈ Icc (1:ℝ) 2} := by
  refine Subset.antisymm (closure_minimal ?_ (isClosed_Icc.preimage continuous_norm)) ?_
  · exact fun x h => Ioo_subset_Icc_self (show ‖x‖ ∈ Ioo (1:ℝ) 2 from h)
  intro z hz
  change ‖z‖ ∈ Icc (1:ℝ) 2 at hz
  have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz.1
  let f := fun x : ℝ => (x / ‖z‖) • z
  have cf : Continuous f := by unfold f; fun_prop
  have he : f ‖z‖ = z := by simp [f,hn.ne']
  have m : MapsTo f (Ioo 1 2) ann := by
    intro x hx
    have h : 0 < x := lt_trans zero_lt_one hx.1
    change ‖(x / ‖z‖) • z‖ ∈ Ioo (1:ℝ) 2
    rwa [norm_smul_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
  rw [← closure_Ioo (by norm_num : (1:ℝ) ≠ 2)] at hz
  exact he ▸ m.closure cf hz

private lemma af (z : ℂ) : z ∈ frontier ann ↔ ‖z‖ = 1 ∨ ‖z‖ = 2 := by
  rw [oa.frontier_eq,ac]
  simp only [Set.mem_sdiff,mem_ofPred_eq,ann,mem_Ioo,mem_Icc]
  grind

private def rho (z : ℂ) := (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 4)

private lemma reg : Defining ann rho := by
  intro w hw
  have nd : ContDiff ℝ 1 (fun x : ℂ => ‖x‖ ^ 2) := contDiff_id.norm_sq ℝ
  refine ⟨((nd.sub contDiff_const).mul (nd.sub contDiff_const)).contDiffAt,?_,?_⟩
  · have h := (hasFDerivAt_id (𝕜 := ℝ) w).norm_sq
    have hr := ((h.sub_const 1).mul (h.sub_const 4)).fderiv
    unfold rho
    change fderiv ℝ (fun x : ℂ => (‖id x‖ ^ 2 - 1) * (‖id x‖ ^ 2 - 4)) w ≠ 0
    simp only [Pi.mul_def] at hr
    rw [hr]
    intro e
    have g := DFunLike.congr_fun e w
    rcases (af w).mp hw with h|h <;> norm_num [real_inner_self_eq_norm_sq,h] at g
  · apply Eventually.of_forall
    intro z
    rw [af]
    change (‖z‖ ∈ Ioo (1:ℝ) 2 ↔ rho z < 0) ∧ _
    simp only [mem_Ioo,rho,mul_eq_zero,sub_eq_zero]
    have nn := norm_nonneg z
    have hh : ‖z‖ ^ 2 = 1 ↔ ‖z‖ = 1 := by constructor <;> intro e <;> nlinarith
    have hh' : ‖z‖ ^ 2 = 4 ↔ ‖z‖ = 2 := by constructor <;> intro e <;> nlinarith
    rw [hh,hh',mul_neg_iff]
    refine ⟨?_,Iff.rfl⟩
    constructor
    · rintro ⟨h1,h2⟩
      left; constructor <;> nlinarith
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> constructor <;> nlinarith

private lemma ba : Bornology.IsBounded ann := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2,?_⟩
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  exact le_of_lt (show ‖z‖ ∈ Ioo (1:ℝ) 2 from hz).2

/- In dimension one the differential is a scalar. Its modulus has a positive minimum on the two boundary circles. -/
private lemma sa : Strong ann := by
  refine ⟨⟨rho,reg⟩,?_⟩
  intro r hr
  have cf := ba.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have ne : (frontier ann).Nonempty := ⟨1,(af _).mpr (Or.inl norm_one)⟩
  obtain ⟨x,hx,hm⟩ := cf.exists_isMinOn ne
    (show ContinuousOn (fun w => ‖L r w 1‖) (frontier ann) from
      fun w hw => (lc hr hw continuous_const).norm.continuousWithinAt)
  have eq (w z : ℂ) : L r w z = z * L r w 1 := by
    exact calc
      _ = L r w (z • (1:ℂ)) := by simp
      _ = _ := by rw [map_smul,smul_eq_mul]
  have nn : L r x 1 ≠ 0 := by
    intro h
    apply (hr x hx).2.1
    ext z
    have e := eq x z
    rw [h,mul_zero] at e
    rw [← StrongDual.re_extendRCLike_apply (𝕜 := ℂ)]
    change (L r x z).re = 0
    rw [e]; simp
  have hn := norm_pos_iff.mpr nn
  refine ⟨‖L r x 1‖ / 8,by positivity,?_⟩
  intro w hw z hz
  have b (u : ℂ) (h : u ∈ closure ann) : ‖u‖ ≤ 2 := by rw [ac] at h; exact h.2
  have distb : ‖w-z‖ ≤ 4 := by linarith [norm_sub_le w z,b w hw.1,b z hz]
  have low : ‖L r x 1‖ ≤ ‖L r w 1‖ := hm hw
  rw [eq w (w-z),norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right low (norm_nonneg (w-z)),
    mul_le_mul_of_nonneg_left distb (mul_nonneg hn.le (norm_nonneg (w-z)))]

private lemma ca : IsConnected ann := by
  let R := Complex.ofReal '' Ioo 1 2
  have sub : R ⊆ ann := by
    rintro _ ⟨x,hx,rfl⟩
    change ‖(x:ℂ)‖ ∈ Ioo (1:ℝ) 2
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one hx.1)]
  have nr : R.Nonempty := ⟨_,3/2,by norm_num, rfl⟩
  obtain ⟨a,ha⟩ := nr
  have pc : IsPreconnected R := isPreconnected_Ioo.image _ Complex.continuous_ofReal.continuousOn
  refine ⟨⟨a,sub ha⟩,?_⟩
  let F := fun z : ann => R ∪ sphere (0:ℂ) ‖z.val‖
  have e : ann = ⋃ z, F z := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,Or.inr (by simp)⟩
    · intro h
      obtain ⟨z,hz⟩ := mem_iUnion.mp h
      rcases hz with g|g
      · exact sub g
      · change ‖x‖ ∈ Ioo (1:ℝ) 2
        rw [mem_sphere,dist_zero_right] at g
        rw [g]; exact z.property
  exact e.symm ▸ (show IsPreconnected (⋃ z, F z) from
    isPreconnected_iUnion ⟨a,mem_iInter.mpr fun _ => Or.inl ha⟩ fun z =>
      pc.union (↑‖z.val‖ : ℂ) ⟨_,z.property,rfl⟩ (by simp)
        (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) _ _))

private lemma hole : ¬ IsPreconnected (line (0:ℂ) 1 ⁻¹' ann)ᶜ := by
  have e : line (0:ℂ) 1 ⁻¹' ann = ann := by ext; simp [line]
  rw [e]
  intro pc
  have a : (0:ℂ) ∈ annᶜ := by simp [ann]
  have b : (2:ℂ) ∈ annᶜ := by norm_num [ann]
  obtain ⟨x,hx,h⟩ := pc.intermediate_value a b continuous_norm.continuousOn
    (show (3/2:ℝ) ∈ Icc ‖(0:ℂ)‖ ‖(2:ℂ)‖ by norm_num)
  apply hx
  change ‖x‖ ∈ Ioo (1:ℝ) 2
  change ‖x‖ = 3/2 at h
  rw [h]
  norm_num

end OMA.S_mo_374289
open OMA.S_mo_374289

theorem OMA.solution : type_of% @OMA.S_mo_374289.main := by
  refine ⟨?_,?_,oa,ca,ba,sa,hole⟩
  · intro n r w z
    have h := (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr (w-z)
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    conv_lhs => rw [← h,map_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    simp only [L,StrongDual.extendRCLike_apply,RCLike.I_to_complex,Complex.coe_algebraMap,
      PiLp.sub_apply]
    ring
  · intro X _ _ _ D ho hc hs
    have sections : ∀ p v : X, v ≠ 0 → IsPreconnected (line p v ⁻¹' D) ∧
        (1 < Module.finrank ℂ X → IsPreconnected (line p v ⁻¹' D)ᶜ) := by
      intro p v hv
      by_cases h : D = univ
      · rw [h,preimage_univ,compl_univ]
        exact ⟨isPreconnected_univ,fun _ => isPreconnected_empty⟩
      have hb := finiteRadius ho hc hs h
      exact ⟨slices ho hs hb hc.2 p v,fun hn => outside ho hb hs hn p v hv⟩
    refine ⟨fun _ sub hk => hull ho hs hk sub, ?_, sections⟩
    intro K sub hk
    refine ⟨Hull D K,fun _ h => h.1,hull ho hs hk sub,?_⟩
    intro g hg hd hK z hz
    refine ⟨hd hz,?_⟩
    intro f hf b h
    have he := closure_ball (0:ℂ) (one_ne_zero : (1:ℝ) ≠ 0)
    have hm : MapsTo g (closure (ball 0 1)) D := he.symm ▸ hd
    have hc' : DiffContOnCl ℂ (f ∘ g) (ball 0 1) :=
      ⟨hf.comp hg.1 (fun _ h' => hm (subset_closure h')),hf.continuousOn.comp hg.2 hm⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc'
      (fun x hx => h _ (hK (by rwa [frontier_ball _ one_ne_zero] at hx))) (by rwa [he])
