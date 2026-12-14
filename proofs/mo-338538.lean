import OMAStatements.S_mo_338538

/-
Crux: For every real T > 0, every p x y z in the intrinsic metric circle AddCircle T,
and every real t with 0 ≤ t ≤ 1, if dist x z = t * dist x y and
dist z y = (1 - t) * dist x y, then
(1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2
  ≤ dist p z ^ 2.
-/

open Set Metric OMA.S_mo_338538

universe u v

private theorem circle_dist_coe_le (T a b : ℝ) :
    dist (a : AddCircle T) (b : AddCircle T) ≤ |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm.trans_eq (Real.norm_eq_abs _)

private theorem circle_dist_coe_eq {T : ℝ} (hT : 0 < T) {a b : ℝ}
    (h : |a - b| ≤ T / 2) :
    dist (a : AddCircle T) (b : AddCircle T) = |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact (AddCircle.norm_coe_eq_abs_iff T hT.ne').2 (by simpa [abs_of_pos hT] using h)

private theorem circle_short_lift {T : ℝ} (hT : 0 < T) (z x : AddCircle T) :
    ∃ a : ℝ, z + (a : AddCircle T) = x ∧ |a| = dist x z ∧ |a| ≤ T / 2 := by
  let _ : Fact (0 < T) := ⟨hT⟩
  have hmem : x - z ∈ ((↑) : ℝ → AddCircle T) '' Icc (-T / 2) (-T / 2 + T) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨a, ha, hax⟩ := hmem
  have hab : |a| ≤ T / 2 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  refine ⟨a, by rw [hax]; abel, ?_, hab⟩
  rw [dist_eq_norm, ← hax]
  exact ((AddCircle.norm_coe_eq_abs_iff T hT.ne').2 (by rwa [abs_of_pos hT])).symm

private theorem circle_comparison {T : ℝ} (hT : 0 < T) :
    LowerCurvatureComparison (AddCircle T) 0 := by
  intro p x y z t ht0 ht1 hxz hzy
  simp only
  obtain ⟨a, hxa, ha, _⟩ := circle_short_lift hT z x
  obtain ⟨b, hyb, hb, _⟩ := circle_short_lift hT z y
  obtain ⟨c, hpc, hc, _⟩ := circle_short_lift hT z p
  rw [hxz] at ha
  rw [dist_comm y z, hzy] at hb
  have hxy : dist x y = |a - b| := by
    apply le_antisymm
    · rw [← hxa, ← hyb, dist_add_left]
      exact circle_dist_coe_le T a b
    · calc
        |a - b| ≤ |a| + |b| := abs_sub _ _
        _ = dist x y := by rw [ha, hb]; ring
  have ha2 : a ^ 2 = (t * dist x y) ^ 2 := by rw [← sq_abs a, ha]
  have hb2 : b ^ 2 = ((1 - t) * dist x y) ^ 2 := by rw [← sq_abs b, hb]
  have hab2 : (a - b) ^ 2 = dist x y ^ 2 := by rw [← sq_abs (a - b), ← hxy]
  have hmeanSq : ((1 - t) * a + t * b) ^ 2 = 0 := by
    calc
      _ = (1 - t) * a ^ 2 + t * b ^ 2 - t * (1 - t) * (a - b) ^ 2 := by ring
      _ = 0 := by rw [ha2, hb2, hab2]; ring
  have hmean : (1 - t) * a + t * b = 0 := sq_eq_zero_iff.mp hmeanSq
  have hpx : dist p x ≤ |c - a| := by
    rw [← hpc, ← hxa, dist_add_left]
    exact circle_dist_coe_le T c a
  have hpy : dist p y ≤ |c - b| := by
    rw [← hpc, ← hyb, dist_add_left]
    exact circle_dist_coe_le T c b
  have hpx2 : dist p x ^ 2 ≤ (c - a) ^ 2 := by
    rw [← sq_abs (c - a)]
    exact pow_le_pow_left₀ dist_nonneg hpx 2
  have hpy2 : dist p y ^ 2 ≤ (c - b) ^ 2 := by
    rw [← sq_abs (c - b)]
    exact pow_le_pow_left₀ dist_nonneg hpy 2
  calc
    _ ≤ (1 - t) * (c - a) ^ 2 + t * (c - b) ^ 2 - t * (1 - t) * dist x y ^ 2 :=
      sub_le_sub_right
        (add_le_add (mul_le_mul_of_nonneg_left hpx2 (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hpy2 ht0)) _
    _ = (c - ((1 - t) * a + t * b)) ^ 2 := by rw [← hab2]; ring
    _ = dist p z ^ 2 := by rw [hmean, sub_zero, ← sq_abs c, hc]

private theorem circle_geodesic {T : ℝ} (hT : 0 < T) (x y : AddCircle T) :
    ∃ γ : ℝ → AddCircle T, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y := by
  obtain ⟨a, hay, ha, hshort⟩ := circle_short_lift hT x y
  refine ⟨fun t => x + ((t * a : ℝ) : AddCircle T), by simp, by simpa using hay, ?_⟩
  intro s hs t ht
  change dist (x + ((s * a : ℝ) : AddCircle T)) (x + ((t * a : ℝ) : AddCircle T)) = _
  have hst : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
  have hmul : |s * a - t * a| = |s - t| * |a| := by rw [← sub_mul, abs_mul]
  have hdiff : |s * a - t * a| ≤ T / 2 := by
    rw [hmul]
    calc
      _ ≤ 1 * |a| := mul_le_mul_of_nonneg_right hst (abs_nonneg a)
      _ ≤ T / 2 := by simpa using hshort
  rw [dist_add_left, circle_dist_coe_eq hT hdiff, hmul, ha, dist_comm y x]

private theorem circle_dim {T : ℝ} (hT : 0 < T) : dimH (univ : Set (AddCircle T)) = 1 := by
  let f : ℝ → AddCircle T := (↑)
  have hLip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [f, Real.dist_eq] using circle_dist_coe_le T x y
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨a, ha, _, _⟩ := circle_short_lift hT 0 x
    exact ⟨a, by simpa [f] using ha⟩
  apply le_antisymm
  · simpa [hsurj.range_eq, Real.dimH_univ] using hLip.dimH_range_le
  let J := Ioo (0 : ℝ) (T / 2)
  let g : J → AddCircle T := fun a => f a
  have hg : Isometry g := Isometry.of_dist_eq fun x y => by
    change dist (↑(x : ℝ) : AddCircle T) (↑(y : ℝ) : AddCircle T) = dist (x : ℝ) (y : ℝ)
    rw [Real.dist_eq]
    exact circle_dist_coe_eq hT (abs_le.mpr
      ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩)
  have hJ : dimH J = 1 := by
    have hm : T / 4 ∈ J := ⟨by positivity, by linarith⟩
    simpa using Real.dimH_of_mem_nhds (isOpen_Ioo.mem_nhds hm)
  have hJU : dimH (univ : Set J) = 1 := by
    rw [← isometry_subtype_coe.dimH_image, image_univ, Subtype.range_coe_subtype]
    exact hJ
  calc
    1 = dimH (g '' (univ : Set J)) := by rw [hg.dimH_image, hJU]
    _ ≤ dimH (univ : Set (AddCircle T)) := dimH_mono (subset_univ _)

private def circle_lift_iso (T : ℝ) : ULift.{u} (AddCircle T) ≃ᵢ AddCircle T where
  toEquiv := Equiv.ulift
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

private theorem circle_alexandrov {T : ℝ} (hT : 0 < T) :
    IsAlexandrov (ULift.{u} (AddCircle T)) 1 := by
  let _ : Fact (0 < T) := ⟨hT⟩
  refine ⟨inferInstance, inferInstance, ?_, ⟨0, le_rfl, ?_⟩, ?_⟩
  · intro x y
    obtain ⟨γ, h0, h1, hγ⟩ := circle_geodesic hT x.down y.down
    exact ⟨fun t => ULift.up (γ t), congrArg ULift.up h0, congrArg ULift.up h1, hγ⟩
  · intro p x y z
    exact circle_comparison hT p.down x.down y.down z.down
  · rw [(circle_lift_iso T).dimH_univ]
    simpa using circle_dim hT

private noncomputable def scale (i : ℕ) : ℝ := 1 + 1 / ((i : ℝ) + 1)

private noncomputable def period (i : ℕ) : ℝ := scale i * 2

private theorem scale_gt (i : ℕ) : 1 < scale i :=
  lt_add_of_pos_right _ (div_pos one_pos (by positivity))

private theorem period_gt (i : ℕ) : 2 < period i := by
  unfold period
  linarith [scale_gt i]

private theorem circle_rescale_dist {T s : ℝ} (hT : 0 < T) (hs : 0 < s)
    (x y : AddCircle T) :
    dist (AddCircle.equivAddCircle T (s * T) hT.ne' (mul_pos hs hT).ne' x)
        (AddCircle.equivAddCircle T (s * T) hT.ne' (mul_pos hs hT).ne' y) =
      s * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  obtain ⟨a⟩ := x - y
  change ‖AddCircle.equivAddCircle T (s * T) hT.ne' (mul_pos hs hT).ne'
    (a : AddCircle T)‖ = s * ‖(a : AddCircle T)‖
  rw [AddCircle.equivAddCircle_apply_mk]
  have hmul : a * (T⁻¹ * (s * T)) = s * a := by
    field_simp [hT.ne']
  rw [hmul, AddCircle.norm_coe_mul, abs_of_pos hs]

private theorem circle_converges :
    PointedGHConverges (fun i => ULift.{u} (AddCircle (period i)))
      (fun _ => ULift.up 0) (ULift.{v} (AddCircle (2 : ℝ))) (ULift.up 0) := by
  intro r ε _ hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun i hi => ?_⟩
  have hiε : 1 / ((i : ℝ) + 1) < ε := by
    have hi' : (N : ℝ) < i := by exact_mod_cast hi
    have hden : 0 < (i : ℝ) + 1 := by positivity
    have hbound : 1 / ε < (i : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at hbound
    rw [div_lt_iff₀ hden]
    linarith
  have hs : 0 < scale i := zero_lt_one.trans (scale_gt i)
  let e := AddCircle.equivAddCircle (2 : ℝ) (period i)
    (by norm_num) ((by norm_num : (0 : ℝ) < 2).trans (period_gt i)).ne'
  refine ⟨fun x y => e y.down = x.down, e.map_zero, ?_, ?_, ?_⟩
  · intro x _
    exact ⟨ULift.up (e.symm x.down), e.apply_symm_apply _⟩
  · intro y _
    exact ⟨ULift.up (e y.down), rfl⟩
  · intro x x' y y' hxy hxy'
    change |dist x.down x'.down - dist y.down y'.down| < ε
    change e y.down = x.down at hxy
    change e y'.down = x'.down at hxy'
    have hd : dist (e y.down) (e y'.down) = scale i * dist y.down y'.down :=
      circle_rescale_dist (by norm_num) hs _ _
    have hdle : dist y.down y'.down ≤ 1 := by
      rw [dist_eq_norm]
      simpa using AddCircle.norm_le_half_period (2 : ℝ)
        (x := y.down - y'.down) (by norm_num)
    have hds : scale i * dist y.down y'.down - dist y.down y'.down =
        (1 / ((i : ℝ) + 1)) * dist y.down y'.down := by unfold scale; ring
    have hnonneg : 0 ≤ 1 / ((i : ℝ) + 1) := by positivity
    rw [← hxy, ← hxy', hd, hds, abs_of_nonneg (mul_nonneg hnonneg dist_nonneg)]
    calc
      _ ≤ (1 / ((i : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hdle hnonneg
      _ < ε := by simpa using hiε

private noncomputable def circle_ball_arc {T : ℝ} (hT : 2 < T) :
    Icc (-1 : ℝ) 1 ≃ₜ closedBall (0 : AddCircle T) 1 := by
  have hT0 : 0 < T := by linarith
  letI : Fact (0 < T) := ⟨hT0⟩
  let f : Icc (-1 : ℝ) 1 → closedBall (0 : AddCircle T) 1 := fun a =>
    ⟨(a.1 : AddCircle T), mem_closedBall.mpr (by
      have hd := circle_dist_coe_le T a.1 0
      have ha : |a.1| ≤ 1 := abs_le.mpr (by exact a.2)
      simpa using (by simpa using hd : dist (a.1 : AddCircle T) 0 ≤ |a.1|).trans ha)⟩
  have hf : Continuous f :=
    ((AddCircle.continuous_mk' T).comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show a.1 ∈ Ico (-1 : ℝ) (-1 + T) from ⟨a.2.1, by linarith [a.2.2]⟩)
      (show b.1 ∈ Ico (-1 : ℝ) (-1 + T) from ⟨b.2.1, by linarith [b.2.2]⟩)).mp
      (congrArg Subtype.val hab)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a, ha, had, _⟩ := circle_short_lift hT0 0 x.1
    refine ⟨⟨a, abs_le.mp (had.trans_le x.2)⟩, Subtype.ext ?_⟩
    simpa [f] using ha
  letI : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

private theorem circle_punctured (x : AddCircle (2 : ℝ)) :
    IsPreconnected ({x}ᶜ : Set (AddCircle (2 : ℝ))) := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨a⟩ := x
  let f : ℝ → AddCircle (2 : ℝ) := (↑)
  have himage : f '' Ioo a (a + 2) = {f a}ᶜ := by
    ext x
    constructor
    · rintro ⟨b, hb, rfl⟩
      apply mem_compl_singleton_iff.mpr
      intro heq
      exact hb.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hb)
        (show a ∈ Ico a (a + 2) from ⟨le_rfl, by linarith⟩)).mp heq)
    · intro hx
      have hm : x ∈ f '' Ico a (a + 2) := by
        rw [show f '' Ico a (a + 2) = univ from AddCircle.coe_image_Ico_eq 2 a]
        exact mem_univ _
      obtain ⟨b, hb, rfl⟩ := hm
      have hba : a < b := lt_of_le_of_ne hb.1 fun heq => hx (by simp [heq])
      exact ⟨b, ⟨hba, hb.2⟩, rfl⟩
  change IsPreconnected ({f a}ᶜ)
  rw [← himage]
  exact isPreconnected_Ioo.image _ (AddCircle.continuous_mk' 2).continuousOn

private theorem circle_ball_obstruction {T : ℝ} (hT : 2 < T) :
    ¬ Nonempty (closedBall (0 : AddCircle T) 1 ≃ₜ closedBall (0 : AddCircle (2 : ℝ)) 1) := by
  rintro ⟨h⟩
  have hwhole : closedBall (0 : AddCircle (2 : ℝ)) 1 = univ :=
    AddCircle.closedBall_eq_univ_of_half_period_le 2 (by norm_num) 0 (by norm_num)
  let e := (circle_ball_arc hT).trans
    (h.trans ((Homeomorph.setCongr hwhole).trans (Homeomorph.Set.univ _)))
  let z : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let f : AddCircle (2 : ℝ) → ℝ := fun x => (e.symm x).1
  have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
  have hc : IsPreconnected (f '' ({e z}ᶜ)) :=
    (circle_punctured (e z)).image f hf.continuousOn
  have hmem (a : Icc (-1 : ℝ) 1) (ha : (a : ℝ) ≠ 0) : (a : ℝ) ∈ f '' ({e z}ᶜ) := by
    refine ⟨e a, mem_compl_singleton_iff.mpr (fun h => ha ?_), ?_⟩
    · exact congrArg Subtype.val (e.injective h)
    · simp [f]
  have hleft : (-1 : ℝ) ∈ f '' ({e z}ᶜ) := hmem ⟨-1, by norm_num⟩ (by norm_num)
  have hright : (1 : ℝ) ∈ f '' ({e z}ᶜ) := hmem ⟨1, by norm_num⟩ (by norm_num)
  obtain ⟨x, hx, hfx⟩ := hc.ordConnected.out hleft hright (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have he : e.symm x = z := Subtype.ext hfx
  exact hx (mem_singleton_iff.mpr (by rw [← he, e.apply_symm_apply]))

private noncomputable def circle_lift_ball (T : ℝ) :
    closedBall (ULift.up 0 : ULift.{u} (AddCircle T)) 1 ≃ₜ closedBall (0 : AddCircle T) 1 :=
  (circle_lift_iso T).toHomeomorph.subtype fun _ => Iff.rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338538.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1 (fun i => ULift (AddCircle (period i))) (fun _ => ULift.up 0)
    (ULift (AddCircle (2 : ℝ))) (ULift.up 0)
    (fun i => circle_alexandrov ((by norm_num : (0 : ℝ) < 2).trans (period_gt i)))
    (circle_alexandrov (by norm_num)) circle_converges 1 zero_lt_one
  obtain ⟨e⟩ := hN (N + 1) (Nat.lt_succ_self N)
  exact circle_ball_obstruction (period_gt (N + 1))
    ⟨(circle_lift_ball (period (N + 1))).symm.trans (e.trans (circle_lift_ball 2))⟩

