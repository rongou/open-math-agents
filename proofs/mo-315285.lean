import OMAStatements.S_mo_315285

open OMA.S_mo_315285
open Filter Set
open scoped Topology

private theorem circleSurjective : Function.Surjective ((↑) : ℝ → UnitAddCircle) :=
  QuotientAddGroup.mk_surjective

private theorem projectSurjective : Function.Surjective project :=
  (circleSurjective.prodMap circleSurjective).prodMap
    (circleSurjective.prodMap circleSurjective)

private theorem projectOpen : IsOpenMap project := by
  have h : IsOpenMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenMap_coe
  exact (h.prodMap h).prodMap (h.prodMap h)

private theorem circleDistance {x y : ℝ} (h : dist x y < 1 / 2) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = dist x y := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq]
  exact (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).2
    (by simpa [Real.dist_eq] using h.le)

private theorem projectDistance (x y : V) (h : dist x y < 1 / 2) :
    dist (project x) (project y) = dist x y := by
  simp only [Prod.dist_eq, max_lt_iff] at h
  simp only [project, Prod.dist_eq, circleDistance h.1.1, circleDistance h.1.2,
    circleDistance h.2.1, circleDistance h.2.2]

private theorem projectZero : project 0 = 0 := by
  simp [project]

private theorem projectAdd (x y : V) : project (x + y) = project x + project y := by
  simp [project]

private theorem projectSub (x y : V) : project (x - y) = project x - project y := by
  simp [project]

private theorem projectDynamics (x : V) : project (dynamics x) = dynamics (project x) := by
  simp [project, dynamics, cat]

private theorem projectInverse (x : V) : project (inverse x) = inverse (project x) := by
  simp [project, inverse, invCat]

private theorem catLeftInverse {G : Type*} [AddCommGroup G] (x : G × G) :
    invCat (cat x) = x := by
  apply Prod.ext <;> simp [cat, invCat]

private theorem catRightInverse {G : Type*} [AddCommGroup G] (x : G × G) :
    cat (invCat x) = x := by
  apply Prod.ext <;> simp [cat, invCat]

private theorem catAdd {G : Type*} [AddCommGroup G] (x y : G × G) :
    cat (x + y) = cat x + cat y := by
  apply Prod.ext <;> simp [cat] <;> abel

private theorem stableCharacter : stable ^ 2 - 3 * stable + 1 = 0 := by
  unfold stable
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem unstableCharacter : unstable ^ 2 - 3 * unstable + 1 = 0 := by
  unfold unstable
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem rootBounds : 0 < stable ∧ stable < 1 ∧ 1 < unstable := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  have lo : 1 < Real.sqrt 5 := by nlinarith
  have hi : Real.sqrt 5 < 3 := by nlinarith
  unfold stable unstable
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem catEigenline (u t : ℝ) (hu : u ^ 2 - 3 * u + 1 = 0) :
    cat (eigenline u t) = eigenline u (u * t) := by
  apply Prod.ext
  · simp only [cat, eigenline]
    ring
  · simp only [cat, eigenline]
    linear_combination -t * hu

private theorem pairCoordsInjective : Function.Injective
    (fun x : ℝ × ℝ => eigenline stable x.1 + eigenline unstable x.2) := by
  intro x y h
  have h₁ : x.1 + x.2 = y.1 + y.2 := congrArg Prod.fst h
  have h₂ : (stable - 1) * x.1 + (unstable - 1) * x.2 =
      (stable - 1) * y.1 + (unstable - 1) * y.2 := congrArg Prod.snd h
  have hne : unstable - stable ≠ 0 := by linarith [rootBounds.2.1, rootBounds.2.2]
  have hmul : (unstable - stable) * (x.2 - y.2) = 0 := by
    linear_combination h₂ - (stable - 1) * h₁
  have h₂' : x.2 = y.2 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
  exact Prod.ext (by linarith) h₂'

private theorem pairCoordsSurjective : Function.Surjective
    (fun x : ℝ × ℝ => eigenline stable x.1 + eigenline unstable x.2) := by
  intro x
  have hne : unstable - stable ≠ 0 := by linarith [rootBounds.2.1, rootBounds.2.2]
  let b := (x.2 - (stable - 1) * x.1) / (unstable - stable)
  have hb : (unstable - stable) * b = x.2 - (stable - 1) * x.1 := by
    dsimp [b]
    field_simp
  refine ⟨(x.1 - b, b), Prod.ext ?_ ?_⟩
  · change x.1 - b + b = x.1
    ring
  · change (stable - 1) * (x.1 - b) + (unstable - 1) * b = x.2
    linear_combination hb

private theorem eigencoordsBijective : Function.Bijective eigencoords := by
  constructor
  · intro x y h
    have hx := @pairCoordsInjective (x.1.1, x.2.1) (y.1.1, y.2.1) (congrArg Prod.fst h)
    have hy := @pairCoordsInjective (x.1.2, x.2.2) (y.1.2, y.2.2) (congrArg Prod.snd h)
    have hx₁ := congrArg (Prod.fst : ℝ × ℝ → ℝ) hx
    have hx₂ := congrArg (Prod.snd : ℝ × ℝ → ℝ) hx
    have hy₁ := congrArg (Prod.fst : ℝ × ℝ → ℝ) hy
    have hy₂ := congrArg (Prod.snd : ℝ × ℝ → ℝ) hy
    exact Prod.ext (Prod.ext hx₁ hy₁) (Prod.ext hx₂ hy₂)
  · intro x
    obtain ⟨a, ha⟩ := pairCoordsSurjective x.1
    obtain ⟨b, hb⟩ := pairCoordsSurjective x.2
    exact ⟨((a.1, b.1), (a.2, b.2)), Prod.ext ha hb⟩

private theorem dynamicsEigencoords (x : V) : dynamics (eigencoords x) =
    eigencoords ((stable ^ 2 * x.1.1, stable * x.1.2),
      (unstable ^ 2 * x.2.1, unstable * x.2.2)) := by
  apply Prod.ext <;>
    simp [dynamics, eigencoords, catAdd,
      catEigenline stable _ stableCharacter, catEigenline unstable _ unstableCharacter, pow_two,
      mul_assoc]

private noncomputable def weakPoint (t : ℝ) : Torus :=
  project (0, eigenline stable t)

private theorem weakStep (t : ℝ) : dynamics (weakPoint t) = weakPoint (stable * t) := by
  rw [weakPoint, ← projectDynamics]
  change project (cat (cat (0 : ℝ × ℝ)), cat (eigenline stable t)) =
    project (0, eigenline stable (stable * t))
  have hzero : cat (0 : ℝ × ℝ) = 0 := by apply Prod.ext <;> simp [cat]
  rw [hzero, hzero, catEigenline stable t stableCharacter]

private theorem weakIterate (n : ℕ) (t : ℝ) :
    (dynamics^[n]) (weakPoint t) = weakPoint (stable ^ n * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, weakStep, pow_succ]
    congr 1
    ring

private theorem weakDistance (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1 / 2) :
    dist (weakPoint t) 0 = t := by
  have hnorm : dist ((0, eigenline stable t) : V) 0 = t := by
    have h₁ : |(stable - 1) * t| ≤ t := by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr rootBounds.2.1.le), abs_of_nonneg ht]
      nlinarith [mul_nonneg rootBounds.1.le ht]
    simpa [eigenline, abs_of_nonneg ht, ht] using h₁
  rw [weakPoint, ← projectZero, projectDistance, hnorm]
  rwa [hnorm]

private theorem strongProjection {q : Torus} (hq : q ∈ strongLeaf) : q.2 = 0 := by
  obtain ⟨t, rfl⟩ := hq
  simp [project]

private theorem weakNegative (t : ℝ) (ht : 0 < t) (ht' : t < 1 / 2) :
    hasNegativeRate (weakPoint t) := by
  right
  refine ⟨Real.log stable, Real.log_neg rootBounds.1 rootBounds.2.1, ?_⟩
  have orbitZero (n : ℕ) : (dynamics^[n]) (0 : Torus) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [Function.iterate_succ_apply', ih, dynamics, cat]
  have distance (n : ℕ) : dist ((dynamics^[n]) (weakPoint t)) ((dynamics^[n]) 0) =
      stable ^ n * t := by
    rw [orbitZero, weakIterate]
    refine weakDistance _ (by positivity [rootBounds.1]) (lt_of_le_of_lt ?_ ht')
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_one₀ rootBounds.1.le rootBounds.2.1.le) ht.le
  have hdiv : Tendsto (fun n : ℕ => Real.log t / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have hsum : Tendsto (fun n : ℕ => Real.log stable + Real.log t / (n : ℝ))
      atTop (𝓝 (Real.log stable + 0)) := tendsto_const_nhds.add hdiv
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [distance, Real.log_mul (pow_ne_zero _ rootBounds.1.ne') ht.ne', Real.log_pow]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_315285.main := by
  refine ⟨isCompact_univ, projectSurjective, projectOpen, projectDistance, ?_,
    ?_, ?_, ?_, ?_, projectDynamics, projectInverse, eigencoordsBijective,
    dynamicsEigencoords, ?_, ?_⟩
  · intro x y h z
    simp [projectAdd, projectSub, h]
  · unfold dynamics cat
    fun_prop
  · unfold inverse invCat
    fun_prop
  · intro x
    simp [dynamics, inverse, catLeftInverse]
  · intro x
    simp [dynamics, inverse, catRightInverse]
  · obtain ⟨hs₀, hs₁, hu⟩ := rootBounds
    refine ⟨sq_pos_of_pos hs₀, ?_, hs₁, hu, ?_⟩
    · nlinarith [mul_pos hs₀ (sub_pos.mpr hs₁)]
    · nlinarith [mul_pos (show 0 < unstable by linarith) (sub_pos.mpr hu)]
  · rintro ⟨r, _, hr, hsub⟩
    let t := min (r 0) (1 / 2) / 2
    have ht₀ : 0 < t := half_pos (lt_min (hr 0) (by norm_num))
    have htr : t < r 0 := (half_lt_self (lt_min (hr 0) (by norm_num))).trans_le (min_le_left _ _)
    have ht₂ : t < 1 / 2 := (half_lt_self (lt_min (hr 0) (by norm_num))).trans_le (min_le_right _ _)
    have hq : weakPoint t ∈ strongLeaf :=
      hsub ⟨by rwa [weakDistance t ht₀.le ht₂], weakNegative t ht₀ ht₂⟩
    have hz : weakPoint t = 0 := by
      apply Prod.ext
      · simp [weakPoint, project]
      · exact strongProjection hq
    have hd := weakDistance t ht₀.le ht₂
    rw [hz, dist_self] at hd
    exact ht₀.ne' hd.symm
