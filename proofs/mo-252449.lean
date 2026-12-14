import OMAStatements.S_mo_252449

/-
Crux: In the cylinder obtained from the closed right half-plane of the
hyperbolic plane by quotienting by all integer powers of dilation by exp(1),
write level r for the loop [t] ↦ [(r + i) exp(t)] for each real r ≥ 0.
The set (Set.range (level 0))ᶜ is preconnected, and the set
(Set.range (level 1))ᶜ is not preconnected.
-/

open scoped UpperHalfPlane
open Set Filter Topology
open OMA.S_mo_252449

namespace OMA.MO252449

universe u

noncomputable section

open scoped NNReal unitInterval

abbrev Half := {z : ℍ // 0 ≤ z.re}

def dil (n : ℤ) : {r : ℝ // 0 < r} :=
  ⟨Real.exp n, Real.exp_pos _⟩

def shift (n : ℤ) (x : Half) : Half :=
  ⟨dil n • x.val, by
    rw [UpperHalfPlane.pos_real_re]
    exact mul_nonneg (dil n).property.le x.property⟩

theorem shift_zero (x : Half) : shift 0 x = x := by
  have h : dil 0 = 1 := by ext; simp [dil]
  apply Subtype.ext
  change dil 0 • x.val = x.val
  rw [h, one_smul]

theorem shift_add (m n : ℤ) (x : Half) : shift (m + n) x = shift m (shift n x) := by
  have h : dil (m + n) = dil m * dil n := by ext; simp [dil, Real.exp_add]
  apply Subtype.ext
  change dil (m + n) • x.val = dil m • (dil n • x.val)
  rw [h, mul_smul]

theorem shift_dist (n : ℤ) (x y : Half) : dist (shift n x) (shift n y) = dist x y :=
  (UpperHalfPlane.isometry_pos_mul (dil n)).dist_eq _ _

theorem shift_log (n : ℤ) (x : Half) :
    Real.log (shift n x).val.im = (n : ℝ) + Real.log x.val.im := by
  change Real.log (dil n • x.val).im = _
  rw [UpperHalfPlane.pos_real_im]
  change Real.log (Real.exp (n : ℝ) * x.val.im) = _
  rw [Real.log_mul (Real.exp_pos _).ne' x.val.im_pos.ne', Real.log_exp]

theorem log_le_shift_dist (x y : Half) (n : ℤ) :
    |Real.log x.val.im - ((n : ℝ) + Real.log y.val.im)| ≤ dist x (shift n y) := by
  change _ ≤ dist x.val (shift n y).val
  simpa only [Real.dist_eq, shift_log] using
    UpperHalfPlane.dist_log_im_le x.val (shift n y).val

theorem exists_nearest (x y : Half) :
    ∃ n : ℤ, ∀ m : ℤ, dist x (shift n y) ≤ dist x (shift m y) := by
  let D := dist x y
  let a := Real.log x.val.im - Real.log y.val.im
  obtain ⟨N, hN⟩ := exists_nat_ge (|a| + D)
  let A : Set ℤ := {n | dist x (shift n y) ≤ D}
  have hfin : A.Finite := by
    refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset ?_
    intro n hn
    have h := (log_le_shift_dist x y n).trans hn
    have h' : |a - (n : ℝ)| ≤ D := by
      rw [show a - (n : ℝ) = Real.log x.val.im - ((n : ℝ) + Real.log y.val.im) by dsimp [a]; ring]
      exact h
    obtain ⟨hl, hu⟩ := abs_le.mp h'
    have hlow : -(N : ℝ) ≤ (n : ℝ) := by linarith [neg_abs_le a]
    have hupp : (n : ℝ) ≤ (N : ℝ) := by linarith [le_abs_self a]
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hupp⟩
  have hzero : (0 : ℤ) ∈ A := by simp [A, D, shift_zero]
  obtain ⟨n, hn, hmin⟩ := Set.exists_min_image A (fun n => dist x (shift n y)) hfin ⟨0, hzero⟩
  refine ⟨n, fun m => ?_⟩
  by_cases hm : m ∈ A
  · exact hmin m hm
  · exact hn.trans (le_of_lt (lt_of_not_ge hm))

noncomputable def orbitDist (x y : Half) : ℝ := ⨅ n : ℤ, dist x (shift n y)

theorem orbitDist_le (x y : Half) (n : ℤ) : orbitDist x y ≤ dist x (shift n y) :=
  ciInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ dist_nonneg⟩ n

theorem orbitDist_attained (x y : Half) : ∃ n : ℤ, orbitDist x y = dist x (shift n y) := by
  obtain ⟨n, hn⟩ := exists_nearest x y
  exact ⟨n, le_antisymm (orbitDist_le x y n) (le_ciInf hn)⟩

theorem orbitDist_symm (x y : Half) : orbitDist x y = orbitDist y x := by
  suffices ∀ u v : Half, orbitDist u v ≤ orbitDist v u from
    le_antisymm (this x y) (this y x)
  intro u v
  obtain ⟨n, hn⟩ := orbitDist_attained v u
  rw [hn, ← shift_dist (-n) v (shift n u), ← shift_add, neg_add_cancel, shift_zero, dist_comm]
  exact orbitDist_le u v (-n)

theorem orbitDist_shift (x y : Half) (n : ℤ) : orbitDist x (shift n y) = orbitDist x y := by
  obtain ⟨a, ha⟩ := orbitDist_attained x (shift n y)
  obtain ⟨b, hb⟩ := orbitDist_attained x y
  apply le_antisymm
  · rw [hb, show b = (b - n) + n by omega, shift_add]
    exact orbitDist_le x (shift n y) (b - n)
  · rw [ha, ← shift_add]
    exact orbitDist_le x y (a + n)

theorem orbitDist_triangle (x y z : Half) :
    orbitDist x z ≤ orbitDist x y + orbitDist y z := by
  obtain ⟨m, hm⟩ := orbitDist_attained x y
  obtain ⟨n, hn⟩ := orbitDist_attained y z
  calc
    orbitDist x z ≤ dist x (shift (m + n) z) := orbitDist_le _ _ _
    _ ≤ dist x (shift m y) + dist (shift m y) (shift (m + n) z) := dist_triangle _ _ _
    _ = orbitDist x y + orbitDist y z := by rw [shift_add, shift_dist, hm, hn]

theorem shift_separated (x : Half) {n : ℤ} (hn : n ≠ 0) : 1 ≤ dist x (shift n x) := by
  have h := log_le_shift_dist x x n
  rw [show Real.log x.val.im - ((n : ℝ) + Real.log x.val.im) = -(n : ℝ) by ring, abs_neg] at h
  have h' : (1 : ℤ) ≤ |n| := by
    rcases le_or_gt 0 n with hpos | hneg
    · rw [abs_of_nonneg hpos]; omega
    · rw [abs_of_neg hneg]; omega
  exact (by exact_mod_cast h' : (1 : ℝ) ≤ |(n : ℝ)|).trans h

theorem orbitDist_of_close (x y : Half) (h : dist x y < 1 / 2) :
    orbitDist x y = dist x y := by
  obtain ⟨n, hn⟩ := orbitDist_attained x y
  by_cases hzero : n = 0
  · simpa [hzero, shift_zero] using hn
  · have hl := shift_separated y hzero
    have ht := dist_triangle y x (shift n y)
    rw [dist_comm y x, ← hn] at ht
    have hu := orbitDist_le x y 0
    rw [shift_zero] at hu
    linarith

def orbitSetoid : Setoid Half where
  r x y := ∃ n : ℤ, shift n x = y
  iseqv := ⟨fun x => ⟨0, shift_zero x⟩,
    fun ⟨n, hn⟩ => ⟨-n, by rw [← hn, ← shift_add, neg_add_cancel, shift_zero]⟩,
    fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨m + n, by rw [shift_add, hn, hm]⟩⟩

def Cylinder : Type u := ULift.{u} (Quotient orbitSetoid)

def proj : Half → Cylinder := fun x => ULift.up (Quotient.mk _ x)

theorem proj_surjective : Function.Surjective proj := by
  rintro ⟨q⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  exact ⟨x, rfl⟩

theorem proj_eq {x y : Half} : proj.{u} x = proj.{u} y ↔ ∃ n : ℤ, shift n x = y := by
  constructor
  · intro h
    exact Quotient.eq.mp (congrArg (fun q : Cylinder.{u} => q.down) h)
  · intro h
    exact congrArg ULift.up
      (Quotient.eq.mpr h : Quotient.mk orbitSetoid x = Quotient.mk orbitSetoid y)

noncomputable def cylDist (x y : Cylinder) : ℝ :=
  Quotient.liftOn₂ x.down y.down orbitDist (by
    intro a b c d ⟨m, hm⟩ ⟨n, hn⟩
    rw [← hm, ← hn, orbitDist_shift, orbitDist_symm (shift m a) b,
      orbitDist_shift, orbitDist_symm])

noncomputable instance : MetricSpace Cylinder where
  dist := cylDist
  dist_self := by
    intro x
    obtain ⟨a, rfl⟩ := proj_surjective x
    change orbitDist a a = 0
    rw [orbitDist_of_close a a (by simp)]
    exact dist_self _
  dist_comm := by
    intro x y
    obtain ⟨a, rfl⟩ := proj_surjective x
    obtain ⟨b, rfl⟩ := proj_surjective y
    exact orbitDist_symm a b
  dist_triangle := by
    intro x y z
    obtain ⟨a, rfl⟩ := proj_surjective x
    obtain ⟨b, rfl⟩ := proj_surjective y
    obtain ⟨c, rfl⟩ := proj_surjective z
    exact orbitDist_triangle a b c
  eq_of_dist_eq_zero := by
    intro x y h
    obtain ⟨a, rfl⟩ := proj_surjective x
    obtain ⟨b, rfl⟩ := proj_surjective y
    obtain ⟨n, hn⟩ := orbitDist_attained b a
    have hz : dist b (shift n a) = 0 := hn.symm.trans ((orbitDist_symm b a).trans h)
    exact proj_eq.mpr ⟨n, (eq_of_dist_eq_zero hz).symm⟩

theorem proj_dist (x y : Half) : dist (proj x) (proj y) = orbitDist x y := rfl

theorem proj_lipschitz : LipschitzWith 1 proj := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [proj_dist, shift_zero] using orbitDist_le x y 0

theorem proj_ball (x : Half) (r : ℝ) :
    proj '' Metric.ball x r = Metric.ball (proj x) r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := orbitDist_le z x 0
    rw [shift_zero] at h
    exact lt_of_le_of_lt h hz
  · intro hy
    obtain ⟨z, rfl⟩ := proj_surjective y
    obtain ⟨n, hn⟩ := orbitDist_attained x z
    refine ⟨shift n z, ?_, (proj_eq.mpr ⟨n, rfl⟩).symm⟩
    rwa [Metric.mem_ball, dist_comm, ← hn, ← proj_dist, dist_comm]

theorem proj_closedBall (x : Half) (r : ℝ) :
    proj '' Metric.closedBall x r = Metric.closedBall (proj x) r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := orbitDist_le z x 0
    rw [shift_zero] at h
    exact h.trans hz
  · intro hy
    obtain ⟨z, rfl⟩ := proj_surjective y
    obtain ⟨n, hn⟩ := orbitDist_attained x z
    refine ⟨shift n z, ?_, (proj_eq.mpr ⟨n, rfl⟩).symm⟩
    rwa [Metric.mem_closedBall, dist_comm, ← hn, ← proj_dist, dist_comm]

theorem proj_open : IsOpenMap proj := by
  intro U hU
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨r, hr, (proj_ball x r).symm.subset.trans (Set.image_mono hb)⟩

theorem proj_openQuotient : IsOpenQuotientMap proj :=
  ⟨proj_surjective, proj_lipschitz.continuous, proj_open⟩

instance : SecondCountableTopology Cylinder :=
  proj_openQuotient.isQuotientMap.secondCountableTopology proj_open

instance : ProperSpace Half :=
  ProperSpace.of_isClosed (isClosed_le continuous_const UpperHalfPlane.continuous_re)

instance : ProperSpace Cylinder where
  isCompact_closedBall x r := by
    obtain ⟨a, rfl⟩ := proj_surjective x
    rw [← proj_closedBall]
    exact (isCompact_closedBall a r).image proj_lipschitz.continuous

def ray (r : ℝ≥0) (t : ℝ) : Half :=
  ⟨UpperHalfPlane.mk ⟨(r : ℝ) * Real.exp t, Real.exp t⟩ (Real.exp_pos t),
    mul_nonneg r.property (Real.exp_pos t).le⟩

instance : Nonempty Half := ⟨ray 0 0⟩

theorem ray_coe (r : ℝ≥0) (t : ℝ) :
    (((ray r t).val : ℍ) : ℂ) =
      (Real.exp t : ℂ) * ((r : ℝ) + Complex.I) := by
  apply Complex.ext
  · change (r : ℝ) * Real.exp t = _
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, zero_add, zero_mul,
      sub_zero]
    ring
  · change Real.exp t = _
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, add_zero, zero_add, zero_mul,
      mul_one]

theorem ray_im (r : ℝ≥0) (t : ℝ) : (ray r t).val.im = Real.exp t := rfl

theorem ray_re (r : ℝ≥0) (t : ℝ) : (ray r t).val.re = (r : ℝ) * Real.exp t := rfl

theorem shift_ray (n : ℤ) (r : ℝ≥0) (t : ℝ) :
    shift n (ray r t) = ray r (t + (n : ℝ)) := by
  apply Subtype.ext
  apply UpperHalfPlane.ext
  simp only [shift, UpperHalfPlane.coe_pos_real_smul, ray_coe, dil, Real.exp_add]
  rw [Algebra.smul_def, Complex.ofReal_mul]
  change (Real.exp (n : ℝ) : ℂ) * _ = _
  ring

theorem ray_continuous : Continuous (fun p : ℝ≥0 × ℝ => ray p.1 p.2) := by
  apply Continuous.subtype_mk
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : ℝ≥0 × ℝ => ((ray p.1 p.2).val : ℂ))
  simp only [ray_coe]
  fun_prop

def radial (x : Half) : ℝ≥0 :=
  ⟨x.val.re / x.val.im, div_nonneg x.property x.val.im_pos.le⟩

theorem radial_ray (r : ℝ≥0) (t : ℝ) : radial (ray r t) = r := by
  apply Subtype.ext
  change (r : ℝ) * Real.exp t / Real.exp t = (r : ℝ)
  rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

theorem ray_coordinates (x : Half) : ray (radial x) (Real.log x.val.im) = x := by
  apply Subtype.ext
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change x.val.re / x.val.im * Real.exp (Real.log x.val.im) = x.val.re
    rw [Real.exp_log x.val.im_pos, div_mul_cancel₀ _ x.val.im_pos.ne']
  · simp only [UpperHalfPlane.coe_im, ray_im, Real.exp_log x.val.im_pos]

theorem radial_shift (n : ℤ) (x : Half) : radial (shift n x) = radial x := by
  nth_rw 1 [← ray_coordinates x]
  rw [shift_ray, radial_ray]

def radius (x : Cylinder) : ℝ≥0 :=
  Quotient.lift radial (by
    intro x y ⟨n, hn⟩
    rw [← hn, radial_shift]) x.down

@[simp] theorem radius_ray (r : ℝ≥0) (t : ℝ) : radius (proj (ray r t)) = r :=
  radial_ray r t

theorem radius_continuous : Continuous radius := by
  apply proj_openQuotient.isQuotientMap.continuous_iff.mpr
  change Continuous radial
  apply Continuous.subtype_mk
  exact (UpperHalfPlane.continuous_re.comp continuous_subtype_val).div
    (UpperHalfPlane.continuous_im.comp continuous_subtype_val) (fun x => x.val.im_pos.ne')

theorem cyl_coordinates (x : Cylinder) : ∃ r t, x = proj (ray r t) := by
  obtain ⟨y, rfl⟩ := proj_surjective x
  exact ⟨radial y, Real.log y.val.im, congrArg proj (ray_coordinates y).symm⟩

theorem cyl_param_continuous : Continuous (fun p : ℝ≥0 × ℝ => proj (ray p.1 p.2)) :=
  proj_lipschitz.continuous.comp ray_continuous

instance : ConnectedSpace Cylinder := by
  let f : ℝ≥0 × ℝ → Cylinder := fun p => proj (ray p.1 p.2)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨r, t, rfl⟩ := cyl_coordinates x
    exact ⟨(r, t), rfl⟩
  letI : ConnectedSpace ℝ≥0 := isConnected_iff_connectedSpace.mp (isConnected_Ici (a := (0 : ℝ)))
  exact hf.connectedSpace cyl_param_continuous

theorem small_ball_dist (a x y : Half) (hx : x ∈ Metric.ball a (1 / 8))
    (hy : y ∈ Metric.ball a (1 / 8)) : dist (proj x) (proj y) = dist x y := by
  have h : dist x y < 1 / 2 := by
    have ht := dist_triangle_right x y a
    simp only [Metric.mem_ball] at hx hy
    linarith
  exact orbitDist_of_close x y h

theorem small_ball_inj (a : Half) : Set.InjOn proj (Metric.ball a (1 / 8)) := by
  intro x hx y hy h
  apply eq_of_dist_eq_zero
  rw [← small_ball_dist a x y hx hy, h, dist_self]

def localChart (a : Half) : HyperbolicChart Cylinder where
  source := proj '' Metric.ball a (1 / 8)
  isOpen_source := proj_open _ Metric.isOpen_ball
  toPlane := fun y => (Function.invFunOn proj (Metric.ball a (1 / 8)) y).val
  dist_toPlane := by
    have hinv := (small_ball_inj a).leftInvOn_invFunOn
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinv hx, hinv hy, small_ball_dist a x y hx hy]
    rfl
  image_open := by
    refine ⟨Metric.ball a.val (1 / 8), Metric.isOpen_ball, Or.inr ?_⟩
    rw [← Set.image_image, (small_ball_inj a).invFunOn_image Subset.rfl]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.property⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨⟨z, hz'⟩, hz, rfl⟩

theorem localChart_lift (a x : Half) (hx : x ∈ Metric.ball a (1 / 8)) :
    (localChart a).toPlane (proj x) = x.val := by
  exact congrArg Subtype.val ((small_ball_inj a).leftInvOn_invFunOn hx)

theorem cylinder_hyperbolic : IsHyperbolicSurface Cylinder := by
  intro x
  obtain ⟨a, rfl⟩ := proj_surjective x
  exact ⟨localChart a, ⟨a, Metric.mem_ball_self (by norm_num), rfl⟩⟩

abbrev Param := AddCircle (1 : ℝ)

theorem circle_surj : Function.Surjective (fun t : ℝ => (t : Param)) :=
  Quotient.mk_surjective

theorem circle_openQuotient : IsOpenQuotientMap (fun t : ℝ => (t : Param)) :=
  QuotientAddGroup.isOpenQuotientMap_mk

theorem ray_periodic (r : ℝ≥0) : Function.Periodic (fun t => proj (ray r t)) (1 : ℝ) := by
  intro t
  exact (proj_eq.mpr ⟨1, by simpa only [Int.cast_one] using shift_ray 1 r t⟩).symm

def levelFun (r : ℝ≥0) : Param → Cylinder := (ray_periodic r).lift

theorem level_joint_continuous : Continuous (fun p : ℝ≥0 × Param => levelFun p.1 p.2) := by
  apply (IsOpenQuotientMap.id.prodMap circle_openQuotient).isQuotientMap.continuous_iff.mpr
  exact cyl_param_continuous

def level (r : ℝ≥0) : Loop Cylinder :=
  ⟨levelFun r, level_joint_continuous.comp (continuous_const.prodMk continuous_id)⟩

@[simp] theorem level_coe (r : ℝ≥0) (t : ℝ) : level r (t : Param) = proj (ray r t) := rfl

theorem level_injective (r : ℝ≥0) : Function.Injective (level r) := by
  intro x y h
  obtain ⟨s, rfl⟩ := circle_surj x
  obtain ⟨t, rfl⟩ := circle_surj y
  obtain ⟨n, hn⟩ := proj_eq.mp ((level_coe r s).symm.trans (h.trans (level_coe r t)))
  have he := congrArg (fun x : Half => Real.log x.val.im) hn
  simp only [shift_log, ray_im, Real.log_exp] at he
  have hst : t = s + (n : ℝ) := by linarith
  have hzero : ((n : ℝ) : Param) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, by simp [zsmul_eq_mul]⟩
  change (s : Param) = (t : Param)
  rw [hst, AddCircle.coe_add, hzero, add_zero]

theorem level_homotopic : (level 1).Homotopic (level 0) := by
  let k : I → ℝ≥0 := fun a => ⟨1 - (a : ℝ), sub_nonneg.mpr a.property.2⟩
  have hk : Continuous k := (continuous_const.sub continuous_subtype_val).subtype_mk _
  refine ⟨{
    toFun := fun p => levelFun (k p.1) p.2
    continuous_toFun := level_joint_continuous.comp ((hk.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro x
    have h : k 0 = 1 := by apply Subtype.ext; change 1 - 0 = (1 : ℝ); simp
    change levelFun (k 0) x = levelFun 1 x
    rw [h]
  · intro x
    have h : k 1 = 0 := by apply Subtype.ext; change 1 - 1 = (0 : ℝ); simp
    change levelFun (k 1) x = levelFun 0 x
    rw [h]

theorem level_zero_geodesic : IsClosedGeodesic (level 0) := by
  have hv (s u : ℝ) : dist (ray 0 s) (ray 0 u) = dist s u := by
    change dist (ray 0 s).val (ray 0 u).val = dist s u
    rw [UpperHalfPlane.dist_of_re_eq (by simp [ray_re]), ray_im, ray_im,
      Real.log_exp, Real.log_exp]
  refine ⟨1, by norm_num, fun t => ⟨1 / 8, by norm_num, ?_⟩⟩
  intro s hs u hu
  change dist (proj (ray 0 s)) (proj (ray 0 u)) = 1 * dist s u
  have hs' : ray 0 s ∈ Metric.ball (ray 0 t) (1 / 8) := by
    simpa only [Metric.mem_ball, hv] using hs
  have hu' : ray 0 u ∈ Metric.ball (ray 0 t) (1 / 8) := by
    simpa only [Metric.mem_ball, hv] using hu
  rw [small_ball_dist _ _ _ hs' hu', hv, one_mul]

theorem level_range (r : ℝ≥0) : Set.range (level r) = {x | radius x = r} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := circle_surj t
    simp
  · intro hx
    obtain ⟨s, t, rfl⟩ := cyl_coordinates x
    have hs : s = r := (radius_ray s t).symm.trans hx
    subst s
    exact ⟨(t : Param), level_coe r t⟩

theorem boundary_compl_preconnected : IsPreconnected (Set.range (level 0))ᶜ := by
  let f : ℝ≥0 × ℝ → Cylinder := fun p => proj (ray p.1 p.2)
  have he : f '' (Ioi (0 : ℝ≥0) ×ˢ (univ : Set ℝ)) = (Set.range (level 0))ᶜ := by
    ext x
    rw [level_range]
    constructor
    · rintro ⟨⟨r, t⟩, hr, rfl⟩
      change radius (proj (ray r t)) ≠ 0
      rw [radius_ray]
      exact (show 0 < r from hr.1).ne'
    · intro hx
      obtain ⟨r, t, rfl⟩ := cyl_coordinates x
      change radius (proj (ray r t)) ≠ 0 at hx
      rw [radius_ray] at hx
      exact ⟨(r, t), ⟨pos_iff_ne_zero.mpr hx, mem_univ _⟩, rfl⟩
  rw [← he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image f
    cyl_param_continuous.continuousOn

theorem interior_compl_not_preconnected : ¬ IsPreconnected (Set.range (level 1))ᶜ := by
  rw [level_range]
  let f : Cylinder → ℝ := fun x => radius x
  intro hc
  have hf : Continuous f := NNReal.continuous_coe.comp radius_continuous
  have ho := (hc.image f hf.continuousOn).ordConnected
  have h0 : 0 ∈ f '' {x | radius x = 1}ᶜ := by
    refine ⟨proj (ray 0 0), ?_, ?_⟩
    · change radius (proj (ray 0 0)) ≠ 1
      rw [radius_ray]
      norm_num
    · change (radius (proj (ray 0 0)) : ℝ) = 0
      simp
  have h2 : 2 ∈ f '' {x | radius x = 1}ᶜ := by
    refine ⟨proj (ray 2 0), ?_, ?_⟩
    · change radius (proj (ray 2 0)) ≠ 1
      rw [radius_ray]
      norm_num
    · change (radius (proj (ray 2 0)) : ℝ) = 2
      simp
  obtain ⟨x, hx, hx'⟩ := ho.out h0 h2 (show (1 : ℝ) ∈ Icc 0 2 by norm_num)
  change radius x ≠ 1 at hx
  apply hx
  apply Subtype.ext
  exact hx'

theorem level_one_minimal : InMinimalPosition (level 1) := by
  have hinj := level_injective 1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    apply le_trans (b := 1) ?_ (by norm_num)
    apply Set.encard_le_one_iff.mpr
    intro a b ha hb
    exact hinj ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
  · rintro x ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := circle_surj p
    rw [level_coe]
    refine ⟨localChart (ray 1 q), ⟨ray 1 q, Metric.mem_ball_self (by norm_num), rfl⟩, ?_, ?_⟩
    · intro t ht
      change proj (ray 1 t) = proj (ray 1 q) at ht
      obtain ⟨n, hn⟩ := proj_eq.mp ht
      have hc : Continuous (fun s : ℝ => ray 1 (s + (n : ℝ))) :=
        ray_continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const))
      have hm : t ∈ (fun s : ℝ => ray 1 (s + (n : ℝ))) ⁻¹'
          Metric.ball (ray 1 q) (1 / 8) := by
        change ray 1 (t + (n : ℝ)) ∈ Metric.ball (ray 1 q) (1 / 8)
        rw [← shift_ray, hn]
        exact Metric.mem_ball_self (by norm_num)
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hc) t hm
      let f : ℝ → ℂ := fun s => (Real.exp (s + (n : ℝ)) : ℂ) * (1 + Complex.I)
      have hEq (s : ℝ) (hs : s ∈ Metric.ball t ε) :
          chartCurve (localChart (ray 1 q)) (level 1) s = f s := by
        have hproj : proj (ray 1 s) = proj (ray 1 (s + (n : ℝ))) :=
          proj_eq.mpr ⟨n, shift_ray n 1 s⟩
        change ((localChart (ray 1 q)).toPlane (proj (ray 1 s)) : ℂ) = _
        rw [hproj, localChart_lift _ _ (hsub hs), ray_coe]
        simp [f]
      constructor
      · have hf' : ContDiff ℝ ⊤ f :=
          (Complex.ofRealCLM.contDiff.comp
            (Real.contDiff_exp.comp (contDiff_id.add contDiff_const))).mul contDiff_const
        exact ⟨ε, hε, hf'.contDiffOn.congr hEq⟩
      · have he : chartCurve (localChart (ray 1 q)) (level 1) =ᶠ[𝓝 t] f :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Metric.ball_mem_nhds t hε, hEq⟩
        have hd : HasDerivAt f (f t) t :=
          ((Real.hasDerivAt_exp (t + (n : ℝ))).comp_add_const t (n : ℝ)).ofReal_comp.mul_const _
        rw [he.deriv_eq, hd.deriv]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
          (by simp [Complex.ext_iff])
    · intro s t hst hs ht
      exact False.elim (hst (hinj (hs.trans ht.symm)))
  · intro η _ _
    have he : doublePoints (level 1) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨s, t, hst, hs, ht⟩
      exact hst (hinj (hs.trans ht.symm))
    rw [he, Set.encard_empty]
    exact zero_le

end
end OMA.MO252449

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252449.main) := by
  open OMA.MO252449 in
  intro hmain
  obtain ⟨h, hh⟩ := hmain Cylinder cylinder_hyperbolic (level 1) (level 0)
    level_one_minimal level_zero_geodesic level_homotopic
  apply interior_compl_not_preconnected
  have he : h.symm '' (Set.range (level 0))ᶜ = (Set.range (level 1))ᶜ := by
    rw [← hh, ← Set.image_compl_eq h.bijective]
    exact h.toEquiv.symm_image_image _
  rw [← he]
  exact boundary_compl_preconnected.image h.symm h.symm.continuous.continuousOn
