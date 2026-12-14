import OMAStatements.S_mo_275198

/- Crux. For every smooth plane equivalence h with smooth inverse and every
continuous a : ℂ → ℝ with 0 < a x ≤ 1 everywhere, a x < 1 for ‖x‖ < 1
and a x = 1 for ‖x‖ ≥ 1, put R x = ‖h.symm x‖² and F x = a x • x.
There exists T : ℝ such that for every x with T < R (F x) we have
R (F x) ≤ R x, and for some x we have T < R (F x) < R x. -/

open scoped ContDiff Topology NNReal
open Set Filter Metric OMA.S_mo_275198

noncomputable section
namespace PlaneTwist

def disk : Set ℂ := closedBall 0 1

def radius (h : PlaneMap) (x : ℂ) : ℝ := ‖h.symm x‖ ^ 2

lemma disk_mem {x : ℂ} : x ∈ disk ↔ ‖x‖ ≤ 1 := by
  simp [disk, mem_closedBall]

lemma disk_compact : IsCompact disk := isCompact_closedBall _ _

lemma smooth_endpoint {h : PlaneMap} (hh : IsCompactlyIsotopic h) :
    ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h.symm := by
  obtain ⟨H, R, _, rfl, hc, hi⟩ := hh
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  exact ⟨hc.comp_contDiff (f := fun z : ℂ => ((1 : ℝ), z))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨h1, mem_univ _⟩), (hi 1 h1).1⟩

-- At a maximum x, the curve t ↦ h (t • h.symm x) gives a direction v of
-- strict increase. The segment from x to a small multiple of v lies in
-- the disk, so the derivative in direction x must also be positive.
lemma maximum_outward (h : PlaneMap) (hh : ContDiff ℝ ∞ h)
    (hi : ContDiff ℝ ∞ h.symm) (x : ℂ) (hx : x ∈ disk)
    (hm : IsMaxOn (radius h) disk x) :
    0 < fderiv ℝ (radius h) x x ∧ ‖x‖ = 1 := by
  have hr : ContDiff ℝ ∞ (radius h) := hi.norm_sq ℝ
  have hd := (hr.differentiable (by simp) x).hasFDerivAt
  have hn : h.symm x ≠ 0 := by
    intro he
    have hz : ∀ z ∈ disk, h.symm z = 0 := by
      intro z hz
      have hl : ‖h.symm z‖ ^ 2 ≤ ‖h.symm x‖ ^ 2 := hm hz
      rw [he, norm_zero] at hl
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (h.symm z)])
    exact zero_ne_one (h.symm.injective ((hz 0 (by simp [disk_mem])).trans
      (hz 1 (by simp [disk_mem])).symm))
  let y := h.symm x
  let v := fderiv ℝ h y y
  have hv : 0 < fderiv ℝ (radius h) x v := by
    have ht : HasDerivAt (fun t : ℝ => t • y) y 1 := by
      simpa using (hasDerivAt_id' (1 : ℝ)).smul_const y
    have hd1 : HasDerivAt (fun t : ℝ => h (t • y)) v 1 := by
      have hh1 : HasFDerivAt h (fderiv ℝ h y) ((fun t : ℝ => t • y) 1) := by
        simpa only [one_smul] using (hh.differentiable (by simp) y).hasFDerivAt
      exact hh1.comp_hasDerivAt 1 ht
    have hd2 : HasFDerivAt (radius h) (fderiv ℝ (radius h) x)
        ((fun t : ℝ => h (t • y)) 1) := by
      simpa only [one_smul, y, Equiv.apply_symm_apply] using hd
    have hd3 : HasDerivAt (fun t : ℝ => ‖t • y‖ ^ 2)
        (fderiv ℝ (radius h) x v) 1 := by
      simpa only [Function.comp_def, radius, Equiv.symm_apply_apply] using
        hd2.comp_hasDerivAt 1 hd1
    rw [hd3.unique ht.norm_sq, one_smul, real_inner_self_eq_norm_sq]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  obtain ⟨c, hc, hc'⟩ := exists_pos_mul_lt zero_lt_one ‖v‖
  have hcv : c • v ∈ disk := by
    rw [disk_mem, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_comm]
    exact hc'.le
  have hcone : c • v - x ∈ posTangentConeAt disk x := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_sub_cancel]
    exact (convex_closedBall (0 : ℂ) 1).segment_subset hx hcv
  have hle := hm.localize.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hcone
  rw [map_sub, map_smul, smul_eq_mul] at hle
  have hp := lt_of_lt_of_le (mul_pos hc hv) (sub_nonpos.mp hle)
  refine ⟨hp, le_antisymm (disk_mem.mp hx) (le_of_not_gt ?_)⟩
  intro hlt
  have hnh : disk ∈ 𝓝 x := closedBall_mem_nhds_of_mem (by simpa [mem_ball] using hlt)
  have hz := (hm.isLocalMax hnh).hasFDerivAt_eq_zero hd
  simp [hz] at hp

structure Shrinks (a : ℂ → ℝ) : Prop where
  cont : Continuous a
  pos : ∀ x, 0 < a x
  lt : ∀ x, ‖x‖ < 1 → a x < 1
  eq : ∀ x, 1 ≤ ‖x‖ → a x = 1

lemma radial_drop (h : PlaneMap) (hh : ContDiff ℝ ∞ h)
    (hi : ContDiff ℝ ∞ h.symm) (a : ℂ → ℝ) (ha : Shrinks a) :
    ∃ T : ℝ, (∀ x : ℂ, T < radius h (a x • x) → radius h (a x • x) ≤ radius h x) ∧
      ∃ x : ℂ, T < radius h (a x • x) ∧ radius h (a x • x) < radius h x := by
  let R := radius h
  let F := fun x => a x • x
  have hr : ContDiff ℝ ∞ R := hi.norm_sq ℝ
  have hf : Continuous F := ha.cont.smul continuous_id
  have hfR : Continuous (fun x => R (F x)) := hr.continuous.comp hf
  obtain ⟨m, hm, hmax⟩ := disk_compact.exists_isMaxOn
    ⟨0, by simp [disk_mem]⟩ hr.continuous.continuousOn
  have mb : ‖m‖ = 1 := (maximum_outward h hh hi m hm hmax).2
  have bound : ∀ x : ℂ, ‖x‖ < 1 → ‖F x‖ < 1 := by
    intro x hx
    change ‖a x • x‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.pos x)]
    exact (mul_le_of_le_one_left (norm_nonneg x) (ha.lt x hx).le).trans_lt hx
  let D := fun p : ℂ × ℝ => fderiv ℝ R (p.2 • p.1) p.1
  have hd : Continuous D :=
    ((hr.continuous_fderiv (by simp)).comp (continuous_snd.smul continuous_fst)).clm_apply
      continuous_fst
  -- Record every place on the segment from F x to x where its radial
  -- derivative fails to be positive. No such segment starts at a maximum.
  let bad := ((disk ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℂ × ℝ | a p.1 ≤ p.2}) ∩
      {p : ℂ × ℝ | D p ≤ 0}
  have bk : IsCompact bad :=
    ((disk_compact.prod isCompact_Icc).inter_right
      (isClosed_le (ha.cont.comp continuous_fst) continuous_snd)).inter_right
        (isClosed_le hd continuous_const)
  have bmax : ∀ p ∈ bad, -R m < -R (F p.1) := by
    rintro ⟨x, t⟩ ⟨⟨⟨hx, ht⟩, hat⟩, hd0⟩
    change a x ≤ t at hat
    change fderiv ℝ R (t • x) x ≤ 0 at hd0
    apply neg_lt_neg
    change R (F x) < R m
    have hx' : ‖x‖ ≤ 1 := disk_mem.mp hx
    have hfx : F x ∈ disk := by
      rcases lt_or_eq_of_le hx' with hlt | he
      · exact disk_mem.mpr (bound x hlt).le
      · simpa [F, ha.eq x he.ge] using hx
    refine lt_of_le_of_ne (hmax hfx) ?_
    intro he
    have hm' : IsMaxOn (radius h) disk (F x) := by
      intro z hz
      exact le_trans (hmax hz) he.ge
    obtain ⟨hp, hb⟩ := maximum_outward h hh hi (F x) hfx hm'
    have hx1 : 1 ≤ ‖x‖ := le_of_not_gt fun hlt => (bound x hlt).ne hb
    have ht1 : t = 1 := le_antisymm ht.2 ((ha.eq x hx1).symm.le.trans hat)
    rw [ht1, one_smul] at hd0
    apply not_lt.mpr hd0
    simpa [F, ha.eq x hx1, R] using hp
  -- Compactness gives a uniform gap from the maximum, even when there
  -- are several maximizing points. We use negation to get an upper bound.
  obtain ⟨u, hu, hub⟩ := bk.exists_forall_le'
    (hfR.comp continuous_fst).neg.continuousOn bmax
  have drop : ∀ x : ℂ, ‖x‖ < 1 → -u < R (F x) → R (F x) < R x := by
    intro x hx hu'
    have hl := ha.lt x hx
    have hmono : StrictMonoOn (fun t : ℝ => R (t • x)) (Icc (a x) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (hr.continuous.comp (continuous_id.smul continuous_const)).continuousOn
      intro t ht
      have ht' := interior_subset ht
      have hdt : HasDerivAt (fun t : ℝ => t • x) x t := by
        simpa using (hasDerivAt_id' t).smul_const x
      have hdt' := (hr.differentiable (by simp) (t • x)).hasFDerivAt.comp_hasDerivAt t hdt
      change 0 < deriv (R ∘ fun t : ℝ => t • x) t
      rw [hdt'.deriv]
      by_contra! hnp
      have hb : (x, t) ∈ bad :=
        ⟨⟨⟨disk_mem.mpr hx.le, (ha.pos x).le.trans ht'.1, ht'.2⟩, ht'.1⟩, hnp⟩
      have hbad : u ≤ -R (F x) := hub (x, t) hb
      linarith
    simpa [F] using hmono (left_mem_Icc.mpr hl.le) (right_mem_Icc.mpr hl.le) hl
  refine ⟨-u, ?_, ?_⟩
  · intro x hx
    rcases lt_or_ge ‖x‖ 1 with hlt | hge
    · exact (drop x hlt hx).le
    · simp [ha.eq x hge]
  · have hm' : -u < R (F m) := by
      rw [show F m = m by simp [F, ha.eq m mb.ge]]
      linarith
    have hfreq : ∃ᶠ x in 𝓝 m, x ∈ ball (0 : ℂ) 1 := by
      rw [← mem_closure_iff_frequently, closure_ball _ one_ne_zero]
      exact hm
    obtain ⟨x, hx, hux⟩ := (hfreq.and_eventually
      (hfR.continuousAt.eventually (lt_mem_nhds hm'))).exists
    exact ⟨x, hux, drop x (by simpa [mem_ball] using hx) hux⟩

def Rotates (g : PlaneMap) : Prop :=
  ∀ x : ℂ, ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ y : ℂ, ‖y‖ = ‖x‖ → g y = w * y

lemma Rotates.norm {g : PlaneMap} (hg : Rotates g) (x : ℂ) : ‖g x‖ = ‖x‖ := by
  obtain ⟨w, hw, h⟩ := hg x
  rw [h x rfl, norm_mul, hw, one_mul]

lemma Rotates.symm {g : PlaneMap} (hg : Rotates g) : Rotates g.symm := by
  intro x
  obtain ⟨w, hw, h⟩ := hg x
  refine ⟨w⁻¹, by rw [norm_inv, hw, inv_one], ?_⟩
  intro y hy
  apply g.injective
  rw [Equiv.apply_symm_apply, h _ (by rw [norm_mul, norm_inv, hw, inv_one, one_mul, hy])]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  rw [mul_inv_cancel_left₀ hw0]

lemma Rotates.sign {g : PlaneMap} (hg : Rotates g) (b : Bool) : Rotates (signed g b) := by
  cases b
  · exact hg.symm
  · exact hg

-- Two close points of the orbit give a positive power close to the start.
lemma close_power (w z : ℂ) (hw : ‖w‖ = 1) (ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, dist (w ^ (n + 1) * z) z < ε := by
  let u := fun n : ℕ => w ^ n * z
  have hu : ∀ n, u n ∈ closedBall (0 : ℂ) ‖z‖ := by
    intro n
    simp [u, mem_closedBall, norm_pow, hw]
  obtain ⟨a, _, φ, hφ, hs⟩ := (isCompact_closedBall _ _).tendsto_subseq hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hs.cauchySeq ε he
  have h := hN (N + 1) (Nat.le_succ _)
  have hlt : φ N + 1 ≤ φ (N + 1) := hφ (Nat.lt_succ_self N)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hlt
  have hφ' : φ (N + 1) = φ N + (n + 1) := by omega
  refine ⟨n, ?_⟩
  change dist (w ^ φ (N + 1) * z) (w ^ φ N * z) < ε at h
  rw [hφ', pow_add, mul_assoc, dist_eq_norm, ← mul_sub, norm_mul,
    norm_pow, hw, one_pow, one_mul, ← dist_eq_norm] at h
  exact h

lemma no_increase {g k : PlaneMap} (hg : Rotates g) (hk : Continuous k)
    (R : ℂ → ℝ) (hr : Continuous R) (T : ℝ)
    (hstep : ∀ x, T < R x → R x ≤ R (conjugate k g x)) (x : ℂ) (hx : T < R x) :
    R (conjugate k g x) ≤ R x := by
  by_contra! hlt
  let z := k.symm x
  obtain ⟨w, hw, hgw⟩ := hg z
  let u := fun n : ℕ => k (w ^ n * z)
  have h0 : u 0 = x := by simp [u, z]
  have hs : ∀ n : ℕ, u (n + 1) = conjugate k g (u n) := by
    intro n
    have hn : ‖w ^ n * z‖ = ‖z‖ := by simp [norm_pow, hw]
    simp only [u, conjugate, Equiv.trans_apply, Equiv.symm_apply_apply, hgw _ hn,
      pow_succ', mul_assoc]
  -- After one strict increase, every later value stays above the initial
  -- value by at least the same amount, contradicting the return above.
  have hbound : ∀ n : ℕ, R (conjugate k g x) ≤ R (u (n + 1)) := by
    intro n
    induction n with
    | zero => rw [hs 0, h0]
    | succ n ih =>
      rw [hs (n + 1)]
      exact ih.trans (hstep _ ((hx.trans hlt).trans_le ih))
  have hl : (R ∘ k) z < R (conjugate k g x) := by simpa [z] using hlt
  have hnh := (hr.comp hk).continuousAt.preimage_mem_nhds (Iio_mem_nhds hl)
  obtain ⟨ε, he, hball⟩ := Metric.mem_nhds_iff.mp hnh
  obtain ⟨n, hn⟩ := close_power w z hw ε he
  exact (not_lt.mpr (hbound n)) (hball (mem_ball.mpr hn))

lemma preserves_radius {g : PlaneMap} (hg : Rotates g) (h : PlaneMap) (x : ℂ) :
    radius h (conjugate h g x) = radius h x := by
  simp only [radius, conjugate, Equiv.trans_apply, Equiv.symm_apply_apply, hg.norm]

lemma obstruct {f g : PlaneMap} {a : ℂ → ℝ} (ha : Shrinks a)
    (hf : ∀ z, f z = a z • z) (hg : Rotates g) (h k : PlaneMap)
    (hh : IsCompactlyIsotopic h) (hk : IsCompactlyIsotopic k) (b c : Bool) :
    f ≠ (conjugate h (signed g b)).trans (conjugate k (signed g c)) := by
  intro he
  obtain ⟨hh₁, hh₂⟩ := smooth_endpoint hh
  obtain ⟨T, hle, x, hx, hlt⟩ := radial_drop h hh₁ hh₂ a ha
  -- If f = B ∘ A, then B⁻¹ (f z) = A z has the same radius as z in
  -- the coordinates of the first conjugator. Hence B⁻¹ would increase
  -- that radius above T, strictly at f x.
  have hback : ∀ z, radius h (conjugate k (signed g c).symm (a z • z)) = radius h z := by
    intro z
    rw [← hf, he]
    simp only [Equiv.trans_apply, conjugate, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    exact preserves_radius (hg.sign b) h z
  have hs : ∀ y, T < radius h y →
      radius h y ≤ radius h (conjugate k (signed g c).symm y) := by
    intro y
    obtain ⟨z, rfl⟩ := f.surjective y
    rw [hf, hback]
    exact hle z
  have h := no_increase (hg.sign c).symm (smooth_endpoint hk).1.continuous
    (radius h) (hh₂.norm_sq ℝ).continuous T hs _ hx
  rw [hback] at h
  exact hlt.not_ge h

lemma obstruct_one {f g : PlaneMap} {a : ℂ → ℝ} (ha : Shrinks a)
    (hf : ∀ z, f z = a z • z) (hg : Rotates g) (h : PlaneMap)
    (hh : IsCompactlyIsotopic h) (b : Bool) : f ≠ conjugate h (signed g b) := by
  intro he
  obtain ⟨hh₁, hh₂⟩ := smooth_endpoint hh
  obtain ⟨_, _, x, _, hlt⟩ := radial_drop h hh₁ hh₂ a ha
  rw [← hf, he, preserves_radius (hg.sign b)] at hlt
  exact (lt_irrefl _ hlt)

-- The twist rotates each circle through an angle depending smoothly
-- on its squared radius. It fixes every point of norm at least two.
def profile : ContDiffBump (0 : ℝ) := ⟨1, 4, by norm_num, by norm_num⟩

def angle (x : ℂ) : ℝ := profile (‖x‖ ^ 2)

lemma angle_smooth : ContDiff ℝ ∞ angle :=
  profile.contDiff.comp (contDiff_norm_sq ℝ)

lemma angle_one : angle 1 = 1 := by
  apply profile.one_of_mem_closedBall
  simp [mem_closedBall, profile]

lemma angle_out (x : ℂ) (hx : 2 ≤ ‖x‖) : angle x = 0 := by
  apply profile.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change 4 ≤ ‖x‖ ^ 2
  nlinarith

def spin (t : ℝ) (x : ℂ) : ℂ := Complex.exp (↑(t * angle x) * Complex.I) * x

lemma spin_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℂ => spin p.1 p.2) := by
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.1 * angle p.2) :=
    contDiff_fst.mul (angle_smooth.comp contDiff_snd)
  have ht' : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (↑(p.1 * angle p.2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ht
  exact (ht'.mul (contDiff_const (c := Complex.I))).cexp.mul contDiff_snd

lemma spin_norm (t : ℝ) (x : ℂ) : ‖spin t x‖ = ‖x‖ := by
  rw [spin, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma spin_undo (t : ℝ) (x : ℂ) : spin (-t) (spin t x) = x := by
  have hx : angle (spin t x) = angle x := by rw [angle, spin_norm, angle]
  rw [spin, hx, spin, neg_mul, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
    inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

def twist (t : ℝ) : PlaneMap where
  toFun := spin t
  invFun := spin (-t)
  left_inv := spin_undo t
  right_inv x := by simpa only [neg_neg] using spin_undo (-t) x

lemma twist_rotates : Rotates (twist 1) := by
  intro x
  refine ⟨Complex.exp (↑((1 : ℝ) * angle x) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ?_⟩
  intro y hy
  change spin 1 y = _
  simp only [spin, angle, hy]

lemma twist_iso : IsCompactlyIsotopic (twist 1) := by
  refine ⟨twist, 2, ?_, rfl, spin_smooth.contDiffOn, ?_⟩
  · ext x : 1
    change spin 0 x = x
    simp [spin]
  · intro t _
    refine ⟨?_, ?_⟩
    · exact spin_smooth.comp (f := fun x : ℂ => (-t, x)) (contDiff_const.prodMk contDiff_id)
    · intro z hz
      change spin t z = z
      simp [spin, angle_out _ hz]

lemma twist_ne : twist 1 ≠ Equiv.refl ℂ := by
  intro he
  have he' : spin 1 1 = 1 := DFunLike.congr_fun he (1 : ℂ)
  have him := congrArg Complex.im he'
  simp only [spin, angle_one, mul_one, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])).ne' him

-- The same smallness bound gives a global homeomorphism and makes
-- every derivative invertible, which yields smoothness of the inverse.
lemma small_change (V : ℂ → ℂ) (hv : ContDiff ℝ ∞ V) {C : ℝ≥0}
    (hl : LipschitzWith C V) (s : ℝ) (hs : ‖s‖ * (C : ℝ) < 1) :
    ∃ e : PlaneMap, (∀ z, e z = z - s • V z) ∧ ContDiff ℝ ∞ e.symm := by
  let F := fun z : ℂ => z - s • V z
  have ha : ApproximatesLinearOn F
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ (‖s‖₊ * C) := by
    intro x _ y _
    change ‖(x - s • V x) - (y - s • V y) - (x - y)‖ ≤
      (‖s‖ * (C : ℝ)) * ‖x - y‖
    rw [show (x - s • V x) - (y - s • V y) - (x - y) = -(s • (V x - V y)) by
        rw [smul_sub]; abel, norm_neg, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl.norm_sub_le x y) (norm_nonneg s)
  have hc : ‖s‖₊ * C < ‖(ContinuousLinearMap.id ℝ ℂ)‖₊⁻¹ := by
    rw [ContinuousLinearMap.nnnorm_id, inv_one]
    exact hs
  let H := ha.toHomeomorph F (Or.inr hc)
  refine ⟨H.toEquiv, fun z => rfl, ?_⟩
  have hderiv : ∀ z : ℂ, ∃ A : ℂ ≃L[ℝ] ℂ, HasFDerivAt H (A : ℂ →L[ℝ] ℂ) z := by
    intro z
    let D := fderiv ℝ V z
    have hsmall : ‖s • D‖ < 1 := by
      rw [norm_smul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg s)) hs
    have hunit : IsUnit (1 - s • D) := (Units.oneSub (s • D) hsmall).isUnit
    have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
    let A : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (1 - s • D)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    refine ⟨A, ?_⟩
    exact (hasFDerivAt_id (𝕜 := ℝ) z).sub
      (((hv.differentiable (by simp)) z).hasFDerivAt.const_smul s)
  choose A hA using hderiv
  have hF : ContDiff ℝ ∞ F := contDiff_id.sub ((contDiff_const (c := s)).smul hv)
  exact H.contDiff_symm hA hF

lemma contraction_exists :
    ∃ (f : PlaneMap) (a : ℂ → ℝ), IsCompactlyIsotopic f ∧ Shrinks a ∧
      ∀ z, f z = a z • z := by
  -- A compactly supported vector field supplies one Lipschitz constant
  -- for choosing the size of the contraction throughout the isotopy.
  let β : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let V : ℂ → ℂ := fun x => β x • x
  have hv : ContDiff ℝ ∞ V := β.contDiff.smul contDiff_id
  have hc : HasCompactSupport V := β.hasCompactSupport.smul_right (f' := id)
  obtain ⟨C, hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hv (by simp)
  obtain ⟨ε, he, he'⟩ := exists_pos_mul_lt zero_lt_one ((C : ℝ) + 1)
  have heC : ε * (C : ℝ) < 1 := by nlinarith
  have he1 : ε < 1 := by nlinarith [mul_nonneg he.le C.coe_nonneg]
  have ho : ∀ z : ℂ, 1 ≤ ‖z‖ → β z = 0 := by
    intro z hz
    apply β.zero_of_le_dist
    rw [dist_zero_right]
    exact hz
  let a : ℂ → ℝ := fun x => 1 - ε * β x
  have ha : Shrinks a := by
    refine ⟨continuous_const.sub ((continuous_const (y := ε)).mul β.continuous), ?_, ?_, ?_⟩
    · intro x
      exact sub_pos.mpr ((mul_le_of_le_one_right he.le β.le_one).trans_lt he1)
    · intro x hx
      have hp : 0 < β x := β.pos_of_mem_ball (by rw [mem_ball, dist_zero_right]; exact hx)
      exact sub_lt_self _ (mul_pos he hp)
    · intro x hx
      simp [a, ho x hx]
  have step : ∀ t : ℝ, ∃ e : PlaneMap, t ∈ Icc (0 : ℝ) 1 →
      (∀ z, e z = z - (t * ε) • V z) ∧ ContDiff ℝ ∞ e.symm := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hsmall : ‖t * ε‖ * (C : ℝ) < 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 he.le)]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left he.le ht.2) C.coe_nonneg) heC
      obtain ⟨e, heq, hd⟩ := small_change V hv hl (t * ε) hsmall
      exact ⟨e, fun _ => ⟨heq, hd⟩⟩
    · exact ⟨Equiv.refl ℂ, fun h => (ht h).elim⟩
  choose H hH using step
  refine ⟨H 1, a, ?_, ha, ?_⟩
  · refine ⟨H, 1, ?_, rfl, ?_, ?_⟩
    · ext z : 1
      rw [(hH 0 (by simp)).1]
      simp
    · have hpath : ContDiff ℝ ∞ (fun p : ℝ × ℂ => p.2 - (p.1 * ε) • V p.2) :=
        contDiff_snd.sub ((contDiff_fst.mul (contDiff_const (c := ε))).smul
          (hv.comp contDiff_snd))
      apply hpath.contDiffOn.congr
      intro p hp
      exact (hH p.1 hp.1).1 p.2
    · intro t ht
      refine ⟨(hH t ht).2, ?_⟩
      intro z hz
      rw [(hH t ht).1]
      simp [V, ho z hz]
  · intro z
    rw [(hH 1 (by simp)).1, one_mul]
    change z - ε • (β z • z) = (1 - ε * β z) • z
    rw [sub_smul, one_smul, mul_smul]

end PlaneTwist

open PlaneTwist

theorem OMA.solution : type_of% @OMA.S_mo_275198.main := by
  obtain ⟨f, a, hf, ha, hfa⟩ := contraction_exists
  refine ⟨f, twist 1, hf, twist_iso, ?_, twist_ne,
    obstruct_one ha hfa twist_rotates, obstruct ha hfa twist_rotates⟩
  intro he
  obtain ⟨_, _, x, _, hx⟩ := radial_drop (Equiv.refl ℂ) contDiff_id contDiff_id a ha
  rw [← hfa, he, Equiv.refl_apply] at hx
  exact (lt_irrefl _ hx)

end
