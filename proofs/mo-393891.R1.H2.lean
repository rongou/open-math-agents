import OMAReductions.R_mo_393891_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-393891.lean (author @Xingkai98)
-- The merged proof of the full statement, unchanged except that its final theorem is dropped.
-- Tail: its loop loopOf (powerMap n) is an axial rotation loop (loopOf_power, circleRotation_exp,
-- act_polar_base) in the class rotationClass ^ n (loopOf_power_class); every loop is in such a class.

-- Crux. For every g : Quaternion ℝ → Quaternion ℝ that is C^∞, if
-- g u ≠ 0 for every unit quaternion u, there are n : ℤ and a continuous
-- H : I × U → U, where U is the unit quaternion sphere, such that for every
-- u : U, H (0, u) = ‖g u‖⁻¹ • g u and H (1, u) = u ^ n.

open OMA.S_mo_393891
open scoped unitInterval
open Metric Real

namespace QuaternionReduction

abbrev Q := Quaternion ℝ
abbrev U := sphere (0 : Q) 1

private theorem quat_two_ne_zero : (2 : Q) ≠ 0 := by
  intro h
  have h' : (2 : ℝ) = 0 := congrArg (fun q : Q => q.re) h
  norm_num at h'

noncomputable def imag (p : Sphere) : Q :=
  ⟨0, p.val 0, p.val 1, p.val 2⟩

private theorem normSq_imag (p : Sphere) : Quaternion.normSq (imag p) = 1 := by
  have hp := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp p.property)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hp
  rw [Quaternion.normSq_def']
  change (0 : ℝ) ^ 2 + p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1
  simpa using hp

private theorem norm_imag (p : Sphere) : ‖imag p‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, normSq_imag]
  norm_num

private theorem star_imag (p : Sphere) : star (imag p) = -imag p := by
  exact Quaternion.star_eq_neg.mpr rfl

private theorem imag_mul_self (p : Sphere) : imag p * imag p = -1 := by
  have h := Quaternion.self_mul_star (imag p)
  rw [star_imag, mul_neg, normSq_imag] at h
  simpa using congrArg Neg.neg h

private theorem imag_injective : Function.Injective imag := by
  intro p q h
  apply Subtype.ext
  apply PiLp.ext
  intro j
  fin_cases j
  · exact congrArg (fun z : Q => z.imI) h
  · exact congrArg (fun z : Q => z.imJ) h
  · exact congrArg (fun z : Q => z.imK) h

private theorem continuous_imag : Continuous imag := by
  apply Quaternion.linearIsometryEquivTuple.toHomeomorph.isEmbedding.continuous_iff.mpr
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have h (j : Fin 3) : Continuous (fun p : Sphere => p.val j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
  fin_cases i
  · exact continuous_const
  · exact h 0
  · exact h 1
  · exact h 2

noncomputable def fromImag (q : Q) (hq : ‖q‖ = 1) (hr : q.re = 0) : Sphere :=
  ⟨!₂[q.imI, q.imJ, q.imK], mem_sphere_zero_iff_norm.mpr <| by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    have h := Quaternion.normSq_eq_norm_mul_self q
    rw [hq, mul_one, Quaternion.normSq_def', hr, zero_pow (by decide), zero_add] at h
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc] using h⟩

private theorem imag_fromImag (q : Q) (hq : ‖q‖ = 1) (hr : q.re = 0) :
    imag (fromImag q hq hr) = q := by
  ext <;> simp [fromImag, imag, hr]

private theorem continuous_fromImag {X : Type*} [TopologicalSpace X]
    {f : X → Q} (hf : Continuous f) (hn : ∀ x, ‖f x‖ = 1) (hr : ∀ x, (f x).re = 0) :
    Continuous (fun x => fromImag (f x) (hn x) (hr x)) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact Quaternion.continuous_imI.comp hf
  · exact Quaternion.continuous_imJ.comp hf
  · exact Quaternion.continuous_imK.comp hf

private theorem inv_eq_star (u : U) : (u : Q)⁻¹ = star (u : Q) := by
  have hn : ‖(u : Q)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  apply inv_eq_of_mul_eq_one_right
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hn, mul_one]
  norm_num

private theorem conj_norm (u : U) (p : Sphere) : ‖(u : Q) * imag p * (u : Q)⁻¹‖ = 1 := by
  have hn : ‖(u : Q)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  simp [norm_mul, norm_imag, hn]

private theorem conj_real (u : U) (p : Sphere) :
    ((u : Q) * imag p * (u : Q)⁻¹).re = 0 := by
  let v : Q := (u : Q) * imag p * (u : Q)⁻¹
  have h : star v = -v := by
    dsimp [v]
    simp only [inv_eq_star, star_mul, star_star, star_imag, mul_neg, neg_mul, mul_assoc]
  exact Quaternion.star_eq_neg.mp h

noncomputable def act (u : U) (p : Sphere) : Sphere :=
  fromImag ((u : Q) * imag p * (u : Q)⁻¹) (conj_norm u p) (conj_real u p)

private theorem imag_act (u : U) (p : Sphere) :
    imag (act u p) = (u : Q) * imag p * (u : Q)⁻¹ :=
  imag_fromImag _ _ _

private theorem continuous_act : Continuous (fun x : U × Sphere => act x.1 x.2) := by
  apply continuous_fromImag
  have hu : Continuous (fun x : U × Sphere => (x.1 : Q)) :=
    continuous_subtype_val.comp continuous_fst
  have hi : Continuous (fun x : U × Sphere => (x.1 : Q)⁻¹) := by
    simp_rw [inv_eq_star]
    exact hu.star
  exact (hu.mul (continuous_imag.comp continuous_snd)).mul hi

private theorem act_one (p : Sphere) : act 1 p = p := by
  apply imag_injective
  simp [imag_act]

private theorem act_mul (u v : U) (p : Sphere) : act (u * v) p = act u (act v p) := by
  apply imag_injective
  simp [imag_act, mul_inv_rev, mul_assoc]

noncomputable def normalize (q : Q) (hq : q ≠ 0) : U :=
  ⟨‖q‖⁻¹ • q, mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)⟩

private theorem continuous_normalize {X : Type*} [TopologicalSpace X]
    {f : X → Q} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => normalize (f x) (hn x)) :=
  ((hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hf).subtype_mk _

private theorem normalize_two : normalize (2 : Q) quat_two_ne_zero = 1 := by
  apply Subtype.ext
  change ‖(2 : Q)‖⁻¹ • (2 : Q) = 1
  rw [show (2 : Q) = ((2 : ℝ) : Q) from by norm_cast, Quaternion.norm_coe]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Quaternion.smul_coe,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Quaternion.coe_one]

private theorem step_ne_zero {p q : Sphere} (h : dist p q < 2) :
    1 - imag q * imag p ≠ 0 := by
  intro hz
  have he := congrArg (fun z : Q => z * imag p) (sub_eq_zero.mp hz)
  simp only [one_mul, mul_assoc, imag_mul_self, mul_neg, mul_one] at he
  have hdist : dist p q = 2 := by
    have hpq : (p : EuclideanSpace ℝ (Fin 3)) = -(q : EuclideanSpace ℝ (Fin 3)) := by
      apply PiLp.ext
      intro i
      fin_cases i
      · exact congrArg (fun z : Q => z.imI) he
      · exact congrArg (fun z : Q => z.imJ) he
      · exact congrArg (fun z : Q => z.imK) he
    change ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ = 2
    rw [hpq, sub_eq_add_neg, ← neg_add, norm_neg, ← two_smul ℝ, norm_smul,
        mem_sphere_zero_iff_norm.mp q.property]
    norm_num
  linarith

noncomputable def step (p q : Sphere) (h : dist p q < 2) : U :=
  normalize (1 - imag q * imag p) (step_ne_zero h)

private theorem continuous_step {X : Type*} [TopologicalSpace X]
    {f g : X → Sphere} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, dist (f x) (g x) < 2) :
    Continuous (fun x => step (f x) (g x) (h x)) :=
  continuous_normalize
    (continuous_const.sub ((continuous_imag.comp hg).mul (continuous_imag.comp hf))) _

private theorem step_self (p : Sphere) (h : dist p p < 2) : step p p h = 1 := by
  unfold step
  simp [imag_mul_self, normalize_two, one_add_one_eq_two]

private theorem step_act (p q : Sphere) (h : dist p q < 2) : act (step p q h) p = q := by
  apply imag_injective
  rw [imag_act]
  have hnz : (step p q h : Q) ≠ 0 := by
    exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp (step p q h).property]; norm_num)
  apply (mul_right_cancel₀ hnz)
  rw [mul_assoc ((step p q h : Q) * imag p), inv_mul_cancel₀ hnz, mul_one]
  change (_ • (1 - imag q * imag p)) * imag p = imag q * (_ • (1 - imag q * imag p))
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [sub_mul, one_mul, mul_assoc (imag q), imag_mul_self, mul_neg, mul_one,
    mul_sub, mul_one, ← mul_assoc (imag q), imag_mul_self, neg_one_mul, sub_neg_eq_add,
    sub_neg_eq_add, add_comm]

private theorem step_eq_one {p q : Sphere} (hpq : p = q) (h : dist p q < 2) :
    step p q h = 1 := by
  subst q
  exact step_self p h

-- The k-th approximation evaluates the family at time min(t,k/(N+1)).
private noncomputable def clip (N k : ℕ) (t : I) : I :=
  ⟨min (t : ℝ) ((k : ℝ) / (N + 1)), le_min t.property.1 (by positivity),
    (min_le_left _ _).trans t.property.2⟩

private theorem clip_zero (N : ℕ) (t : I) : clip N 0 t = 0 := by
  apply Subtype.ext
  simpa [clip] using min_eq_right t.property.1

private theorem clip_final (N : ℕ) (t : I) : clip N (N + 1) t = t := by
  apply Subtype.ext
  have hn : (N : ℝ) + 1 ≠ 0 := by positivity
  simpa [clip, hn] using min_eq_left t.property.2

private theorem clip_at_zero (N k : ℕ) : clip N k 0 = 0 := by
  apply Subtype.ext
  have hk : (0 : ℝ) ≤ (k : ℝ) / (N + 1) := by positivity
  exact min_eq_left hk

private theorem continuous_clip (N k : ℕ) : Continuous (clip N k) :=
  (continuous_subtype_val.min continuous_const).subtype_mk _

private theorem dist_clip (N k : ℕ) (t : I) :
    dist (clip N k t) (clip N (k + 1) t) ≤ 1 / (N + 1 : ℝ) := by
  change |min (t : ℝ) ((k : ℝ) / (N + 1)) -
    min (t : ℝ) (((k + 1 : ℕ) : ℝ) / (N + 1))| ≤ _
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  have hd : (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := by positivity
  simp only [sub_self, abs_zero, Nat.cast_add, Nat.cast_one, add_div]
  rw [show (k : ℝ) / (N + 1) - ((k : ℝ) / (N + 1) + 1 / (N + 1)) =
    -(1 / (N + 1)) by ring, abs_neg, abs_of_nonneg hd, max_eq_right hd]

private theorem exists_lift_family (F : C(I × Sphere, Sphere))
    (h0 : ∀ p, F (0, p) = p) (hb : ∀ t, F (t, sphereBase) = sphereBase) :
    ∃ G : C(I × Sphere, U), (∀ t p, act (G (t, p)) p = F (t, p)) ∧
      (∀ p, G (0, p) = 1) ∧ (∀ t, G (t, sphereBase) = 1) := by
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) 2 (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let Fk (k : ℕ) : C(I × Sphere, Sphere) :=
    ⟨fun x => F (clip N k x.1, x.2), F.continuous.comp
      (((continuous_clip N k).comp continuous_fst).prodMk continuous_snd)⟩
  have hstep (k : ℕ) (x : I × Sphere) : dist (Fk k x) (Fk (k + 1) x) < 2 := by
    apply hF
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (dist_clip N k x.1).trans_lt hN
  have hzero (k : ℕ) (p : Sphere) : Fk k (0, p) = p := by
    change F (clip N k 0, p) = p
    rw [clip_at_zero, h0]
  have hbase (k : ℕ) (t : I) : Fk k (t, sphereBase) = sphereBase :=
    hb _
  have lift (k : ℕ) : ∃ G : C(I × Sphere, U), (∀ t p, act (G (t, p)) p = Fk k (t, p)) ∧
      (∀ p, G (0, p) = 1) ∧ (∀ t, G (t, sphereBase) = 1) := by
    induction k with
    | zero =>
      refine ⟨ContinuousMap.const _ 1, ?_, fun _ => rfl, fun _ => rfl⟩
      intro t p
      change act 1 p = F (clip N 0 t, p)
      rw [act_one, clip_zero, h0]
    | succ k ih =>
      obtain ⟨G, hG, hG0, hGb⟩ := ih
      let S : C(I × Sphere, U) :=
        ⟨fun x => step (Fk k x) (Fk (k + 1) x) (hstep k x),
          continuous_step (Fk k).continuous (Fk (k + 1)).continuous (hstep k)⟩
      refine ⟨S * G, ?_, ?_, ?_⟩
      · intro t p
        change act (S (t, p) * G (t, p)) p = Fk (k + 1) (t, p)
        rw [act_mul, hG]
        exact step_act _ _ (hstep k (t, p))
      · intro p
        change step (Fk k (0, p)) (Fk (k + 1) (0, p)) (hstep k (0, p)) * G (0, p) = 1
        simp only [hG0, mul_one]
        exact step_eq_one ((hzero k p).trans (hzero (k + 1) p).symm) _
      · intro t
        change step (Fk k (t, sphereBase)) (Fk (k + 1) (t, sphereBase))
          (hstep k (t, sphereBase)) *
          G (t, sphereBase) = 1
        simp only [hGb, mul_one]
        exact step_eq_one ((hbase k t).trans (hbase (k + 1) t).symm) _
  obtain ⟨G, hG, hG0, hGb⟩ := lift (N + 1)
  refine ⟨G, fun t p => (hG t p).trans ?_, hG0, hGb⟩
  change F (clip N (N + 1) t, p) = F (t, p)
  rw [clip_final]

private noncomputable def polarQuat (θ : ℝ) (p : Sphere) : Q :=
  ⟨cos θ, sin θ * p.val 0, sin θ * p.val 1, sin θ * p.val 2⟩

noncomputable def polar (θ : ℝ) (p : Sphere) : U :=
  ⟨polarQuat θ p,
    mem_sphere_zero_iff_norm.mpr <| by
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
      rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      have hp := normSq_imag p
      rw [Quaternion.normSq_def'] at hp
      change (0 : ℝ) ^ 2 + p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 at hp
      change cos θ ^ 2 + (sin θ * p.val 0) ^ 2 + (sin θ * p.val 1) ^ 2 +
        (sin θ * p.val 2) ^ 2 = 1 ^ 2
      calc
        _ = cos θ ^ 2 + sin θ ^ 2 *
              ((0 : ℝ) ^ 2 + p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2) := by ring
        _ = _ := by rw [hp, mul_one, add_comm, sin_sq_add_cos_sq, one_pow]⟩

private theorem continuous_polar : Continuous (fun z : ℝ × Sphere => polar z.1 z.2) := by
  apply Continuous.subtype_mk
  apply Quaternion.linearIsometryEquivTuple.toHomeomorph.isEmbedding.continuous_iff.mpr
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have h (j : Fin 3) : Continuous (fun z : ℝ × Sphere => z.2.val j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)
  fin_cases i
  · exact continuous_cos.comp continuous_fst
  · exact (continuous_sin.comp continuous_fst).mul (h 0)
  · exact (continuous_sin.comp continuous_fst).mul (h 1)
  · exact (continuous_sin.comp continuous_fst).mul (h 2)

private theorem polar_zero (p : Sphere) : polar 0 p = 1 := by
  apply Subtype.ext
  change polarQuat 0 p = (1 : Q)
  apply Quaternion.ext <;> simp only [Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one]
  · exact cos_zero
  all_goals
    change sin 0 * _ = 0
    rw [sin_zero, zero_mul]

private theorem polar_pi (p q : Sphere) : polar π p = polar π q := by
  apply Subtype.ext
  apply Quaternion.ext <;> simp [polar, polarQuat]

private theorem polar_neg (θ : ℝ) (p : Sphere) : polar (-θ) p = (polar θ p)⁻¹ := by
  apply Subtype.ext
  change (polar (-θ) p : Q) = ((polar θ p : U) : Q)⁻¹
  rw [inv_eq_star]
  apply Quaternion.ext
  · rw [Quaternion.re_star]
    exact cos_neg θ
  all_goals
    simp only [Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    change sin (-θ) * _ = -(sin θ * _)
    rw [sin_neg, neg_mul]

private theorem polar_add (a b : ℝ) (p : Sphere) : polar (a + b) p = polar a p * polar b p := by
  apply Subtype.ext
  change (polar (a + b) p : Q) = (polar a p : Q) * (polar b p : Q)
  have hp := normSq_imag p
  rw [Quaternion.normSq_def'] at hp
  change (0 : ℝ) ^ 2 + p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 at hp
  apply Quaternion.ext
  · rw [Quaternion.re_mul]
    change cos (a + b) = cos a * cos b - sin a * p.val 0 * (sin b * p.val 0) -
      sin a * p.val 1 * (sin b * p.val 1) - sin a * p.val 2 * (sin b * p.val 2)
    rw [cos_add]
    linear_combination sin a * sin b * hp
  · rw [Quaternion.imI_mul]
    change sin (a + b) * p.val 0 = cos a * (sin b * p.val 0) + sin a * p.val 0 * cos b +
      sin a * p.val 1 * (sin b * p.val 2) - sin a * p.val 2 * (sin b * p.val 1)
    rw [sin_add]
    ring
  · rw [Quaternion.imJ_mul]
    change sin (a + b) * p.val 1 = cos a * (sin b * p.val 1) -
      sin a * p.val 0 * (sin b * p.val 2) + sin a * p.val 1 * cos b +
      sin a * p.val 2 * (sin b * p.val 0)
    rw [sin_add]
    ring
  · rw [Quaternion.imK_mul]
    change sin (a + b) * p.val 2 = cos a * (sin b * p.val 2) +
      sin a * p.val 0 * (sin b * p.val 1) - sin a * p.val 1 * (sin b * p.val 0) +
      sin a * p.val 2 * cos b
    rw [sin_add]
    ring

private theorem polar_nat_pow (θ : ℝ) (p : Sphere) (n : ℕ) :
    polar (n * θ) p = polar θ p ^ n := by
  induction n with
  | zero => simp [polar_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, polar_add, ih, pow_succ]

private theorem polar_zpow (θ : ℝ) (p : Sphere) (n : ℤ) :
    polar (n * θ) p = polar θ p ^ n := by
  cases n with
  | ofNat n => exact polar_nat_pow θ p n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, polar_neg, polar_nat_pow, zpow_negSucc]

private theorem polar_commute (θ : ℝ) (p : Sphere) :
    Commute (polar θ p : Q) (imag p) := by
  have hf : (polar θ p : Q) = (cos θ : Q) + sin θ • imag p := by
    apply Quaternion.ext <;> simp only [Quaternion.re_add, Quaternion.imI_add,
      Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe,
      Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, zero_add]
    · change cos θ = cos θ + sin θ * 0
      simp
    all_goals rfl
  change (polar θ p : Q) * imag p = imag p * (polar θ p : Q)
  rw [hf, add_mul, mul_add, Quaternion.coe_commutes, smul_mul_assoc, mul_smul_comm]

private theorem polar_act_self (θ : ℝ) (p : Sphere) : act (polar θ p) p = p := by
  apply imag_injective
  rw [imag_act, (polar_commute θ p).eq, mul_assoc]
  have hn : (polar θ p : Q) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [mem_sphere_zero_iff_norm.mp (polar θ p).property]
    norm_num
  rw [mul_inv_cancel₀ hn, mul_one]

noncomputable def suspension : C(I × Sphere, U) :=
  ⟨fun x => polar (-(π * (x.1 : ℝ))) x.2, continuous_polar.comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).neg.prodMk continuous_snd)⟩

private theorem suspension_zero (p : Sphere) : suspension (0, p) = 1 := by
  change polar (-(π * 0)) p = 1
  simp [polar_zero]

private theorem suspension_one (p q : Sphere) : suspension (1, p) = suspension (1, q) := by
  change polar (-(π * 1)) p = polar (-(π * 1)) q
  rw [mul_one, polar_neg, polar_neg, polar_pi p q]

private theorem suspension_surjective : Function.Surjective suspension := by
  intro u
  have hu := Quaternion.normSq_eq_norm_mul_self (u : Q)
  rw [mem_sphere_zero_iff_norm.mp u.property, mul_one, Quaternion.normSq_def'] at hu
  let a : ℝ := (u : Q).re
  have ha₁ : -1 ≤ a := by
    dsimp [a]
    nlinarith [sq_nonneg (u : Q).imI, sq_nonneg (u : Q).imJ, sq_nonneg (u : Q).imK]
  have ha₂ : a ≤ 1 := by
    dsimp [a]
    nlinarith [sq_nonneg (u : Q).imI, sq_nonneg (u : Q).imJ, sq_nonneg (u : Q).imK]
  let θ := arccos a
  let t : I := ⟨θ / π, div_nonneg (arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).mpr (arccos_le_pi _)⟩
  have ht : -(π * (t : ℝ)) = -θ := by
    change -(π * (θ / π)) = -θ
    field_simp
  have hc : cos (-θ) = a := by rw [cos_neg, cos_arccos ha₁ ha₂]
  let s := sin (-θ)
  have hs : s ^ 2 + a ^ 2 = 1 := by
    rw [← hc]
    exact sin_sq_add_cos_sq _
  by_cases hz : s = 0
  · have hh : (u : Q).imI ^ 2 + (u : Q).imJ ^ 2 + (u : Q).imK ^ 2 = 0 := by
      rw [hz, zero_pow (by decide), zero_add] at hs
      dsimp [a] at hs
      linarith
    have hi : (u : Q).imI = 0 := by nlinarith [sq_nonneg (u : Q).imJ, sq_nonneg (u : Q).imK]
    have hj : (u : Q).imJ = 0 := by nlinarith [sq_nonneg (u : Q).imI, sq_nonneg (u : Q).imK]
    have hk : (u : Q).imK = 0 := by nlinarith [sq_nonneg (u : Q).imI, sq_nonneg (u : Q).imJ]
    refine ⟨(t, sphereBase), Subtype.ext ?_⟩
    change polarQuat (-(π * (t : ℝ))) sphereBase = (u : Q)
    rw [ht]
    apply Quaternion.ext
    · exact hc
    · change s * _ = (u : Q).imI
      rw [hz, zero_mul, hi]
    · change s * _ = (u : Q).imJ
      rw [hz, zero_mul, hj]
    · change s * _ = (u : Q).imK
      rw [hz, zero_mul, hk]
  · let v : Q := ⟨0, (u : Q).imI / s, (u : Q).imJ / s, (u : Q).imK / s⟩
    have hv : ‖v‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
      rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      change (0 : ℝ) ^ 2 + ((u : Q).imI / s) ^ 2 + ((u : Q).imJ / s) ^ 2 +
        ((u : Q).imK / s) ^ 2 = 1 ^ 2
      have he : (u : Q).imI ^ 2 + (u : Q).imJ ^ 2 + (u : Q).imK ^ 2 = s ^ 2 := by
        dsimp [a] at hs
        linarith
      rw [zero_pow (by decide), zero_add, div_pow, div_pow, div_pow,
        ← add_div, ← add_div, he, div_self (pow_ne_zero _ hz), one_pow]
    refine ⟨(t, fromImag v hv rfl), Subtype.ext ?_⟩
    change polarQuat (-(π * (t : ℝ))) (fromImag v hv rfl) = (u : Q)
    rw [ht]
    apply Quaternion.ext
    · exact hc
    · change s * ((u : Q).imI / s) = (u : Q).imI
      field_simp
    · change s * ((u : Q).imJ / s) = (u : Q).imJ
      field_simp
    · change s * ((u : Q).imK / s) = (u : Q).imK
      field_simp

private theorem suspension_fiber {x y : I × Sphere} (h : suspension x = suspension y) :
    x.1 = y.1 ∧ (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = y.2) := by
  have ht : x.1 = y.1 := by
    have hr := congrArg (fun u : U => (u : Q).re) h
    change cos (-(π * (x.1 : ℝ))) = cos (-(π * (y.1 : ℝ))) at hr
    simp only [cos_neg] at hr
    have hmem (t : I) : π * (t : ℝ) ∈ Set.Icc 0 π :=
      ⟨mul_nonneg pi_pos.le t.property.1, mul_le_of_le_one_right pi_pos.le t.property.2⟩
    apply Subtype.ext
    exact mul_left_cancel₀ pi_ne_zero (strictAntiOn_cos.injOn (hmem x.1) (hmem y.1) hr)
  refine ⟨ht, ?_⟩
  by_cases h0 : x.1 = 0
  · exact Or.inl h0
  by_cases h1 : x.1 = 1
  · exact Or.inr (Or.inl h1)
  right
  right
  have hp : 0 < (x.1 : ℝ) := lt_of_le_of_ne x.1.property.1
    (fun hx => h0 (Subtype.ext hx.symm))
  have hp' : (x.1 : ℝ) < 1 := lt_of_le_of_ne x.1.property.2
    (fun hx => h1 (Subtype.ext hx))
  have hn : sin (-(π * (x.1 : ℝ))) ≠ 0 := by
    rw [sin_neg, neg_ne_zero]
    exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp)
      (mul_lt_of_lt_one_right pi_pos hp')).ne'
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · have hi := congrArg (fun u : U => (u : Q).imI) h
    change sin (-(π * (x.1 : ℝ))) * x.2.val 0 = sin (-(π * (y.1 : ℝ))) * y.2.val 0 at hi
    rw [← ht] at hi
    exact mul_left_cancel₀ hn hi
  · have hi := congrArg (fun u : U => (u : Q).imJ) h
    change sin (-(π * (x.1 : ℝ))) * x.2.val 1 = sin (-(π * (y.1 : ℝ))) * y.2.val 1 at hi
    rw [← ht] at hi
    exact mul_left_cancel₀ hn hi
  · have hi := congrArg (fun u : U => (u : Q).imK) h
    change sin (-(π * (x.1 : ℝ))) * x.2.val 2 = sin (-(π * (y.1 : ℝ))) * y.2.val 2 at hi
    rw [← ht] at hi
    exact mul_left_cancel₀ hn hi

private theorem exists_descending {X : Type*} [TopologicalSpace X]
    (F : C(I × Sphere, X)) (h₀ : ∀ p q, F (0, p) = F (0, q))
    (h₁ : ∀ p q, F (1, p) = F (1, q)) :
    ∃ f : C(U, X), ∀ t p, f (suspension (t, p)) = F (t, p) := by
  let lift (q : U) := (suspension_surjective q).choose
  have hlift (q : U) : suspension (lift q) = q := (suspension_surjective q).choose_spec
  have hF (x : I × Sphere) : F (lift (suspension x)) = F x := by
    let y := lift (suspension x)
    change F y = F x
    obtain ⟨ht, h | h | h⟩ := suspension_fiber (show suspension y = suspension x from hlift _)
    · calc
        F y = F (0, y.2) := congrArg F (Prod.ext h rfl)
        _ = F (0, x.2) := h₀ _ _
        _ = F x := congrArg F (Prod.ext (h.symm.trans ht) rfl)
    · calc
        F y = F (1, y.2) := congrArg F (Prod.ext h rfl)
        _ = F (1, x.2) := h₁ _ _
        _ = F x := congrArg F (Prod.ext (h.symm.trans ht) rfl)
    · exact congrArg F (Prod.ext ht h)
  have hc : IsClosedMap suspension :=
    fun A hA => (hA.isCompact.image suspension.continuous).isClosed
  have hquot := hc.isQuotientMap suspension.continuous suspension_surjective
  refine ⟨⟨F ∘ lift, hquot.continuous_iff.mpr ?_⟩, fun t p => hF (t, p)⟩
  convert F.continuous using 1
  funext x
  exact hF x


open OMA.S_mo_393891
open scoped unitInterval OnePoint
open Metric Real Set Filter Topology

private theorem outer_isPathConnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {R : ℝ} (hR : 0 ≤ R) :
    IsPathConnected (closedBall (0 : E) R)ᶜ := by
  let f (x : E) := (1 + R / ‖x‖) • x
  have hf : ContinuousOn f ({0}ᶜ : Set E) :=
    (continuousOn_const.add (continuousOn_const.div continuous_norm.continuousOn
      (fun x hx => norm_ne_zero_iff.mpr hx))).smul continuousOn_id
  have hfn (x : E) (hx : x ≠ 0) : ‖f x‖ = ‖x‖ + R := by
    have hn := norm_pos_iff.mpr hx
    dsimp [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul,
      one_mul, div_mul_cancel₀ _ hn.ne']
  have himg : f '' ({0}ᶜ : Set E) = (closedBall (0 : E) R)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, hfn y hy]
      exact lt_add_of_pos_left _ (norm_pos_iff.mpr hy)
    · intro hx
      have hx' : R < ‖x‖ := by simpa [mem_closedBall_zero_iff] using hx
      have hn : 0 < ‖x‖ := hR.trans_lt hx'
      let y := (1 - R / ‖x‖) • x
      have hpos : 0 < 1 - R / ‖x‖ := sub_pos.mpr ((div_lt_one hn).mpr hx')
      have hny : ‖y‖ = ‖x‖ - R := by
        dsimp [y]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
      refine ⟨y, norm_ne_zero_iff.mp (by rw [hny]; exact (sub_pos.mpr hx').ne'), ?_⟩
      dsimp [f]
      rw [hny, show y = (1 - R / ‖x‖) • x from rfl, smul_smul,
        show (1 + R / (‖x‖ - R)) * (1 - R / ‖x‖) = 1 by
          field_simp [hn.ne', (sub_pos.mpr hx').ne']
          <;> ring, one_smul]
  rw [← himg]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hE (0 : E)).image' hf

private theorem exists_log_compactification {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (hE : 1 < Module.rank ℝ E) (f : C(OnePoint E, Circle)) :
    ∃ L : C(OnePoint E, ℝ), ∀ x, Circle.exp (L x) = f x := by
  let p := f (∞ : OnePoint E)
  let g : C(OnePoint E, Circle) := f * ContinuousMap.const _ p⁻¹
  have hg (x) : g x = f x * p⁻¹ := rfl
  have hInf : g ∞ = 1 := mul_inv_cancel p
  let G : C(E, Circle) := ⟨fun x => g x, g.continuous.comp OnePoint.continuous_coe⟩
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    G 0 (Complex.arg (G 0 : ℂ)) (Circle.exp_arg _)
  let S : Set (OnePoint E) := {x | 0 < (g x : ℂ).re}
  have hS : IsOpen S := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_subtype_val.comp g.continuous))
  have hInfS : (∞ : OnePoint E) ∈ S := by
    change 0 < (g ∞ : ℂ).re
    rw [hInf]
    norm_num
  obtain ⟨K, -, hK, hKS⟩ := OnePoint.continuousAt_infty.mp
    (continuous_id.continuousAt : ContinuousAt id (∞ : OnePoint E)) S (hS.mem_nhds hInfS)
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  let A : Set E := (closedBall (0 : E) R)ᶜ
  have hA : IsPathConnected A := outer_isPathConnected hE hR.le
  have hAS {x : E} (hx : x ∈ A) : (x : OnePoint E) ∈ S :=
    hKS (show x ∈ Kᶜ from fun h => hx (hKR h))
  let a (x : OnePoint E) := Complex.arg (g x : ℂ)
  have ha (x) (hx : x ∈ S) : ContinuousAt a x := by
    change ContinuousAt (Complex.arg ∘ fun y => (g y : ℂ)) x
    exact (Complex.continuousAt_arg (x := (g x : ℂ)) (Or.inl hx)).comp (x := x)
      (show ContinuousAt (fun x => (g x : ℂ)) x from
        (continuous_subtype_val.comp g.continuous).continuousAt)
  have hL' (x : E) : Circle.exp (L x) = g x := congrFun hL x
  have he (x : E) : Circle.exp (L x - a x) = 1 := by
    rw [Circle.exp_sub, hL']
    change g x / Circle.exp (Complex.arg (g x : ℂ)) = 1
    rw [Circle.exp_arg]
    exact div_self' (g x)
  obtain ⟨x₀, hx₀⟩ := hA.nonempty
  let c := L x₀ - a x₀
  have hc {x} (hx : x ∈ A) : L x - a x = c :=
    Circle.isCoveringMap_exp.constOn_of_comp hA.isConnected.isPreconnected (L.continuous.continuousOn.sub
      (fun x hx => ((ha x (hAS hx)).comp OnePoint.continuous_coe.continuousAt).continuousWithinAt))
      (fun x _ y _ => (he x).trans (he y).symm) hx hx₀
  have hlim : Tendsto L (coclosedCompact E) (𝓝 (a ∞ + c)) := by
    have hlim' := ((ha ∞ hInfS).tendsto.comp OnePoint.tendsto_coe_infty).add_const c
    apply hlim'.congr'
    filter_upwards [(isCompact_closedBall (0 : E) R).compl_mem_coclosedCompact_of_isClosed
      isClosed_closedBall] with x hx
    change a (x : OnePoint E) + c = L x
    linarith [hc hx]
  let L₀ := OnePoint.continuousMapMk L (a ∞ + c) hlim
  have hL₀ (x) : Circle.exp (L₀ x) = g x := by
    induction x using OnePoint.rec with
    | infty =>
      change Circle.exp (a ∞ + c) = g ∞
      have hc₁ : Circle.exp c = 1 := he x₀
      rw [Circle.exp_add, hc₁, mul_one]
      exact Circle.exp_arg (g ∞)
    | coe x => exact hL' x
  refine ⟨L₀ + ContinuousMap.const _ (Complex.arg (p : ℂ)), fun x => ?_⟩
  change Circle.exp (L₀ x + Complex.arg (p : ℂ)) = f x
  rw [Circle.exp_add, hL₀, Circle.exp_arg, hg, mul_assoc, inv_mul_cancel, mul_one]

private theorem exists_sphere_log (f : C(Sphere, Circle)) (hf : f sphereBase = 1) :
    ∃ L : C(Sphere, ℝ), (∀ p, Circle.exp (L p) = f p) ∧ L sphereBase = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e : OnePoint E ≃ₜ Sphere := onePointEquivSphereOfFinrankEq (by simp [E])
  have hE : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    simp [E]
  obtain ⟨L, hL⟩ := exists_log_compactification hE (f.comp ⟨e, e.continuous⟩)
  let K := L.comp ⟨e.symm, e.symm.continuous⟩
  have hK (x) : Circle.exp (K x) = f x := by simpa [K] using hL (e.symm x)
  refine ⟨K - ContinuousMap.const _ (K sphereBase), fun p => ?_, ?_⟩
  · change Circle.exp (K p - K sphereBase) = f p
    rw [Circle.exp_sub, hK, hK, hf, div_one]
  · exact sub_self _

private def axisCoefficient (u : Q) (p : Sphere) : ℝ :=
  u.imI * p.val 0 + u.imJ * p.val 1 + u.imK * p.val 2

private theorem axis_coordinates (u : Q) (p : Sphere) (h : Commute u (imag p)) :
    u.imI = axisCoefficient u p * p.val 0 ∧
    u.imJ = axisCoefficient u p * p.val 1 ∧
    u.imK = axisCoefficient u p * p.val 2 := by
  have hp : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
    have hp := normSq_imag p
    rw [Quaternion.normSq_def'] at hp
    simpa [imag] using hp
  have hI := congrArg (fun q : Q => q.imI) h.eq
  have hJ := congrArg (fun q : Q => q.imJ) h.eq
  have hK := congrArg (fun q : Q => q.imK) h.eq
  rw [Quaternion.imI_mul, Quaternion.imI_mul] at hI
  rw [Quaternion.imJ_mul, Quaternion.imJ_mul] at hJ
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at hK
  dsimp only [imag] at hI hJ hK
  dsimp only [axisCoefficient]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -u.imI * hp + p.val 1 / 2 * hK - p.val 2 / 2 * hJ
  · linear_combination -u.imJ * hp + p.val 2 / 2 * hI - p.val 0 / 2 * hK
  · linear_combination -u.imK * hp + p.val 0 / 2 * hJ - p.val 1 / 2 * hI

private theorem axis_norm (u : U) (p : Sphere) (h : Commute (u : Q) (imag p)) :
    ‖(⟨(u : Q).re, axisCoefficient u p⟩ : ℂ)‖ = 1 := by
  obtain ⟨hI, hJ, hK⟩ := axis_coordinates (u : Q) p h
  have hu := Quaternion.normSq_eq_norm_mul_self (u : Q)
  rw [mem_sphere_zero_iff_norm.mp u.property, mul_one, Quaternion.normSq_def', hI, hJ, hK] at hu
  have hp : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
    have hp := normSq_imag p
    rw [Quaternion.normSq_def'] at hp
    simpa [imag] using hp
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  rw [Complex.sq_norm, Complex.normSq_apply, one_pow]
  change (u : Q).re * (u : Q).re + axisCoefficient u p * axisCoefficient u p = 1
  linear_combination hu - axisCoefficient u p ^ 2 * hp

private theorem act_eq_self_commute (u : U) (p : Sphere) (h : act u p = p) :
    Commute (u : Q) (imag p) := by
  have hh := congrArg imag h
  rw [imag_act] at hh
  have hn : (u : Q) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [mem_sphere_zero_iff_norm.mp u.property]
    norm_num
  change (u : Q) * imag p = imag p * (u : Q)
  calc
    _ = ((u : Q) * imag p * (u : Q)⁻¹) * (u : Q) := by
      rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]
    _ = _ := congrArg (· * (u : Q)) hh

private theorem end_polar (G : C(I × Sphere, U))
    (hG : ∀ p, act (G (1, p)) p = p) (hB : G (1, sphereBase) = 1) :
    ∃ L : C(Sphere, ℝ), L sphereBase = 0 ∧ ∀ p, polar (L p) p = G (1, p) := by
  let B (p : Sphere) := G (1, p)
  have hB' : Continuous B := G.continuous.comp (continuous_const.prodMk continuous_id)
  let z : C(Sphere, Circle) := ⟨fun p => ⟨⟨(B p : Q).re, axisCoefficient (B p) p⟩,
    mem_sphere_zero_iff_norm.mpr (axis_norm (B p) p (act_eq_self_commute _ _ (hG p)))⟩, by
    apply Continuous.subtype_mk
    change Continuous (Complex.equivRealProdCLM.symm ∘
      fun p => ((B p : Q).re, axisCoefficient (B p) p))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    have hV (j : Fin 3) : Continuous (fun p : Sphere => p.val j) :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    have hQ : Continuous (fun p => (B p : Q)) := continuous_subtype_val.comp hB'
    change Continuous (fun p => ((B p : Q).re, axisCoefficient (B p) p))
    unfold axisCoefficient
    exact (Quaternion.continuous_re.comp hQ).prodMk
      (((Quaternion.continuous_imI.comp hQ).mul (hV 0)).add
        ((Quaternion.continuous_imJ.comp hQ).mul (hV 1)) |>.add
          ((Quaternion.continuous_imK.comp hQ).mul (hV 2)))⟩
  have hz : z sphereBase = 1 := by
    apply Subtype.ext
    change (⟨(B sphereBase : Q).re, axisCoefficient (B sphereBase) sphereBase⟩ : ℂ) = 1
    have h : B sphereBase = 1 := hB
    rw [h]
    apply Complex.ext
    · rfl
    · change (0 : ℝ) * _ + 0 * _ + 0 * _ = 0
      simp
  obtain ⟨L, hL, h₀⟩ := exists_sphere_log z hz
  refine ⟨L, h₀, fun p => Subtype.ext ?_⟩
  obtain ⟨hI, hJ, hK⟩ := axis_coordinates (B p : Q) p (act_eq_self_commute _ _ (hG p))
  have hRe := congrArg (fun w : Circle => (w : ℂ).re) (hL p)
  have hIm := congrArg (fun w : Circle => (w : ℂ).im) (hL p)
  change (Circle.exp (L p) : ℂ).re = (B p : Q).re at hRe
  change (Circle.exp (L p) : ℂ).im = axisCoefficient (B p) p at hIm
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hRe
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hIm
  apply Quaternion.ext
  · exact hRe
  · change sin (L p) * p.val 0 = (B p : Q).imI
    rw [hIm, ← hI]
  · change sin (L p) * p.val 1 = (B p : Q).imJ
    rw [hIm, ← hJ]
  · change sin (L p) * p.val 2 = (B p : Q).imK
    rw [hIm, ← hK]

private theorem exists_closed_lift (F : C(I × Sphere, Sphere))
    (h₀ : ∀ p, F (0, p) = p) (h₁ : ∀ p, F (1, p) = p)
    (hb : ∀ t, F (t, sphereBase) = sphereBase) :
    ∃ G : C(I × Sphere, U), (∀ t p, act (G (t, p)) p = F (t, p)) ∧
      (∀ p, G (0, p) = 1) ∧ (∀ p, G (1, p) = 1) ∧
      (∀ t, G (t, sphereBase) = 1) := by
  obtain ⟨G, hG, hG₀, hGB⟩ := exists_lift_family F h₀ hb
  obtain ⟨L, hL₀, hL⟩ := end_polar G (fun p => (hG 1 p).trans (h₁ p)) (hGB 1)
  let A : C(I × Sphere, U) := ⟨fun x => polar (-((x.1 : ℝ) * L x.2)) x.2,
    continuous_polar.comp (((continuous_subtype_val.comp continuous_fst).mul
      (L.continuous.comp continuous_snd)).neg.prodMk continuous_snd)⟩
  refine ⟨G * A, ?_, ?_, ?_, ?_⟩
  · intro t p
    change act (G (t, p) * polar (-((t : ℝ) * L p)) p) p = F (t, p)
    rw [act_mul, polar_act_self, hG]
  · intro p
    change G (0, p) * polar (-(0 * L p)) p = 1
    simp [hG₀, polar_zero]
  · intro p
    change G (1, p) * polar (-(1 * L p)) p = 1
    simp [polar_neg, hL]
  · intro t
    change G (t, sphereBase) * polar (-((t : ℝ) * L sphereBase)) sphereBase = 1
    simp [hGB, hL₀, polar_zero]


private theorem normalize_unit (u : U) (h : (u : Q) ≠ 0) : normalize (u : Q) h = u := by
  apply Subtype.ext
  change ‖(u : Q)‖⁻¹ • (u : Q) = u.val
  rw [mem_sphere_zero_iff_norm.mp u.property, inv_one, one_smul]

private noncomputable def radialExtension (f : C(U, U)) (x : Q) : Q := by
  classical
  exact if h : x = 0 then 0 else ‖x‖ • (f (normalize x h) : Q)

private theorem norm_radialExtension (f : C(U, U)) (x : Q) : ‖radialExtension f x‖ = ‖x‖ := by
  unfold radialExtension
  split_ifs with h
  · subst x
    rfl
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
      mem_sphere_zero_iff_norm.mp (f _).property, mul_one]

private theorem continuous_radialExtension (f : C(U, U)) : Continuous (radialExtension f) := by
  let A : Set Q := {0}ᶜ
  have hA : IsOpen A := isClosed_singleton.isOpen_compl
  have hn (x : A) : x.val ≠ 0 := x.property
  have hc : Continuous (fun x : A => ‖x.val‖ • (f (normalize x.val (hn x)) : Q)) :=
    continuous_subtype_val.norm.smul (continuous_subtype_val.comp (f.continuous.comp
      (continuous_normalize continuous_subtype_val hn)))
  have hOn : ContinuousOn (radialExtension f) A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hc using 1
    funext x
    exact dif_neg (hn x)
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hz : radialExtension f 0 = 0 := dif_pos rfl
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hh => ?_⟩
    rwa [hz, dist_zero_right, norm_radialExtension, ← dist_zero_right]
  · exact hOn.continuousAt (hA.mem_nhds hx)

private theorem radialExtension_on_sphere (f : C(U, U)) (u : U) :
    radialExtension f u.val = (f u : Q) := by
  have h : (u : Q) ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [mem_sphere_zero_iff_norm.mp u.property]
    norm_num
  rw [radialExtension, dif_neg h, normalize_unit, mem_sphere_zero_iff_norm.mp u.property, one_smul]

private noncomputable def smoothSphereMap (g : Q → Q) (hc : Continuous g)
    (hn : ∀ u : U, g u.val ≠ 0) : C(U, U) :=
  ⟨fun u => normalize (g u.val) (hn u), continuous_normalize (hc.comp continuous_subtype_val) hn⟩

private theorem homotopic_smooth (f : C(U, U)) : ∃ (g : Q → Q) (hc : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hn : ∀ u : U, g u.val ≠ 0), f.Homotopic (smoothSphereMap g hc.continuous hn) := by
  obtain ⟨g, hg, hDist, _⟩ := (continuous_radialExtension f).exists_contDiff_approx ⊤
    (continuous_const (y := (1 / 2 : ℝ))) (fun _ => by norm_num)
  let A (x : I × U) : Q := (f x.2 : Q) + (x.1 : ℝ) • (g x.2.val - (f x.2 : Q))
  have hA : Continuous A := (continuous_subtype_val.comp (f.continuous.comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).smul
      ((hg.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd))))
  have hOne (u : U) : A (1, u) = g u.val := by
    change (f u : Q) + (1 : ℝ) • (g u.val - (f u : Q)) = g u.val
    rw [one_smul, add_sub_cancel]
  have hNonzero (x : I × U) : A x ≠ 0 := by
    intro h
    have he := eq_neg_of_add_eq_zero_left h
    have hNorm := congrArg norm he
    rw [norm_neg, mem_sphere_zero_iff_norm.mp (f x.2).property, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg x.1.property.1] at hNorm
    have hh := hDist x.2.val
    rw [radialExtension_on_sphere, dist_eq_norm] at hh
    have hBound := mul_le_of_le_one_left (norm_nonneg (g x.2.val - (f x.2 : Q))) x.1.property.2
    linarith
  let hn (u : U) : g u.val ≠ 0 := hOne u ▸ hNonzero (1, u)
  refine ⟨g, hg, hn, ⟨⟨⟨fun x => normalize (A x) (hNonzero x),
    continuous_normalize hA hNonzero⟩, fun u => ?_, fun u => ?_⟩⟩⟩
  · have he : A (0, u) = (f u : Q) := by simp [A]
    exact Subtype.ext (by simp [normalize, he, mem_sphere_zero_iff_norm.mp (f u).property])
  · exact Subtype.ext (by simp [normalize, smoothSphereMap, hOne])


private noncomputable def clippedLatitude (a : I) (ha : (a : ℝ) < 1) (s t : I) : I :=
  ⟨max 0 (((t : ℝ) - (s : ℝ) * (a : ℝ)) / (1 - (s : ℝ) * (a : ℝ))), le_max_left _ _, by
    have hh : 0 < 1 - (s : ℝ) * (a : ℝ) := sub_pos.mpr
      ((mul_le_of_le_one_left a.property.1 s.property.2).trans_lt ha)
    exact max_le zero_le_one ((div_le_one hh).mpr (sub_le_sub_right t.property.2 _))⟩

private theorem continuous_clippedLatitude (a : I) (ha : (a : ℝ) < 1) :
    Continuous (fun x : I × I => clippedLatitude a ha x.1 x.2) := by
  have hs : Continuous (fun x : I × I => (x.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun x : I × I => (x.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  exact (continuous_const.max ((ht.sub (hs.mul_const (a : ℝ))).div
    (continuous_const.sub (hs.mul_const (a : ℝ))) fun x => (sub_pos.mpr
      ((mul_le_of_le_one_left a.property.1 x.1.property.2).trans_lt ha)).ne')).subtype_mk _

private theorem clippedLatitude_initial (a : I) (ha : (a : ℝ) < 1) (t : I) :
    clippedLatitude a ha 0 t = t := by
  apply Subtype.ext
  change max 0 (((t : ℝ) - 0 * (a : ℝ)) / (1 - 0 * (a : ℝ))) = (t : ℝ)
  simp [max_eq_right t.property.1]

private theorem clippedLatitude_south (a : I) (ha : (a : ℝ) < 1) (s : I) :
    clippedLatitude a ha s 0 = 0 := by
  apply Subtype.ext
  change max 0 ((0 - (s : ℝ) * (a : ℝ)) / (1 - (s : ℝ) * (a : ℝ))) = 0
  have hh : 0 ≤ 1 - (s : ℝ) * (a : ℝ) := sub_nonneg.mpr
    ((mul_le_of_le_one_left a.property.1 s.property.2).trans ha.le)
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (mul_nonneg s.property.1 a.property.1)) hh)

private theorem clippedLatitude_north (a : I) (ha : (a : ℝ) < 1) (s : I) :
    clippedLatitude a ha s 1 = 1 := by
  apply Subtype.ext
  change max 0 ((1 - (s : ℝ) * (a : ℝ)) / (1 - (s : ℝ) * (a : ℝ))) = 1
  rw [div_self (sub_pos.mpr ((mul_le_of_le_one_left a.property.1 s.property.2).trans_lt ha)).ne']
  exact max_eq_right zero_le_one

private theorem clippedLatitude_collapsed (a : I) (ha : (a : ℝ) < 1) (t : I)
    (ht : (t : ℝ) ≤ (a : ℝ)) : clippedLatitude a ha 1 t = 0 := by
  apply Subtype.ext
  change max 0 (((t : ℝ) - 1 * (a : ℝ)) / (1 - 1 * (a : ℝ))) = 0
  rw [one_mul]
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr ha.le))

private theorem exists_cap_collapse (a : I) (ha : (a : ℝ) < 1) :
    ∃ c : C(U, U), (ContinuousMap.id U).Homotopic c ∧
      (∀ t p, c (suspension (t, p)) = suspension (clippedLatitude a ha 1 t, p)) ∧
      (∀ (t : I) p, (t : ℝ) ≤ (a : ℝ) → c (suspension (t, p)) = 1) := by
  let F : C((I × Sphere) × I, U) := ⟨fun x =>
    suspension (clippedLatitude a ha x.2 x.1.1, x.1.2), suspension.continuous.comp
      (((continuous_clippedLatitude a ha).comp (continuous_snd.prodMk
        (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst))⟩
  have h₀ (p q : Sphere) : F.curry (0, p) = F.curry (0, q) := by
    apply DFunLike.ext
    intro s
    change suspension (clippedLatitude a ha s 0, p) = suspension (clippedLatitude a ha s 0, q)
    rw [clippedLatitude_south, suspension_zero, suspension_zero]
  have h₁ (p q : Sphere) : F.curry (1, p) = F.curry (1, q) := by
    apply DFunLike.ext
    intro s
    change suspension (clippedLatitude a ha s 1, p) = suspension (clippedLatitude a ha s 1, q)
    rw [clippedLatitude_north, suspension_one p q]
  obtain ⟨G, hG⟩ := exists_descending F.curry h₀ h₁
  have hEval (s t : I) (p : Sphere) :
      G (suspension (t, p)) s = suspension (clippedLatitude a ha s t, p) :=
    congrArg (fun h : C(I, U) => h s) (hG t p)
  let c : C(U, U) := ⟨fun u => G u 1, G.continuous.eval continuous_const⟩
  refine ⟨c, ⟨⟨⟨fun x => G x.2 x.1,
    (G.continuous.comp continuous_snd).eval continuous_fst⟩, ?_, fun _ => rfl⟩⟩,
    hEval 1, ?_⟩
  · intro u
    obtain ⟨⟨t, p⟩, rfl⟩ := suspension_surjective u
    change G (suspension (t, p)) 0 = suspension (t, p)
    rw [hEval, clippedLatitude_initial]
  · intro t p ht
    change G (suspension (t, p)) 1 = 1
    rw [hEval, clippedLatitude_collapsed a ha t ht, suspension_zero]


private noncomputable def familyEvaluation : C((C(U, U) × I) × Sphere, Sphere) :=
  ⟨fun x => act ((x.1.1 (suspension (x.1.2, sphereBase)))⁻¹ *
      x.1.1 (suspension (x.1.2, x.2))) x.2, by
    have hF : Continuous (fun x : (C(U, U) × I) × Sphere => x.1.1) :=
      continuous_fst.comp continuous_fst
    have ht : Continuous (fun x : (C(U, U) × I) × Sphere => x.1.2) :=
      continuous_snd.comp continuous_fst
    have ev : Continuous (fun x : C(U, U) × U => x.1 x.2) := continuous_eval
    have hB := ev.comp (hF.prodMk (suspension.continuous.comp (ht.prodMk
      (continuous_const (y := sphereBase)))))
    have hP := ev.comp (hF.prodMk (suspension.continuous.comp (ht.prodMk
      (continuous_snd : Continuous (Prod.snd : (C(U, U) × I) × Sphere → Sphere)))))
    have hA : Continuous (fun x : (C(U, U) × I) × Sphere =>
        (x.1.1 (suspension (x.1.2, sphereBase)))⁻¹ * x.1.1 (suspension (x.1.2, x.2))) :=
      hB.inv.mul hP
    let K (x : (C(U, U) × I) × Sphere) : U × Sphere :=
      ((x.1.1 (suspension (x.1.2, sphereBase)))⁻¹ * x.1.1 (suspension (x.1.2, x.2)), x.2)
    have hK : Continuous K := hA.prodMk continuous_snd
    change Continuous ((fun z : U × Sphere => act z.1 z.2) ∘ K)
    exact continuous_act.comp hK⟩

private noncomputable def familyBased : C(C(U, U) × I, BasedMaps) :=
  ⟨fun x => ⟨familyEvaluation.curry x, by
    change act ((x.1 (suspension (x.2, sphereBase)))⁻¹ *
      x.1 (suspension (x.2, sphereBase))) sphereBase = sphereBase
    rw [inv_mul_cancel, act_one]⟩, continuous_induced_rng.2 familyEvaluation.curry.continuous⟩

private theorem familyBased_zero (f : C(U, U)) : familyBased (f, 0) = identityMap := by
  apply Subtype.ext
  apply DFunLike.ext
  intro p
  change act ((f (suspension (0, sphereBase)))⁻¹ * f (suspension (0, p))) p = p
  rw [suspension_zero, suspension_zero, inv_mul_cancel, act_one]

private theorem familyBased_one (f : C(U, U)) : familyBased (f, 1) = identityMap := by
  apply Subtype.ext
  apply DFunLike.ext
  intro p
  change act ((f (suspension (1, sphereBase)))⁻¹ * f (suspension (1, p))) p = p
  rw [suspension_one p sphereBase, inv_mul_cancel, act_one]

private noncomputable def loopOf (f : C(U, U)) : Path identityMap identityMap where
  toFun t := familyBased (f, t)
  continuous_toFun := familyBased.continuous.comp (continuous_const.prodMk continuous_id)
  source' := familyBased_zero f
  target' := familyBased_one f

private theorem loopOf_homotopic {f g : C(U, U)} (h : f.Homotopic g) :
    (loopOf f).Homotopic (loopOf g) := by
  obtain ⟨H⟩ := h
  let K : C(I × I, C(U, U) × I) :=
    ⟨fun x => (H.curry x.1, x.2), (H.curry.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨⟨⟨familyBased.comp K, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · change familyBased (H.curry 0, t) = familyBased (f, t)
    have he : H.curry 0 = f := ContinuousMap.ext (fun q => H.map_zero_left q)
    rw [he]
  · change familyBased (H.curry 1, t) = familyBased (g, t)
    have he : H.curry 1 = g := ContinuousMap.ext (fun q => H.map_one_left q)
    rw [he]
  · intro t x hx
    change familyBased (H.curry t, x) = familyBased (f, x)
    rcases hx with hx | hx
    · rw [show x = 0 from hx, familyBased_zero, familyBased_zero]
    · rw [show x = 1 from hx, familyBased_one, familyBased_one]

private theorem loopOf_surjective : Function.Surjective loopOf := by
  intro γ
  let F := (⟨fun t => (γ t).val, continuous_subtype_val.comp γ.continuous⟩ :
    C(I, C(Sphere, Sphere))).uncurry
  have h₀ (p : Sphere) : F (0, p) = p := by
    change (γ 0).val p = p
    rw [γ.source]
    rfl
  have h₁ (p : Sphere) : F (1, p) = p := by
    change (γ 1).val p = p
    rw [γ.target]
    rfl
  have hb (t : I) : F (t, sphereBase) = sphereBase := (γ t).property
  obtain ⟨G, hG, hG₀, hG₁, hGB⟩ := exists_closed_lift F h₀ h₁ hb
  obtain ⟨f, hf⟩ := exists_descending G (fun p q => (hG₀ p).trans (hG₀ q).symm)
    (fun p q => (hG₁ p).trans (hG₁ q).symm)
  refine ⟨f, ?_⟩
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  apply DFunLike.ext
  intro p
  change act ((f (suspension (t, sphereBase)))⁻¹ * f (suspension (t, p))) p = F (t, p)
  rw [hf, hf, hGB, inv_one, one_mul, hG]

private noncomputable def powerMap (n : ℤ) : C(U, U) :=
  ⟨fun q => q ^ n, continuous_id.zpow n⟩

section SphereDegree
open scoped InnerProductSpace
open Set Filter Topology MeasureTheory Function

private noncomputable abbrev DegreeSpace := (ℝ ∙ (1 : Q))ᗮ

private noncomputable def degreeChart :
    OpenPartialHomeomorph U DegreeSpace :=
  stereographic (norm_one (α := Q))

private noncomputable def degreeSphere : OnePoint DegreeSpace ≃ₜ U :=
  onePointHyperplaneHomeoUnitSphere (norm_one (α := Q))

private theorem degreeChart_source : degreeChart.source = {(1 : U)}ᶜ := rfl
private theorem degreeChart_target : degreeChart.target = Set.univ := rfl

private theorem degreeSphere_infty : degreeSphere ∞ = 1 := rfl
private theorem degreeSphere_coe (x : DegreeSpace) :
    degreeSphere (x : OnePoint DegreeSpace) = degreeChart.symm x := rfl

private theorem degreeSphere_symm_coe {u : U} (hu : u ≠ 1) :
    degreeSphere.symm u = (degreeChart u : OnePoint DegreeSpace) := by
  apply degreeSphere.injective
  rw [Homeomorph.apply_symm_apply, degreeSphere_coe]
  exact (degreeChart.left_inv (by simpa [degreeChart_source] using hu)).symm

private noncomputable def degreeSphereMap : C(OnePoint DegreeSpace, U) :=
  ⟨degreeSphere, degreeSphere.continuous⟩

private noncomputable def degreeSphereInv : C(U, OnePoint DegreeSpace) :=
  ⟨degreeSphere.symm, degreeSphere.symm.continuous⟩

private noncomputable def degreeCoordinate (f : C(U, U)) (x : DegreeSpace) : DegreeSpace :=
  degreeChart (f (degreeSphere x))

open scoped ContDiff in
private theorem degreeCoordinate_diff (g : Q → Q) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hn : ∀ u : U, g u.val ≠ 0) (f : C(U, U))
    (hf : ∀ u : U, (f u : Q) = ‖g u.val‖⁻¹ • g u.val)
    {x : DegreeSpace} (hx : f (degreeSphere x) ≠ 1) :
    DifferentiableAt ℝ (degreeCoordinate f) x := by
  let w : DegreeSpace → Q := stereoInvFunAux (1 : Q) ∘ ((↑) : DegreeSpace → Q)
  have hw (z : DegreeSpace) : w z = (degreeSphere z : Q) := rfl
  have hDiff (z : DegreeSpace) : DifferentiableAt ℝ w z :=
    ((contDiff_stereoInvFunAux (v := (1 : Q)) (m := (↑(⊤ : ℕ∞) : ℕ∞ω))).differentiable (by simp)).differentiableAt.comp z
      (Submodule.subtypeL DegreeSpace).differentiableAt
  let G := g ∘ w
  have hG : DifferentiableAt ℝ G x := (hg.differentiable (by simp)).differentiableAt.comp x (hDiff x)
  have hGx : G x ≠ 0 := by simpa [G, Function.comp_def, hw] using hn (degreeSphere x)
  have hN : DifferentiableAt ℝ (fun z => ‖G z‖⁻¹ • G z) x := by
    have hd : DifferentiableAt ℝ (fun z => ‖G z‖) x :=
      ((contDiffAt_norm ℝ (n := 1) hGx).differentiableAt (by simp)).comp x hG
    exact (hd.inv (show ‖G x‖ ≠ 0 from norm_ne_zero_iff.mpr hGx)).smul hG
  have hF : DifferentiableAt ℝ (fun z : DegreeSpace => (f (degreeSphere z) : Q)) x := by
    convert hN using 1
    funext z
    exact hf (degreeSphere z)
  have him : innerSL ℝ (1 : Q) (f (degreeSphere x) : Q) ≠ 1 := by
    intro h
    apply hx
    apply Subtype.ext
    symm
    exact (inner_eq_one_iff_of_norm_eq_one (norm_one (α := Q))
      (norm_eq_of_mem_sphere (f (degreeSphere x)))).mp h
  have hS : DifferentiableAt ℝ (stereoToFun (1 : Q)) (f (degreeSphere x) : Q) :=
    ((contDiffOn_stereoToFun (v := (1 : Q)) (n := 1)).contDiffAt
      ((isOpen_ne_fun (innerSL ℝ (1 : Q)).continuous continuous_const).mem_nhds him)).differentiableAt (by simp)
  change DifferentiableAt ℝ (stereoToFun (1 : Q) ∘
    (fun z : DegreeSpace => (f (degreeSphere z) : Q))) x
  exact hS.comp x hF

private theorem degreeSpace_finrank : Module.finrank ℝ DegreeSpace = 3 := by
  have hq : Module.finrank ℝ Q = 4 := by
    rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq]
    simp
  letI : Fact (Module.finrank ℝ Q = 3 + 1) := ⟨hq⟩
  exact Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 3)
    (one_ne_zero : (1 : Q) ≠ 0)

-- Sard's theorem excludes the critical values. Exclude the image of the chart pole as well.
private theorem exists_degree_regular (f : C(U, U))
    (hdf : ∀ x : DegreeSpace, f (degreeSphere x) ≠ 1 →
      DifferentiableAt ℝ (degreeCoordinate f) x) :
    ∃ b : DegreeSpace, f 1 ≠ degreeSphere b ∧ ∀ x : DegreeSpace,
      f (degreeSphere x) = degreeSphere b → (fderiv ℝ (degreeCoordinate f) x).det ≠ 0 := by
  letI : MeasurableSpace DegreeSpace := borel _
  letI : BorelSpace DegreeSpace := ⟨rfl⟩
  haveI : Nontrivial DegreeSpace := by
    by_contra! h
    letI := h
    have h0 : Module.finrank ℝ DegreeSpace = 0 := Module.finrank_zero_of_subsingleton
    have h3 := degreeSpace_finrank
    omega
  let μ : Measure DegreeSpace := Measure.addHaar
  let K : Set DegreeSpace := {x | f (degreeSphere x) ≠ 1 ∧
    (fderiv ℝ (degreeCoordinate f) x).det = 0}
  let B := degreeCoordinate f '' K ∪ {degreeChart (f 1)}
  have hμ : μ (degreeCoordinate f '' K) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x hx => (hdf x hx.1).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => hx.2)
  have hB : μ B = 0 := measure_union_null hμ (measure_singleton _)
  have hpos : 0 < μ (Set.univ : Set DegreeSpace) :=
    isOpen_univ.measure_pos μ Set.univ_nonempty
  have hne : ∃ b, b ∉ B := by
    by_contra! h
    rw [Set.eq_univ_of_forall h] at hB
    exact hpos.ne' hB
  obtain ⟨b, hb⟩ := hne
  have hL (x : DegreeSpace) : degreeChart (degreeSphere x) = x :=
    degreeChart.right_inv (by simp [degreeChart_target])
  refine ⟨b, ?_, ?_⟩
  · intro hf
    exact hb (Or.inr (by simp [hf, hL]))
  · intro x hx he
    have hy : degreeSphere b ≠ 1 := by
      rw [← degreeSphere_infty, degreeSphere.injective.ne_iff]
      exact OnePoint.coe_ne_infty b
    exact hb (Or.inl ⟨x, ⟨ne_of_eq_of_ne hx hy, he⟩, by simp [degreeCoordinate, hx, hL]⟩)

private theorem derivative_control {f : DegreeSpace → DegreeSpace} {x : DegreeSpace}
    (hd : DifferentiableAt ℝ f x) (hD : (fderiv ℝ f x).det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (∀ z, 2 * c * ‖z‖ ≤ ‖fderiv ℝ f x z‖) ∧
      ∀ᶠ z in 𝓝 x, ‖f z - f x - fderiv ℝ f x (z - x)‖ ≤ c * ‖z - x‖ := by
  let L := fderiv ℝ f x
  have hinj : Function.Injective L :=
    LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hD))
  let A : DegreeSpace ≃L[ℝ] DegreeSpace :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  let C := max 1 ‖A.symm.toContinuousLinearMap‖
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let c := (2 * C)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hC)
  refine ⟨c, hc, ?_, hd.hasFDerivAt.isLittleO.bound hc⟩
  intro z
  have hh : ‖z‖ ≤ C * ‖L z‖ := by
    calc
      ‖z‖ = ‖A.symm (A z)‖ := by rw [A.symm_apply_apply]
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A z‖ := A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C * ‖L z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have he : 2 * c = C⁻¹ := by
    dsimp [c]
    field_simp
  rw [he, inv_mul_le_iff₀ hC]
  exact hh


section Compactified

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

private def exterior (R : ℝ) : Set (OnePoint E) :=
  OnePoint.some '' {x : E | R < ‖x‖} ∪ {∞}

private theorem exterior_mem (R : ℝ) : exterior (E := E) R ∈ 𝓝 ∞ := by
  have h := OnePoint.hasBasis_nhds_infty (X := E)
  rw [h.mem_iff]
  refine ⟨closedBall (0 : E) R, ⟨isClosed_closedBall, isCompact_closedBall _ _⟩, ?_⟩
  have he : (closedBall (0 : E) R)ᶜ = {x : E | R < ‖x‖} := by
    ext x
    simp [dist_zero_right]
  rw [he]
  exact Subset.rfl

private theorem exterior_basis {s : Set (OnePoint E)} (hs : s ∈ 𝓝 ∞) :
    ∃ R : ℝ, exterior R ⊆ s := by
  obtain ⟨K, ⟨_, hK⟩, hs'⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  have hsub : {x : E | R < ‖x‖} ⊆ Kᶜ := fun x hx hxK =>
    (not_le.mpr hx) (by simpa [dist_zero_right] using hR hxK)
  exact ⟨R, (union_subset_union (image_mono hsub) Subset.rfl).trans hs'⟩

private theorem continuous_compact_family {X : Type*} [TopologicalSpace X]
    (F : X × E → OnePoint E) (hF : Continuous F)
    (hFar : ∀ R : ℝ, ∃ S : ℝ, ∀ t x, S < ‖x‖ → F (t, x) ∈ exterior R) :
    Continuous (fun z : X × OnePoint E => z.2.elim ∞ (fun x => F (z.1, x))) := by
  let G (z : X × OnePoint E) := z.2.elim ∞ (fun x => F (z.1, x))
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, p⟩
  induction p using OnePoint.rec with
  | coe x =>
    let j : X × E → X × OnePoint E := Prod.map id OnePoint.some
    have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    exact (hj.continuousAt_iff (g := G) (x := (t, x))).mp hF.continuousAt
  | infty =>
    change Tendsto G (𝓝 (t, ∞)) (𝓝 ∞)
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨R, hR⟩ := exterior_basis hs
    obtain ⟨S, hS⟩ := hFar R
    have hn : ∀ᶠ z : X × OnePoint E in 𝓝 (t, ∞), z.2 ∈ exterior (E := E) S :=
      continuous_snd.continuousAt (exterior_mem S)
    filter_upwards [hn] with ⟨u, p⟩ hp
    apply hR
    rcases hp with ⟨x, hx, rfl⟩ | hp
    · exact hS u x hx
    · have hp' : p = ∞ := mem_singleton_iff.mp hp
      rw [hp']
      exact Or.inr rfl

private noncomputable def fractionalPoint (z : E × ℝ) : OnePoint E :=
  if 0 < z.2 then ((z.2⁻¹ • z.1 : E) : OnePoint E) else ∞

private theorem continuousAt_fractionalPoint (z : E × ℝ)
    (hz : 0 < z.2 ∨ z.1 ≠ 0) :
    ContinuousAt fractionalPoint z := by
  by_cases h : 0 < z.2
  · have he : ∀ᶠ w : E × ℝ in 𝓝 z, 0 < w.2 :=
      (isOpen_lt' 0).mem_nhds h |> continuous_snd.continuousAt
    apply ContinuousAt.congr
      ((OnePoint.continuous_coe.continuousAt).comp
        ((continuous_snd.continuousAt.inv₀ h.ne').smul continuous_fst.continuousAt))
    filter_upwards [he] with w hw
    simp [fractionalPoint, hw]
  · rw [ContinuousAt, fractionalPoint, if_neg h, Filter.tendsto_def]
    intro s hs
    obtain ⟨R, hR⟩ := exterior_basis hs
    have hz' : 0 < ‖z.1‖ := norm_pos_iff.mpr (hz.resolve_left h)
    have hr : z.2 * max R 1 < ‖z.1‖ :=
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (le_max_right R 1 |>.trans' zero_le_one)).trans_lt hz'
    have he : ∀ᶠ w : E × ℝ in 𝓝 z, w.2 * max R 1 < ‖w.1‖ :=
      ((continuous_snd.mul_const _).continuousAt.eventually_lt continuous_fst.norm.continuousAt hr)
    filter_upwards [he] with w hw
    apply hR
    by_cases hw' : 0 < w.2
    · rw [fractionalPoint, if_pos hw']
      refine Or.inl ⟨_, ?_, rfl⟩
      rw [mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw'),
        lt_inv_mul_iff₀ hw']
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hw'.le).trans_lt hw
    · rw [fractionalPoint, if_neg hw']
      exact Or.inr rfl

private noncomputable def shrinkingFamily (r : ℝ) (z : I × OnePoint E) : OnePoint E :=
  z.2.elim ∞ (fun x => fractionalPoint (x, 1 - ((z.1 : ℝ) / r) * ‖x‖))

private theorem shrinkingFamily_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (shrinkingFamily (E := E) r) := by
  apply continuous_compact_family (fun z : I × E =>
    fractionalPoint (z.2, 1 - ((z.1 : ℝ) / r) * ‖z.2‖))
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨s, x⟩
    let k (z : I × E) := (z.2, 1 - ((z.1 : ℝ) / r) * ‖z.2‖)
    have hk : Continuous k := continuous_snd.prodMk (continuous_const.sub
      (((continuous_subtype_val.comp continuous_fst).div_const _).mul continuous_snd.norm))
    exact (continuousAt_fractionalPoint (k (s, x)) (by
      by_cases hx : x = 0
      · left
        simp [k, hx]
      · exact Or.inr hx)).comp hk.continuousAt
  · intro R
    refine ⟨R, fun t x hx => ?_⟩
    let d := 1 - ((t : ℝ) / r) * ‖x‖
    change fractionalPoint (x, d) ∈ exterior R
    by_cases hd : 0 < d
    · rw [fractionalPoint, if_pos hd]
      refine Or.inl ⟨_, ?_, rfl⟩
      rw [mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
      apply hx.trans_le
      apply le_mul_of_one_le_left (norm_nonneg _)
      apply (one_le_inv₀ hd).mpr
      exact sub_le_self _ (mul_nonneg (div_nonneg t.property.1 hr.le) (norm_nonneg _))
    · rw [fractionalPoint, if_neg hd]
      exact Or.inr rfl

private noncomputable def shrinkingMap (r : ℝ) (hr : 0 < r) :
    C(OnePoint E, OnePoint E) :=
  ⟨fun x => shrinkingFamily r (1, x),
    (shrinkingFamily_continuous hr).comp (continuous_const.prodMk continuous_id)⟩

private theorem shrinkingMap_homotopic (r : ℝ) (hr : 0 < r) :
    (ContinuousMap.id (OnePoint E)).Homotopic (shrinkingMap r hr) := by
  refine ⟨⟨⟨shrinkingFamily r, shrinkingFamily_continuous hr⟩, ?_, fun _ => rfl⟩⟩
  intro x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => simp [shrinkingFamily, fractionalPoint]

private theorem shrinkingMap_outside (r : ℝ) (hr : 0 < r) {x : E} (hx : r ≤ ‖x‖) :
    shrinkingMap r hr (x : OnePoint E) = ∞ := by
  change fractionalPoint (x, 1 - (1 / r) * ‖x‖) = ∞
  rw [fractionalPoint, if_neg]
  have h : (1 : ℝ) ≤ (1 / r) * ‖x‖ := by
    rw [one_div, le_inv_mul_iff₀ hr, mul_one]
    exact hx
  exact not_lt.mpr (sub_nonpos.mpr h)

private noncomputable def translationFamily (v : E) (z : I × OnePoint E) : OnePoint E :=
  z.2.elim ∞ (fun x => (↑(x + (z.1 : ℝ) • v) : OnePoint E))

private theorem translationFamily_continuous (v : E) :
    Continuous (translationFamily v) := by
  apply continuous_compact_family (fun z : I × E =>
    (↑(z.2 + (z.1 : ℝ) • v) : OnePoint E))
  · exact OnePoint.continuous_coe.comp
      (continuous_snd.add ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  · intro R
    refine ⟨R + ‖v‖, fun t x hx => Or.inl ⟨_, ?_, rfl⟩⟩
    change R < ‖x + (t : ℝ) • v‖
    have h := norm_sub_le (x + (t : ℝ) • v) ((t : ℝ) • v)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1] at h
    have ht := mul_le_of_le_one_left (norm_nonneg v) t.property.2
    linarith

private noncomputable def translationMap (v : E) : C(OnePoint E, OnePoint E) :=
  ⟨fun x => translationFamily v (1, x),
    (translationFamily_continuous v).comp (continuous_const.prodMk continuous_id)⟩

private theorem translationMap_homotopic (v : E) :
    (ContinuousMap.id (OnePoint E)).Homotopic (translationMap v) := by
  refine ⟨⟨⟨translationFamily v, translationFamily_continuous v⟩, ?_, fun _ => rfl⟩⟩
  intro x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => simp [translationFamily]

end Compactified
private abbrev DegreePoint := OnePoint DegreeSpace

private def coordinateFiber (F : C(DegreePoint, DegreePoint)) (b : DegreeSpace) : Set DegreeSpace :=
  {x | F (x : DegreePoint) = (b : DegreePoint)}

private theorem coordinate_fiber_estimates (F : C(DegreePoint, DegreePoint)) (f : DegreeSpace → DegreeSpace)
    (b : DegreeSpace)
    (hcoord : ∀ x : DegreeSpace, F (x : DegreePoint) ≠ ∞ → F (x : DegreePoint) = (f x : DegreePoint))
    (hreg : ∀ x ∈ coordinateFiber F b, DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).det ≠ 0)
    (a : coordinateFiber F b) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ f a = b ∧
      (∀ z, 2 * c * ‖z‖ ≤ ‖fderiv ℝ f a z‖) ∧
      ∀ x ∈ ball a.val δ, F (x : DegreePoint) ≠ ∞ ∧
        ‖f x - b - fderiv ℝ f a (x - a)‖ ≤ c * ‖x - a‖ := by
  have ha : F (a.val : DegreePoint) = (b : DegreePoint) := a.property
  have ha' : F (a.val : DegreePoint) ≠ ∞ := ha ▸ OnePoint.coe_ne_infty b
  have hab : f a = b := OnePoint.coe_injective ((hcoord a ha').symm.trans ha)
  obtain ⟨c, hc, hbound, herr⟩ := derivative_control (hreg _ a.property).1 (hreg _ a.property).2
  have hfin : ∀ᶠ x : DegreeSpace in 𝓝 a.val, F (x : DegreePoint) ≠ ∞ :=
    ((F.continuous.comp OnePoint.continuous_coe).continuousAt.tendsto)
      (isOpen_compl_singleton.mem_nhds ha')
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hfin.and herr)
  refine ⟨c, δ, hc, hδ, hab, hbound, fun x hx => ?_⟩
  simpa only [mem_setOf_eq, hab] using hball hx

-- The inverse image of the regular value is compact, and the derivative isolates every point.
private theorem coordinateFiber_finite (F : C(DegreePoint, DegreePoint)) (f : DegreeSpace → DegreeSpace)
    (b : DegreeSpace) (hInf : F ∞ ≠ (b : DegreePoint))
    (hcoord : ∀ x : DegreeSpace, F (x : DegreePoint) ≠ ∞ → F (x : DegreePoint) = (f x : DegreePoint))
    (hreg : ∀ x ∈ coordinateFiber F b, DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).det ≠ 0) :
    (coordinateFiber F b).Finite := by
  have hi : OnePoint.some '' coordinateFiber F b = F ⁻¹' {(b : DegreePoint)} := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      simp [OnePoint.infty_notMem_image_coe, hInf]
    | coe x =>
      change (x : DegreePoint) ∈ OnePoint.some '' coordinateFiber F b ↔ _
      rw [OnePoint.coe_injective.mem_set_image]
      rfl
  have hK : IsCompact (coordinateFiber F b) :=
    OnePoint.isOpenEmbedding_coe.toIsEmbedding.isCompact_iff.mpr
      (hi.symm ▸ (isClosed_singleton.preimage F.continuous).isCompact)
  have hdisc : IsDiscrete (coordinateFiber F b) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨c, δ, hc, hδ, hxb, hL, hclose⟩ := coordinate_fiber_estimates F f b hcoord hreg ⟨x, hx⟩
    refine ⟨ball x δ, isOpen_ball, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyF⟩
      have hF : F (y : DegreePoint) = (b : DegreePoint) := hyF
      have hyb := OnePoint.coe_injective ((hcoord y (hclose y hy).1).symm.trans hF)
      have he := (hclose y hy).2
      change ‖f y - b - fderiv ℝ f x (y - x)‖ ≤ c * ‖y - x‖ at he
      rw [hyb, sub_self, zero_sub, norm_neg] at he
      have h := (hL (y - x)).trans he
      have hh : ‖y - x‖ = 0 := by
        by_contra hn
        have hp := mul_pos hc (lt_of_le_of_ne (norm_nonneg (y - x)) (Ne.symm hn))
        nlinarith
      exact mem_singleton_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp hh))
    · rintro rfl
      exact ⟨mem_ball_self hδ, hx⟩
  letI : DiscreteTopology (coordinateFiber F b) := isDiscrete_iff_discreteTopology.mp hdisc
  exact Set.finite_coe_iff.mp
    (Set.finite_univ_iff.mp (isCompact_iff_isCompact_univ.mp hK).finite_of_discrete)

private theorem positive_small_common {J : Type*} [Finite J] (r : J → ℝ)
    (hr : ∀ j, 0 < r j) : ∃ d : ℝ, 0 < d ∧ ∀ j, d < r j := by
  have h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j, d < r j :=
    Filter.eventually_all.mpr fun j =>
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio (r j) from hr j))
  exact (h.and self_mem_nhdsWithin).exists.imp fun _ hx => ⟨hx.2, hx.1⟩

private theorem common_ball_radius {J : Type*} [Finite J] (a : J → DegreeSpace)
    (ha : Function.Injective a) (δ : J → ℝ) (hδ : ∀ j, 0 < δ j) :
    ∃ r : ℝ, 0 < r ∧ (∀ j, r < δ j) ∧ Pairwise (Disjoint on fun j => ball (a j) r) := by
  classical
  have hA : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, r < δ j :=
    Filter.eventually_all.mpr fun j =>
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio (δ j) from hδ j))
  have hB : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j k, j ≠ k → r < dist (a j) (a k) / 2 := by
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    by_cases hjk : j = k
    · exact Filter.Eventually.of_forall fun _ h => (h hjk).elim
    · have hpos : (0 : ℝ) < dist (a j) (a k) / 2 := by positivity [dist_pos.mpr (ha.ne hjk)]
      have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, r < dist (a j) (a k) / 2 :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show (0 : ℝ) ∈ Iio _ from hpos))
      exact hh.mono fun _ h _ => h
  obtain ⟨r, hrA, hrB, hr⟩ := (hA.and (hB.and self_mem_nhdsWithin)).exists
  refine ⟨r, hr, hrA, fun j k hjk => Metric.ball_disjoint_ball ?_⟩
  linarith [hrB j k hjk]

private theorem cap_inside {J : Type*} (F : C(DegreePoint, DegreePoint))
    (b : DegreeSpace) (a : J → DegreeSpace) (r : ℝ)
    (hF : F ⁻¹' {(b : DegreePoint)} ⊆ ⋃ j, OnePoint.some '' ball (a j) r) :
    ∃ ε : ℝ, 0 < ε ∧
      F ⁻¹' (OnePoint.some '' ball b ε) ⊆ ⋃ j, OnePoint.some '' ball (a j) r := by
  let O : Set DegreePoint := ⋃ j, OnePoint.some '' ball (a j) r
  have hO : IsOpen O :=
    isOpen_iUnion fun j => OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hCl : IsClosed (F '' Oᶜ) := F.continuous.isClosedMap _ hO.isClosed_compl
  have hb : (b : DegreePoint) ∉ F '' Oᶜ := fun ⟨x, hx, he⟩ => hx (hF he)
  have hn : OnePoint.some ⁻¹' (F '' Oᶜ)ᶜ ∈ 𝓝 b :=
    OnePoint.continuous_coe.continuousAt (hCl.isOpen_compl.mem_nhds hb)
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε, hε, ?_⟩
  rintro x ⟨y, hy, he⟩
  by_contra hx
  exact (hBall hy) ⟨x, hx, he.symm⟩
private theorem degreeSpace_nontrivial : Nontrivial DegreeSpace := by
  by_contra! h
  letI := h
  have h0 : Module.finrank ℝ DegreeSpace = 0 := Module.finrank_zero_of_subsingleton
  have h3 := degreeSpace_finrank
  omega

private theorem injective_of_det_ne {L : DegreeSpace →ₗ[ℝ] DegreeSpace} (hL : L.det ≠ 0) :
    Function.Injective L :=
  LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hL))

private noncomputable def compactLinear (L : DegreeSpace →ₗ[ℝ] DegreeSpace) (hL : L.det ≠ 0) :
    C(DegreePoint, DegreePoint) :=
  (((LinearEquiv.ofInjectiveEndo L (injective_of_det_ne hL)).toContinuousLinearEquiv.toHomeomorph).onePointCongr :
    C(DegreePoint, DegreePoint))

private theorem compactLinear_coe (L : DegreeSpace →ₗ[ℝ] DegreeSpace) (hL : L.det ≠ 0) (x : DegreeSpace) :
    compactLinear L hL (x : DegreePoint) = (L x : DegreePoint) := rfl

private theorem compactLinear_homotopic (L : I → DegreeSpace →ₗ[ℝ] DegreeSpace)
    (hL : ∀ t, (L t).det ≠ 0) (hC : Continuous (fun z : I × DegreeSpace => L z.1 z.2)) :
    (compactLinear (L 0) (hL 0)).Homotopic (compactLinear (L 1) (hL 1)) := by
  letI := degreeSpace_nontrivial
  let K : Set (I × DegreeSpace) := Set.univ ×ˢ sphere (0 : DegreeSpace) 1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  have hn : K.Nonempty := Set.univ_nonempty.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨p, hp, hMin⟩ := hK.exists_isMinOn hn hC.norm.continuousOn
  let c := ‖L p.1 p.2‖
  have hc : 0 < c := norm_pos_iff.mpr
    (fun hz => (ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩)
      (injective_of_det_ne (hL p.1) (by simpa using hz)))
  have hbound (t : I) (x : DegreeSpace) : c * ‖x‖ ≤ ‖L t x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    let y := ‖x‖⁻¹ • x
    have hx' := norm_pos_iff.mpr hx
    have hy : ‖y‖ = 1 := by
      rw [show y = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'),
        inv_mul_cancel₀ hx'.ne']
    have hh : c ≤ ‖L t y‖ :=
      hMin (show (t, y) ∈ K from ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.mpr hy⟩)
    rw [show L t y = ‖x‖⁻¹ • L t x from map_smul _ _ _, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx'), le_inv_mul_iff₀ hx', mul_comm] at hh
    exact hh
  let H (z : I × DegreePoint) := z.2.elim ∞ (fun x => (L z.1 x : DegreePoint))
  have hH : Continuous H := by
    apply continuous_compact_family (fun z : I × DegreeSpace => (L z.1 z.2 : DegreePoint))
      (OnePoint.continuous_coe.comp hC)
    intro R
    refine ⟨R / c, fun t x hx => Or.inl ⟨_, ?_, rfl⟩⟩
    exact ((div_lt_iff₀ hc).mp hx).trans_le (by simpa [mul_comm] using hbound t x)
  refine ⟨⟨⟨H, hH⟩, ?_, ?_⟩⟩ <;> intro x <;> induction x using OnePoint.rec <;> rfl

private noncomputable def degreeBasis : Module.Basis (Fin 3) ℝ DegreeSpace :=
  Module.finBasisOfFinrankEq ℝ DegreeSpace degreeSpace_finrank

private noncomputable def degreeMatrixLinear (M : Matrix (Fin 3) (Fin 3) ℝ) :
    DegreeSpace →ₗ[ℝ] DegreeSpace := Matrix.toLin degreeBasis degreeBasis M

private theorem degreeMatrixLinear_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (degreeMatrixLinear M).det = M.det := by
  rw [← LinearMap.det_toMatrix degreeBasis]
  change (LinearMap.toMatrix degreeBasis degreeBasis
    (Matrix.toLin degreeBasis degreeBasis M)).det = M.det
  rw [LinearMap.toMatrix_toLin]

private noncomputable def compactMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) :
    C(DegreePoint, DegreePoint) :=
  compactLinear (degreeMatrixLinear M) (degreeMatrixLinear_det M ▸ hM)

private theorem compactMatrix_homotopic
    (M : I → Matrix (Fin 3) (Fin 3) ℝ) (hM : ∀ t, (M t).det ≠ 0)
    (hC : ∀ i j, Continuous (fun t => M t i j)) :
    (compactMatrix (M 0) (hM 0)).Homotopic (compactMatrix (M 1) (hM 1)) := by
  refine compactLinear_homotopic (fun t => degreeMatrixLinear (M t))
    (fun t => degreeMatrixLinear_det (M t) ▸ hM t) ?_
  apply degreeBasis.equivFun.toContinuousLinearEquiv.toHomeomorph.isEmbedding.continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun z : I × DegreeSpace => degreeBasis.repr (degreeMatrixLinear (M z.1) z.2) i)
  simp only [degreeMatrixLinear, Matrix.repr_toLin, Matrix.mulVec, dotProduct]
  exact continuous_finset_sum _ (fun j _ =>
    ((hC i j).comp continuous_fst).mul
      ((continuous_apply j).comp (degreeBasis.equivFun.toContinuousLinearEquiv.continuous.comp
        continuous_snd)))

private theorem compactMatrix_one (h : (1 : Matrix (Fin 3) (Fin 3) ℝ).det ≠ 0) :
    compactMatrix 1 h = ContinuousMap.id DegreePoint := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => simp [compactMatrix, compactLinear_coe, degreeMatrixLinear, Matrix.toLin_one]

private theorem compactMatrix_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (hAB : (A * B).det ≠ 0) :
    compactMatrix (A * B) hAB = (compactMatrix A hA).comp (compactMatrix B hB) := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [compactMatrix, compactLinear_coe, ContinuousMap.comp_apply, degreeMatrixLinear]
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul degreeBasis]

private theorem compactMatrix_congr {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A = B)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    compactMatrix A hA = compactMatrix B hB := by subst B; rfl
private noncomputable def compactNeg : C(DegreePoint, DegreePoint) :=
  compactMatrix (-1) (by rw [Matrix.det_neg, Matrix.det_one]; norm_num)

private theorem compactNeg_coe (x : DegreeSpace) :
    compactNeg (x : DegreePoint) = ((-x : DegreeSpace) : DegreePoint) := by
  simp [compactNeg, compactMatrix, compactLinear_coe, degreeMatrixLinear, Matrix.toLin_one]

private theorem compactNeg_infty : compactNeg ∞ = ∞ := rfl

private theorem compactNeg_sq : compactNeg.comp compactNeg = ContinuousMap.id DegreePoint := by
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x => simp only [ContinuousMap.comp_apply, compactNeg_coe, neg_neg, ContinuousMap.id_apply]

private noncomputable def axisRotation (a : ℝ) (i : Fin 3) (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let c := cos θ
  let s := sin θ
  if i = 0 then !![a, 0, 0; 0, c, -s; 0, s, c]
  else if i = 1 then !![c, 0, -s; 0, a, 0; s, 0, c]
  else !![c, -s, 0; s, c, 0; 0, 0, a]

private theorem axisRotation_det (a : ℝ) (i : Fin 3) (θ : ℝ) :
    (axisRotation a i θ).det = a := by
  fin_cases i <;>
    norm_num [axisRotation, Matrix.det_fin_three, Matrix.cons_val_two] <;>
    nlinarith [congrArg (a * ·) (sin_sq_add_cos_sq θ)]

private theorem axisRotation_zero (a : ℝ) (i : Fin 3) :
    axisRotation a i 0 = Matrix.diagonal (fun j => if j = i then a else 1) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [axisRotation, Matrix.diagonal_apply, Matrix.cons_val_two]

private theorem axisRotation_pi (a : ℝ) (i : Fin 3) :
    axisRotation a i π = Matrix.diagonal (fun j => if j = i then a else -1) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [axisRotation, Matrix.diagonal_apply, Matrix.cons_val_two]

set_option maxHeartbeats 1200000 in
private theorem axisRotation_homotopic (a : ℝ) (ha : a ≠ 0) (i : Fin 3)
    (h₀ : (Matrix.diagonal (fun j => if j = i then a else 1)).det ≠ 0)
    (h₁ : (Matrix.diagonal (fun j => if j = i then a else -1)).det ≠ 0) :
    (compactMatrix _ h₀).Homotopic (compactMatrix _ h₁) := by
  have h := compactMatrix_homotopic (fun t => axisRotation a i (π * (t : ℝ)))
    (fun t => by rw [axisRotation_det]; exact ha) (by
      intro j k
      have hθ : Continuous (fun t : I => π * (t : ℝ)) :=
        continuous_const.mul continuous_subtype_val
      have hc := Real.continuous_cos.comp hθ
      have hs := Real.continuous_sin.comp hθ
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [axisRotation, Matrix.cons_val_two]
        <;> first | exact continuous_const | exact hc | exact hs | exact hs.neg)
  have h0 : π * ((0 : I) : ℝ) = 0 := by simp
  have h1 : π * ((1 : I) : ℝ) = π := by simp
  have e0 := (show axisRotation a i (π * ((0 : I) : ℝ)) = _ from h0.symm ▸ axisRotation_zero a i)
  have e1 := (show axisRotation a i (π * ((1 : I) : ℝ)) = _ from h1.symm ▸ axisRotation_pi a i)
  convert h using 1 <;> apply compactMatrix_congr <;> first | exact e0.symm | exact e1.symm

private theorem compactMatrix_signedDiagonal (d : Fin 3 → ℝ)
    (hd : ∀ i, d i = 1 ∨ d i = -1) (h : (Matrix.diagonal d).det ≠ 0) :
    (compactMatrix _ h).Homotopic (ContinuousMap.id DegreePoint) ∨
      (compactMatrix _ h).Homotopic compactNeg := by
  have hPlus (i : Fin 3) (hdi : d = fun j => if j = i then 1 else -1) :
      (compactMatrix _ h).Homotopic (ContinuousMap.id DegreePoint) := by
    subst d
    have hh := axisRotation_homotopic 1 one_ne_zero i
      (by simp [Matrix.det_diagonal]) h
    have he : (Matrix.diagonal (fun j : Fin 3 => if j = i then (1 : ℝ) else 1)) = 1 := by simp
    exact hh.symm.trans (by
      rw [compactMatrix_congr he _ (by simp), compactMatrix_one])
  have hMinus (i : Fin 3) (hdi : d = fun j => if j = i then -1 else 1) :
      (compactMatrix _ h).Homotopic compactNeg := by
    subst d
    have hh := axisRotation_homotopic (-1) (by norm_num) i h
      (by simp [Matrix.det_diagonal])
    have he : (Matrix.diagonal (fun j : Fin 3 => if j = i then (-1 : ℝ) else -1)) = -1 := by
      ext j k
      simp [Matrix.diagonal_apply, Matrix.one_apply, apply_ite]
    exact hh.trans (by
      unfold compactNeg
      rw [compactMatrix_congr he _ (by rw [Matrix.det_neg, Matrix.det_one]; norm_num)])
  rcases hd 0 with h0 | h0 <;> rcases hd 1 with h1 | h1 <;> rcases hd 2 with h2 | h2
  · left
    have he : d = 1 := by funext i; fin_cases i <;> assumption
    subst d
    have he' : Matrix.diagonal (1 : Fin 3 → ℝ) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [compactMatrix_congr he' _ (by simp), compactMatrix_one]
  · exact Or.inr (hMinus 2 (by funext i; fin_cases i <;> simpa))
  · exact Or.inr (hMinus 1 (by funext i; fin_cases i <;> simpa))
  · exact Or.inl (hPlus 0 (by funext i; fin_cases i <;> simpa))
  · exact Or.inr (hMinus 0 (by funext i; fin_cases i <;> simpa))
  · exact Or.inl (hPlus 1 (by funext i; fin_cases i <;> simpa))
  · exact Or.inl (hPlus 2 (by funext i; fin_cases i <;> simpa))
  · right
    have he : d = -1 := by funext i; fin_cases i <;> assumption
    subst d
    have he' : Matrix.diagonal (-1 : Fin 3 → ℝ) = -1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, apply_ite]
    unfold compactNeg
    rw [compactMatrix_congr he' _ (by rw [Matrix.det_neg, Matrix.det_one]; norm_num)]

private theorem compactMatrix_diagonal (d : Fin 3 → ℝ) (hd : (Matrix.diagonal d).det ≠ 0) :
    (compactMatrix _ hd).Homotopic (ContinuousMap.id DegreePoint) ∨
      (compactMatrix _ hd).Homotopic compactNeg := by
  let sign (i : Fin 3) : ℝ := if d i < 0 then -1 else 1
  let path (t : I) (i : Fin 3) := (1 - (t : ℝ)) * d i + (t : ℝ) * sign i
  have hprod : (∏ i, d i) ≠ 0 := by simpa only [Matrix.det_diagonal] using hd
  have hd' (i : Fin 3) : d i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ _)
  have hp (t : I) : (Matrix.diagonal (path t)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases ht : (t : ℝ) = 1
    · by_cases hi : d i < 0 <;> simp [path, ht, sign, hi]
    have ht' := sub_pos.mpr (lt_of_le_of_ne t.property.2 ht)
    by_cases hi : d i < 0
    · have h := mul_neg_of_pos_of_neg ht' hi
      change (1 - (t : ℝ)) * d i + (t : ℝ) * sign i ≠ 0
      simp only [sign, hi, if_true, mul_neg, mul_one]
      linarith [t.property.1]
    · have h := mul_pos ht' (lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (hd' i)))
      change (1 - (t : ℝ)) * d i + (t : ℝ) * sign i ≠ 0
      simp only [sign, hi, if_false, mul_one]
      linarith [t.property.1]
  have H := compactMatrix_homotopic (fun t => Matrix.diagonal (path t)) hp (by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, path]
      exact ((continuous_const.sub continuous_subtype_val).mul_const _).add
        (continuous_subtype_val.mul_const _)
    · simpa [Matrix.diagonal_apply, h] using continuous_const (y := (0 : ℝ)))
  have hp0 : path 0 = d := by funext i; simp [path]
  have hp1 : path 1 = sign := by funext i; simp [path]
  have hs' : (Matrix.diagonal sign).det ≠ 0 := by simpa [hp1] using hp 1
  have e0 := compactMatrix_congr (congrArg Matrix.diagonal hp0) (hp 0) hd
  have e1 := compactMatrix_congr (congrArg Matrix.diagonal hp1) (hp 1) hs'
  rw [e0, e1] at H
  rcases compactMatrix_signedDiagonal sign (fun i => by by_cases h : d i < 0 <;> simp [sign, h]) hs' with h | h
  · exact Or.inl (H.trans h)
  · exact Or.inr (H.trans h)

-- Elementary matrix induction classifies the compactified linear isomorphisms.
private theorem compactMatrix_class (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det ≠ 0) :
    (compactMatrix M hM).Homotopic (ContinuousMap.id DegreePoint) ∨
      (compactMatrix M hM).Homotopic compactNeg := by
  let P (A : Matrix (Fin 3) (Fin 3) ℝ) := ∀ hA : A.det ≠ 0,
    (compactMatrix A hA).Homotopic (ContinuousMap.id DegreePoint) ∨
      (compactMatrix A hA).Homotopic compactNeg
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero P M hM _ _ _ hM
  · exact fun d hd _ => compactMatrix_diagonal d hd
  · intro t ht
    left
    let A (s : I) := Matrix.transvection t.i t.j ((s : ℝ) * t.c)
    have hA (s : I) : (A s).det ≠ 0 := by
      change (Matrix.transvection t.i t.j ((s : ℝ) * t.c)).det ≠ 0
      rw [Matrix.det_transvection_of_ne t.i t.j t.hij]
      exact one_ne_zero
    have H := compactMatrix_homotopic A hA (by
      intro i j
      simp only [A, Matrix.transvection, Matrix.add_apply]
      by_cases hi : t.i = i <;> by_cases hj : t.j = j <;>
        simp only [Matrix.single_apply, hi, hj, and_self, and_true, and_false, true_and, false_and, if_true, if_false, add_zero] <;>
        first | exact continuous_const | exact continuous_const.add (continuous_subtype_val.mul_const _))
    have hzero : A 0 = 1 := by simp [A, Matrix.transvection]
    have hone : A 1 = t.toMatrix := by simp [A, Matrix.TransvectionStruct.toMatrix]
    have e0 := compactMatrix_congr hzero (hA 0) (by simp)
    have e1 := compactMatrix_congr hone (hA 1) ht
    rw [e0, e1, compactMatrix_one] at H
    exact H.symm
  · intro A B hA hB HA HB hAB
    rw [compactMatrix_mul A B hA hB hAB]
    rcases HA hA with H | H <;> rcases HB hB with K | K
    · exact Or.inl (by simpa using H.comp K)
    · exact Or.inr (by simpa using H.comp K)
    · exact Or.inr (by simpa using H.comp K)
    · exact Or.inl (by simpa only [compactNeg_sq] using H.comp K)

private theorem compactLinear_class (L : DegreeSpace →ₗ[ℝ] DegreeSpace) (hL : L.det ≠ 0) :
    (compactLinear L hL).Homotopic (ContinuousMap.id DegreePoint) ∨
      (compactLinear L hL).Homotopic compactNeg := by
  let M := LinearMap.toMatrix degreeBasis degreeBasis L
  have hM : M.det ≠ 0 := by simpa [M, LinearMap.det_toMatrix] using hL
  have he : degreeMatrixLinear M = L := by simp [degreeMatrixLinear, M]
  simpa only [compactMatrix, he] using compactMatrix_class M hM
open scoped Classical in
private noncomputable def localizedFamily (a : DegreeSpace) (r : ℝ)
    (G : I × DegreeSpace → U) (z : I × DegreePoint) : U :=
  z.2.elim 1 (fun x => if x ∈ ball a r then G (z.1, x) else 1)

set_option maxHeartbeats 900000 in
open scoped Classical in
private theorem localizedFamily_continuous (a : DegreeSpace) (r : ℝ) (hr : 0 < r)
    (G : I × DegreeSpace → U) (hG : ContinuousOn G (Set.univ ×ˢ ball a r))
    (hOutside : ∀ t x, x ∈ ball a r → r / 2 ≤ ‖x - a‖ → G (t, x) = 1) :
    Continuous (localizedFamily a r G) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, z⟩
  by_cases hz : z ∈ OnePoint.some '' ball a r
  · obtain ⟨x, hx, rfl⟩ := hz
    let j : I × DegreeSpace → I × DegreePoint := Prod.map id OnePoint.some
    have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    apply (hj.continuousAt_iff (g := localizedFamily a r G) (x := (t, x))).mp
    have hopen : IsOpen (Set.univ ×ˢ ball a r : Set (I × DegreeSpace)) :=
      isOpen_univ.prod isOpen_ball
    have hnhds := hopen.mem_nhds (show (t, x) ∈ (Set.univ ×ˢ ball a r) from ⟨Set.mem_univ _, hx⟩)
    have hg : ContinuousAt G (t, x) := (hG (t, x) ⟨Set.mem_univ _, hx⟩).continuousAt hnhds
    have he : G =ᶠ[𝓝 (t, x)] localizedFamily a r G ∘ j := by
      filter_upwards [hnhds] with ⟨s, y⟩ hy
      change G (s, y) = (if y ∈ ball a r then G (s, y) else 1)
      exact (if_pos hy.2).symm
    exact hg.congr he
  · let K : Set DegreePoint := OnePoint.some '' closedBall a (r / 2)
    have hK : IsClosed K := ((isCompact_closedBall a (r / 2)).image OnePoint.continuous_coe).isClosed
    have hz' : z ∈ Kᶜ := fun he =>
      hz (image_mono (closedBall_subset_ball (by linarith : r / 2 < r)) he)
    have hh : ∀ᶠ w : I × DegreePoint in 𝓝 (t, z), w.2 ∈ Kᶜ :=
      continuous_snd.continuousAt (hK.isOpen_compl.mem_nhds hz')
    apply ContinuousAt.congr (continuousAt_const (y := (1 : U)))
    filter_upwards [hh] with ⟨s, p⟩ hp
    induction p using OnePoint.rec with
    | infty => rfl
    | coe x =>
      symm
      change (if x ∈ ball a r then G (s, x) else 1) = 1
      split_ifs with hx
      · apply hOutside _ _ hx
        by_contra! he
        exact hp ⟨x, by simpa [mem_closedBall, dist_eq_norm] using he.le, rfl⟩
      · rfl

private theorem straight_fiber_bound {f : DegreeSpace → DegreeSpace} {a b x : DegreeSpace}
    (L : DegreeSpace →L[ℝ] DegreeSpace) {c : ℝ} (hc : 0 < c)
    (hL : ∀ z, 2 * c * ‖z‖ ≤ ‖L z‖)
    (hclose : ‖f x - b - L (x - a)‖ ≤ c * ‖x - a‖) (t : I) :
    c * ‖x - a‖ ≤ ‖(1 - (t : ℝ)) • (f x - b) + (t : ℝ) • L (x - a)‖ := by
  let ℓ := L (x - a)
  let e := f x - b - ℓ
  have hE : ‖(1 - (t : ℝ)) • e‖ ≤ c * ‖x - a‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg e) (by linarith [t.property.1])).trans hclose
  have he : (1 - (t : ℝ)) • (f x - b) + (t : ℝ) • ℓ = ℓ + (1 - (t : ℝ)) • e := by
    dsimp [e]
    module
  have htri := norm_sub_le (ℓ + (1 - (t : ℝ)) • e) ((1 - (t : ℝ)) • e)
  rw [add_sub_cancel_right] at htri
  rw [he]
  linarith [hL (x - a)]

private theorem homotopic_mul {X : Type*} [TopologicalSpace X]
    {F G F' G' : C(X, U)} (hF : F.Homotopic F') (hG : G.Homotopic G') :
    (F * G).Homotopic (F' * G') := by
  obtain ⟨H⟩ := hF
  obtain ⟨K⟩ := hG
  exact ⟨⟨H.toContinuousMap * K.toContinuousMap,
    fun x => by simp [H.map_zero_left x, K.map_zero_left x],
    fun x => by simp [H.map_one_left x, K.map_one_left x]⟩⟩

private theorem homotopic_power_list_prod {J : Type*} {X : Type*} [TopologicalSpace X]
    (s : List J) (F : J → C(X, U)) (q : C(X, U))
    (hF : ∀ j ∈ s, ∃ n : ℤ, (F j).Homotopic (q ^ n)) :
    ∃ n : ℤ, (s.map F).prod.Homotopic (q ^ n) := by
  induction s with
  | nil => exact ⟨0, by simp [ContinuousMap.Homotopic.refl]⟩
  | cons a s ih =>
    obtain ⟨m, hm⟩ := hF a (by simp)
    obtain ⟨n, hn⟩ := ih (fun b hb => hF b (List.mem_cons_of_mem _ hb))
    refine ⟨m + n, ?_⟩
    simpa only [List.map_cons, List.prod_cons, zpow_add] using homotopic_mul hm hn

private theorem list_prod_only {J M : Type*} [Monoid M] (s : List J) (F : J → M) (a : J)
    (hs : s.Nodup) (ha : a ∈ s) (hF : ∀ j ∈ s, j ≠ a → F j = 1) :
    (s.map F).prod = F a := by
  classical
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    have hs' := List.nodup_cons.mp hs
    by_cases h : b = a
    · subst b
      have h1 : (s.map F).prod = 1 := List.prod_eq_one (by
        rintro _ hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
        exact hF j (List.mem_cons_of_mem _ hj) (fun he => hs'.1 (he ▸ hj)))
      simp [h1]
    · have has : a ∈ s := (List.mem_cons.mp ha).resolve_left (Ne.symm h)
      simp only [List.map_cons, List.prod_cons, hF b (by simp) h, one_mul]
      exact ih hs'.2 has (fun j hj => hF j (List.mem_cons_of_mem _ hj))

-- Collapse the complement of a small target ball and linearize on the disjoint source balls.
set_option maxHeartbeats 1500000 in
private theorem degree_glue (F : C(DegreePoint, DegreePoint)) (f : DegreeSpace → DegreeSpace)
    (b : DegreeSpace) (hInf : F ∞ ≠ (b : DegreePoint))
    (hcoord : ∀ x : DegreeSpace, F (x : DegreePoint) ≠ ∞ → F (x : DegreePoint) = (f x : DegreePoint))
    (hcont : ContinuousOn f {x : DegreeSpace | F (x : DegreePoint) ≠ ∞})
    (hreg : ∀ x ∈ coordinateFiber F b, DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).det ≠ 0)
    (hlinear : ∀ (L : DegreeSpace →ₗ[ℝ] DegreeSpace) (hL : L.det ≠ 0), ∃ n : ℤ,
      (degreeSphereMap.comp (compactLinear L hL)).Homotopic (degreeSphereMap ^ n)) :
    ∃ n : ℤ, (degreeSphereMap.comp F).Homotopic (degreeSphereMap ^ n) := by
  classical
  let J := ↥(coordinateFiber F b)
  letI : Fintype J := (coordinateFiber_finite F f b hInf hcoord hreg).fintype
  let a : J → DegreeSpace := Subtype.val
  let L (j : J) := fderiv ℝ f (a j)
  have hL (j : J) : (L j).det ≠ 0 := (hreg (a j) j.property).2
  choose c δ hc hδ _ hbound hclose using coordinate_fiber_estimates F f b hcoord hreg
  obtain ⟨r, hr, hrδ, hdisj⟩ := common_ball_radius a Subtype.val_injective δ hδ
  have hF : F ⁻¹' {(b : DegreePoint)} ⊆ ⋃ j : J, OnePoint.some '' ball (a j) (r / 2) := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact (hInf hp).elim
    | coe x =>
      let j : J := ⟨x, hp⟩
      exact Set.mem_iUnion.mpr ⟨j, x, mem_ball_self (by positivity), rfl⟩
  obtain ⟨ε₀, hε₀, hcap⟩ := cap_inside F b a (r / 2) hF
  obtain ⟨ε₁, hε₁, hεB⟩ := positive_small_common (fun j : J => c j * (r / 2))
    (fun j => mul_pos (hc j) (by positivity))
  let ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεbd (j : J) : ε ≤ c j * (r / 2) := (min_le_right _ _).trans (hεB j).le
  let S : C(DegreePoint, DegreePoint) := shrinkingMap ε hε
  let T (z : DegreeSpace) : C(DegreePoint, DegreePoint) := translationMap (-z)
  let e := degreeSphereMap
  let G := e.comp (S.comp ((T b).comp F))
  have hTrans (z x : DegreeSpace) : T z (x : DegreePoint) = ((x - z : DegreeSpace) : DegreePoint) := by
    simp [T, translationMap, translationFamily, sub_eq_add_neg]
  have hG (x : DegreeSpace) (hx : F (x : DegreePoint) ≠ ∞) :
      G (x : DegreePoint) = e (S ((f x - b : DegreeSpace) : DegreePoint)) := by
    simp only [G, ContinuousMap.comp_apply, hcoord x hx, hTrans]
  have hGoutside (p : DegreePoint) (hp : p ∉ ⋃ j : J, OnePoint.some '' ball (a j) (r / 2)) :
      G p = 1 := by
    change e (S (T b (F p))) = 1
    induction he : F p using OnePoint.rec with
    | infty => exact degreeSphere_infty
    | coe x =>
      rw [hTrans, shrinkingMap_outside ε hε]
      · exact degreeSphere_infty
      · by_contra! hlt
        exact hp (hcap ⟨x, mem_ball.mpr (by simpa [dist_eq_norm] using hlt.trans_le hεle), he.symm⟩)
  let W (j : J) (z : I × DegreeSpace) :=
    (1 - (z.1 : ℝ)) • (f z.2 - b) + (z.1 : ℝ) • L j (z.2 - a j)
  let A (j : J) (z : I × DegreeSpace) : U := e (S (W j z : DegreePoint))
  have hclose' (j : J) (x : DegreeSpace) (hx : x ∈ ball (a j) r) :
      F (x : DegreePoint) ≠ ∞ ∧
        ‖f x - b - L j (x - a j)‖ ≤ c j * ‖x - a j‖ :=
    hclose j x (ball_subset_ball (hrδ j).le hx)
  have hA (j : J) : ContinuousOn (A j) (Set.univ ×ˢ ball (a j) r) := by
    have h₁ : Continuous (fun z : I × DegreeSpace => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hf' : ContinuousOn (fun z : I × DegreeSpace => f z.2) (Set.univ ×ˢ ball (a j) r) :=
      hcont.comp continuous_snd.continuousOn (fun z hz => (hclose' j z.2 hz.2).1)
    have h₂ : Continuous (fun z : I × DegreeSpace => L j (z.2 - a j)) :=
      (L j).continuous.comp (continuous_snd.sub continuous_const)
    exact (e.continuous.comp (S.continuous.comp OnePoint.continuous_coe)).comp_continuousOn
      (((continuous_const.sub h₁).continuousOn.smul (hf'.sub continuousOn_const)).add
        (h₁.smul h₂).continuousOn)
  have hAout (j : J) (t : I) (x : DegreeSpace) (hx : x ∈ ball (a j) r)
      (hx' : r / 2 ≤ ‖x - a j‖) : A j (t, x) = 1 := by
    have hh := straight_fiber_bound (L j) (hc j) (hbound j) (hclose' j x hx).2 t
    have he : ε ≤ ‖W j (t, x)‖ :=
      (hεbd j).trans ((mul_le_mul_of_nonneg_left hx' (hc j).le).trans hh)
    change e (S (W j (t, x) : DegreePoint)) = 1
    rw [show S (W j (t, x) : DegreePoint) = ∞ from shrinkingMap_outside ε hε he]
    exact degreeSphere_infty
  let H (j : J) : C(I × DegreePoint, U) :=
    ⟨localizedFamily (a j) r (A j), localizedFamily_continuous _ _ hr _ (hA j) (hAout j)⟩
  let B (j : J) : C(DegreePoint, U) :=
    ⟨fun x => H j (0, x), (H j).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let M (j : J) := compactLinear (L j).toLinearMap (hL j)
  let N (j : J) := e.comp (S.comp ((M j).comp (T (a j))))
  have hB (j : J) : (B j).Homotopic (N j) := by
    refine ⟨⟨H j, fun _ => rfl, fun p => ?_⟩⟩
    induction p using OnePoint.rec with
    | infty => rfl
    | coe x =>
      change (if x ∈ ball (a j) r then A j (1, x) else 1) = e (S (M j (T (a j) (x : DegreePoint))))
      rw [hTrans, show M j (↑(x - a j) : DegreePoint) = (↑(L j (x - a j)) : DegreePoint) from rfl]
      split_ifs with hx
      · simp [A, W]
      · have hx' : r ≤ ‖x - a j‖ := by simpa [mem_ball, dist_eq_norm] using hx
        have hq := hbound j (x - a j)
        have hε' : ε ≤ ‖L j (x - a j)‖ := by
          nlinarith [hεbd j, mul_le_mul_of_nonneg_left hx' (hc j).le, mul_nonneg (hc j).le (norm_nonneg (x - a j))]
        rw [show S (↑(L j (x - a j)) : DegreePoint) = ∞ from shrinkingMap_outside ε hε hε']
        exact degreeSphere_infty.symm
  have hInitial (j : J) (x : DegreeSpace) (hx : x ∈ ball (a j) r) :
      B j (x : DegreePoint) = G (x : DegreePoint) := by
    change (if x ∈ ball (a j) r then A j (0, x) else 1) = G (x : DegreePoint)
    rw [if_pos hx, hG x (hclose' j x hx).1]
    simp [A, W]
  let s : List J := Finset.univ.toList
  have hprod : (s.map B).prod = G := by
    apply ContinuousMap.ext
    intro p
    have he : (s.map B).prod p = (s.map (fun j => B j p)).prod := by
      let ev : C(DegreePoint, U) →* U :=
        (Pi.evalMonoidHom _ p).comp ContinuousMap.coeFnMonoidHom
      change ev (s.map B).prod = (s.map (fun j => ev (B j))).prod
      rw [map_list_prod, List.map_map]
      rfl
    rw [he]
    induction p using OnePoint.rec with
    | infty =>
      rw [hGoutside ∞ (by simp [OnePoint.infty_notMem_image_coe])]
      exact List.prod_eq_one (by
        intro _ hj
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
        rfl)
    | coe x =>
      by_cases hx : ∃ j : J, x ∈ ball (a j) r
      · obtain ⟨i, hi⟩ := hx
        rw [list_prod_only s (fun j => B j (x : DegreePoint)) i
            (Finset.nodup_toList _) (by simp [s]) ?_, hInitial i x hi]
        intro j _ hj
        have hnot : x ∉ ball (a j) r := fun hh =>
          Set.disjoint_left.mp (hdisj hj) hh hi
        change (if x ∈ ball (a j) r then A j (0, x) else 1) = 1
        exact if_neg hnot
      · rw [hGoutside (x : DegreePoint) ?_]
        · apply List.prod_eq_one
          intro _ hj
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
          change (if x ∈ ball (a j) r then A j (0, x) else 1) = 1
          exact if_neg (fun hh => hx ⟨j, hh⟩)
        · rintro hh
          obtain ⟨j, y, hy, he'⟩ := Set.mem_iUnion.mp hh
          exact hx ⟨j, (OnePoint.coe_injective he') ▸ ball_subset_ball (by linarith) hy⟩
  have hLS (j : J) : (N j).Homotopic (e.comp (M j)) := by
    have hs := (ContinuousMap.Homotopic.refl e).comp (shrinkingMap_homotopic ε hε).symm
    have ht := (ContinuousMap.Homotopic.refl (M j)).comp (translationMap_homotopic (-a j)).symm
    simpa only [N, S, T, ContinuousMap.comp_assoc, ContinuousMap.comp_id] using hs.comp ht
  obtain ⟨n, hn⟩ := homotopic_power_list_prod s B e (fun j _ => by
    obtain ⟨k, hk⟩ := hlinear (L j).toLinearMap (hL j)
    exact ⟨k, (hB j).trans ((hLS j).trans hk)⟩)
  rw [hprod] at hn
  have H₀ := (ContinuousMap.Homotopic.refl e).comp
    ((shrinkingMap_homotopic ε hε).comp ((translationMap_homotopic (-b)).comp
      (ContinuousMap.Homotopic.refl F)))
  exact ⟨n, (by simpa only [G, S, T, ContinuousMap.id_comp] using H₀.trans hn)⟩
private theorem degreeSphereMap_comp_neg :
    degreeSphereMap.comp compactNeg = degreeSphereMap ^ (-1 : ℤ) := by
  apply ContinuousMap.ext
  intro p
  simp only [zpow_neg_one, ContinuousMap.comp_apply, ContinuousMap.inv_apply]
  induction p using OnePoint.rec with
  | infty =>
    rw [compactNeg_infty]
    change (1 : U) = (1 : U)⁻¹
    simp
  | coe x =>
    rw [compactNeg_coe]
    apply Subtype.ext
    change (stereoInvFun (norm_one (α := Q)) (-x) : Q) =
      (stereoInvFun (norm_one (α := Q)) x : Q)⁻¹
    rw [inv_eq_star]
    have hr : (x : Q).re = 0 := by
      have h : ⟪(1 : Q), (x : Q)⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
      rw [real_inner_comm, Quaternion.inner_def] at h
      simpa using h
    have hs := Quaternion.star_eq_neg.mpr hr
    simp [stereoInvFun_apply, hs, star_smul, star_add, Submodule.coe_neg]

private theorem degree_linear_powers (L : DegreeSpace →ₗ[ℝ] DegreeSpace) (hL : L.det ≠ 0) :
    ∃ n : ℤ, (degreeSphereMap.comp (compactLinear L hL)).Homotopic (degreeSphereMap ^ n) := by
  rcases compactLinear_class L hL with h | h
  · exact ⟨1, by simpa using (ContinuousMap.Homotopic.refl degreeSphereMap).comp h⟩
  · exact ⟨-1, by simpa only [degreeSphereMap_comp_neg] using
      (ContinuousMap.Homotopic.refl degreeSphereMap).comp h⟩

set_option maxHeartbeats 800000 in
private theorem smooth_degree_crux (g : Q → Q) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hn : ∀ u : U, g u.val ≠ 0) :
    ∃ n : ℤ, (smoothSphereMap g hg.continuous hn).Homotopic (powerMap n) := by
  let P := smoothSphereMap g hg.continuous hn
  let F := degreeSphereInv.comp (P.comp degreeSphereMap)
  let f := degreeCoordinate P
  have hApply (p : DegreePoint) : degreeSphere (F p) = P (degreeSphere p) :=
    degreeSphere.apply_symm_apply _
  have hchart (x : DegreeSpace) : F (x : DegreePoint) ≠ ∞ ↔ P (degreeSphere x) ≠ 1 := by
    rw [← degreeSphere_infty, ← hApply x]
    exact degreeSphere.injective.ne_iff.symm
  have hd (x : DegreeSpace) (hx : P (degreeSphere x) ≠ 1) : DifferentiableAt ℝ f x :=
    degreeCoordinate_diff g hg hn P (fun _ => rfl) hx
  obtain ⟨b, hb, hreg⟩ := exists_degree_regular P hd
  have hInf : F ∞ ≠ (b : DegreePoint) := by
    intro h
    apply hb
    simpa only [hApply, degreeSphere_infty] using congrArg degreeSphere h
  have hcoord (x : DegreeSpace) (hx : F (x : DegreePoint) ≠ ∞) :
      F (x : DegreePoint) = (f x : DegreePoint) :=
    degreeSphere_symm_coe ((hchart x).mp hx)
  have hcont : ContinuousOn f {x : DegreeSpace | F (x : DegreePoint) ≠ ∞} :=
    degreeChart.continuousOn.comp
      (P.continuous.comp (degreeSphere.continuous.comp OnePoint.continuous_coe)).continuousOn
      (fun x hx => by simpa [degreeChart_source] using (hchart x).mp hx)
  have hreg' (x : DegreeSpace) (hx : x ∈ coordinateFiber F b) :
      DifferentiableAt ℝ f x ∧ (fderiv ℝ f x).det ≠ 0 := by
    have he : F (x : DegreePoint) = (b : DegreePoint) := hx
    have H : P (degreeSphere x) = degreeSphere b := (hApply x).symm.trans (congrArg degreeSphere he)
    exact ⟨hd x ((hchart x).mp (by rw [he]; exact OnePoint.coe_ne_infty b)), hreg x H⟩
  obtain ⟨n, H⟩ := degree_glue F f b hInf hcoord hcont hreg' degree_linear_powers
  refine ⟨n, ?_⟩
  have h0 : (degreeSphereMap.comp F).comp degreeSphereInv = P := by
    apply ContinuousMap.ext
    intro x
    change degreeSphere (degreeSphere.symm (P (degreeSphere (degreeSphere.symm x)))) = P x
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  have h1 : (degreeSphereMap ^ n).comp degreeSphereInv = powerMap n := by
    apply ContinuousMap.ext
    intro x
    simp only [ContinuousMap.comp_apply, ContinuousMap.zpow_apply]
    change degreeSphere (degreeSphere.symm x) ^ n = x ^ n
    rw [Homeomorph.apply_symm_apply]
  simpa only [h0, h1] using H.comp (ContinuousMap.Homotopic.refl degreeSphereInv)

end SphereDegree

private theorem degree_crux (f : C(U, U)) : ∃ n : ℤ, f.Homotopic (powerMap n) := by
  obtain ⟨g, hg, hn, h⟩ := homotopic_smooth f
  obtain ⟨n, h'⟩ := smooth_degree_crux g hg hn
  exact ⟨n, h.trans h'⟩


private noncomputable def windingPath (n : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * π * n * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp [Circle.exp_two_pi_mul_int]

private noncomputable def windingClass (n : ℤ) : FundamentalGroup Circle 1 :=
  FundamentalGroup.fromPath ⟦windingPath n⟧

private theorem windingClass_zero : windingClass 0 = 1 := by
  rw [FundamentalGroup.one_def]
  change Path.Homotopic.Quotient.mk (windingPath 0) = Path.Homotopic.Quotient.mk (Path.refl 1)
  congr 1
  apply DFunLike.ext
  intro t
  simp [windingPath]

private theorem windingClass_add (a b : ℤ) : windingClass (a + b) = windingClass a * windingClass b := by
  rw [FundamentalGroup.mul_def]
  change Path.Homotopic.Quotient.mk (windingPath (a + b)) =
    Path.Homotopic.Quotient.mk ((windingPath b).trans (windingPath a))
  apply Path.Homotopic.Quotient.eq.mpr
  apply Path.Homotopic.symm
  let p := windingPath b
  let q := windingPath a
  have hp : Continuous (fun s : I => Path.delayReflRight s p) :=
    Path.continuous_delayReflRight.comp (continuous_id.prodMk continuous_const)
  have hq : Continuous (fun s : I => Path.delayReflLeft s q) :=
    Path.continuous_delayReflLeft.comp (continuous_id.prodMk continuous_const)
  refine ⟨⟨⟨⟨fun x =>
      Path.delayReflRight x.1 p x.2 * Path.delayReflLeft x.1 q x.2,
      ((Path.continuous_uncurry_iff.mpr hp).mul (Path.continuous_uncurry_iff.mpr hq))⟩,
      fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · change Path.delayReflRight 0 p t * Path.delayReflLeft 0 q t = (p.trans q) t
    rw [Path.delayReflRight_zero, Path.delayReflLeft_zero]
    simp only [Path.trans_apply, Path.refl_apply]
    split_ifs <;> simp
  · change Path.delayReflRight 1 p t * Path.delayReflLeft 1 q t = windingPath (a + b) t
    rw [Path.delayReflRight_one, Path.delayReflLeft_one]
    change Circle.exp (2 * π * b * (t : ℝ)) * Circle.exp (2 * π * a * (t : ℝ)) =
      Circle.exp (2 * π * (↑(a + b) : ℝ) * (t : ℝ))
    rw [← Circle.exp_add]
    congr 1
    push_cast
    ring
  · intro s t ht
    change Path.delayReflRight s p t * Path.delayReflLeft s q t = (p.trans q) t
    rcases ht with ht | ht
    · rw [show t = 0 from ht, Path.source, Path.source, Path.source, mul_one]
    · rw [show t = 1 from ht, Path.target, Path.target, Path.target, mul_one]

private theorem windingClass_power (n : ℤ) : windingClass n = windingClass 1 ^ n := by
  let h : Multiplicative ℤ →* FundamentalGroup Circle 1 := {
    toFun := fun k => windingClass (Multiplicative.toAdd k),
    map_one' := windingClass_zero,
    map_mul' := fun a b => windingClass_add (Multiplicative.toAdd a) (Multiplicative.toAdd b) }
  have hh := h.map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  change windingClass (n • (1 : ℤ)) = windingClass 1 ^ n at hh
  simpa using hh

private theorem act_polar_base (θ : ℝ) (p : Sphere) :
    (act (polar θ sphereBase) p).val = rotatedVector (2 * θ) p.val := by
  let u := polar θ sphereBase
  let v : Q := ⟨cos θ, sin θ, 0, 0⟩
  let w : Q := ⟨cos θ, -sin θ, 0, 0⟩
  let a : Q := ⟨-sin θ * p.val 0, cos θ * p.val 0, cos θ * p.val 1 - sin θ * p.val 2,
    cos θ * p.val 2 + sin θ * p.val 1⟩
  have hh := imag_act u p
  rw [inv_eq_star] at hh
  have hu : (u : Q) = v := by
    apply Quaternion.ext <;> simp [u, v, polar, polarQuat, sphereBase]
  have hs : star v = w := by
    apply Quaternion.ext
    · rw [Quaternion.re_star] <;> rfl
    · rw [Quaternion.imI_star] <;> rfl
    · rw [Quaternion.imJ_star] <;> exact neg_zero
    · rw [Quaternion.imK_star] <;> exact neg_zero
  have hProd : v * imag p = a := by
    apply Quaternion.ext
    · rw [Quaternion.re_mul]
      change cos θ * 0 - sin θ * p.val 0 - 0 * p.val 1 - 0 * p.val 2 = _
      ring
    · rw [Quaternion.imI_mul]
      change cos θ * p.val 0 + sin θ * 0 + 0 * p.val 2 - 0 * p.val 1 = _
      ring
    · rw [Quaternion.imJ_mul]
      change cos θ * p.val 1 - sin θ * p.val 2 + 0 * 0 + 0 * p.val 0 = _
      ring
    · rw [Quaternion.imK_mul]
      change cos θ * p.val 2 + sin θ * p.val 1 - 0 * p.val 0 + 0 * 0 = _
      ring
  rw [hu, hs, hProd] at hh
  have hI := congrArg (fun z : Q => z.imI) hh
  have hJ := congrArg (fun z : Q => z.imJ) hh
  have hK := congrArg (fun z : Q => z.imK) hh
  rw [Quaternion.imI_mul] at hI
  rw [Quaternion.imJ_mul] at hJ
  rw [Quaternion.imK_mul] at hK
  dsimp only [imag, a, w] at hI hJ hK
  apply PiLp.ext
  intro j
  fin_cases j
  · change (act u p).val 0 = p.val 0
    linear_combination hI + p.val 0 * sin_sq_add_cos_sq θ
  · change (act u p).val 1 = cos (2 * θ) * p.val 1 - sin (2 * θ) * p.val 2
    rw [cos_two_mul, sin_two_mul]
    linear_combination hJ - p.val 1 * sin_sq_add_cos_sq θ
  · change (act u p).val 2 = sin (2 * θ) * p.val 1 + cos (2 * θ) * p.val 2
    rw [cos_two_mul, sin_two_mul]
    linear_combination hK - p.val 2 * sin_sq_add_cos_sq θ

private noncomputable def circleRotationFamily : C(Circle × Sphere, Sphere) :=
  ⟨fun x => ⟨!₂[x.2.val 0,
    (x.1 : ℂ).re * x.2.val 1 - (x.1 : ℂ).im * x.2.val 2,
    (x.1 : ℂ).im * x.2.val 1 + (x.1 : ℂ).re * x.2.val 2], by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    have hp := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp x.2.property)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hp
    have hz := Circle.normSq_coe x.1
    rw [Complex.normSq_apply] at hz
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change x.2.val 0 ^ 2 + ((x.1 : ℂ).re * x.2.val 1 - (x.1 : ℂ).im * x.2.val 2) ^ 2 +
      ((x.1 : ℂ).im * x.2.val 1 + (x.1 : ℂ).re * x.2.val 2) ^ 2 = 1 ^ 2
    linear_combination hp + (x.2.val 1 ^ 2 + x.2.val 2 ^ 2) * hz⟩, by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro j
    have hv (i : Fin 3) : Continuous (fun x : Circle × Sphere => x.2.val i) :=
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)
    have hz : Continuous (fun x : Circle × Sphere => (x.1 : ℂ)) :=
      continuous_subtype_val.comp continuous_fst
    have hr := Complex.continuous_re.comp hz
    have hi := Complex.continuous_im.comp hz
    fin_cases j
    · exact hv 0
    · exact (hr.mul (hv 1)).sub (hi.mul (hv 2))
    · exact (hi.mul (hv 1)).add (hr.mul (hv 2))⟩

private noncomputable def circleRotation : C(Circle, BasedMaps) :=
  ⟨fun z => ⟨circleRotationFamily.curry z, by
    apply Subtype.ext
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [circleRotationFamily, sphereBase]⟩,
    continuous_induced_rng.2 circleRotationFamily.curry.continuous⟩

private theorem circleRotation_one : circleRotation 1 = identityMap := by
  apply Subtype.ext
  ext p j
  fin_cases j <;> simp [circleRotation, circleRotationFamily, identityMap]

private theorem circleRotation_exp (θ : ℝ) (p : Sphere) :
    (circleRotation (Circle.exp (2 * θ))).val p = act (polar θ sphereBase) p := by
  apply Subtype.ext
  rw [act_polar_base]
  apply PiLp.ext
  intro j
  have hr : (Circle.exp (2 * θ) : ℂ).re = cos (2 * θ) := Complex.exp_ofReal_mul_I_re _
  have hi : (Circle.exp (2 * θ) : ℂ).im = sin (2 * θ) := Complex.exp_ofReal_mul_I_im _
  fin_cases j
  · rfl
  · change (Circle.exp (2 * θ) : ℂ).re * p.val 1 - (Circle.exp (2 * θ) : ℂ).im * p.val 2 = _
    rw [hr, hi]
    rfl
  · change (Circle.exp (2 * θ) : ℂ).im * p.val 1 + (Circle.exp (2 * θ) : ℂ).re * p.val 2 = _
    rw [hr, hi]
    rfl

private theorem loopOf_power (n : ℤ) :
    loopOf (powerMap n) = ((windingPath n).map circleRotation.continuous).cast
      circleRotation_one.symm circleRotation_one.symm := by
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  apply DFunLike.ext
  intro p
  change act (((suspension (t, sphereBase)) ^ n)⁻¹ * (suspension (t, p)) ^ n) p =
    (circleRotation (Circle.exp (2 * π * n * (t : ℝ)))).val p
  change act (((polar (-(π * (t : ℝ))) sphereBase) ^ n)⁻¹ *
    (polar (-(π * (t : ℝ))) p) ^ n) p = _
  rw [← polar_zpow, ← polar_zpow, ← polar_neg, act_mul, polar_act_self]
  rw [show 2 * π * (n : ℝ) * (t : ℝ) = 2 * (-((n : ℝ) * -(π * (t : ℝ)))) by ring,
    circleRotation_exp]

private theorem winding_one_maps : ((windingPath 1).map circleRotation.continuous).cast
    circleRotation_one.symm circleRotation_one.symm = rotationPath := by
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  apply DFunLike.ext
  intro p
  change (circleRotation (Circle.exp (2 * π * (↑(1 : ℤ) : ℝ) * (t : ℝ)))).val p =
    rotationFamily (t, p)
  rw [show 2 * π * (↑(1 : ℤ) : ℝ) * (t : ℝ) = 2 * (π * (t : ℝ)) by push_cast; ring,
    circleRotation_exp]
  exact Subtype.ext (by rw [act_polar_base]; simp [rotationFamily, mul_assoc])

private theorem loopOf_power_class (n : ℤ) :
    FundamentalGroup.fromPath ⟦loopOf (powerMap n)⟧ = rotationClass ^ n := by
  let h := FundamentalGroup.mapOfEq circleRotation circleRotation_one
  have hh (k) : h (windingClass k) = FundamentalGroup.fromPath ⟦loopOf (powerMap k)⟧ := by
    rw [FundamentalGroup.mapOfEq_apply, loopOf_power]
    rfl
  rw [← hh, windingClass_power, map_zpow]
  congr 1
  rw [hh, loopOf_power, winding_one_maps]
  rfl

theorem rotation_generates : ∀ g : FundamentalGroup BasedMaps identityMap,
    ∃ n : ℤ, rotationClass ^ n = g := by
  intro g
  change ∃ n : ℤ, FundamentalGroup.toPath (rotationClass ^ n) = FundamentalGroup.toPath g
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨f, rfl⟩ := loopOf_surjective γ
    obtain ⟨n, hn⟩ := degree_crux f
    refine ⟨n, (loopOf_power_class n).symm.trans ?_⟩
    exact Path.Homotopic.Quotient.eq.mpr (loopOf_homotopic hn).symm

end QuaternionReduction

theorem OMA.solution : OMA.R_mo_393891_R1.H2 := by
  intro p _
  obtain ⟨n, hn⟩ := QuaternionReduction.rotation_generates
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  refine ⟨QuaternionReduction.loopOf (QuaternionReduction.powerMap n), ?_, ?_⟩
  · exact Quotient.exact (hn.symm.trans (QuaternionReduction.loopOf_power_class n).symm)
  · intro t
    refine ⟨2 * (Real.pi * (n : ℝ) * (t : ℝ)), fun x => ?_⟩
    rw [QuaternionReduction.loopOf_power n]
    change ((QuaternionReduction.circleRotation
      (Circle.exp (2 * Real.pi * (n : ℝ) * (t : ℝ)))).val x).val = _
    rw [show 2 * Real.pi * (n : ℝ) * (t : ℝ) = 2 * (Real.pi * (n : ℝ) * (t : ℝ)) by ring,
      QuaternionReduction.circleRotation_exp, QuaternionReduction.act_polar_base]
