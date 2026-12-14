import OMAStatements.S_mo_393961

/- The crux. For every complex Hilbert space H and every von Neumann algebra M
on H, if M is properly infinite, there exists a : [0, 1] → B(H) such that
a(t) ∈ M for every t ∈ [0, 1], a(0) = 1, a(1) = 0, and a(t)† a(t) = 1
for every t ∈ [0, 1). For every x ∈ H, t ↦ a(t)† x is norm continuous
on [0, 1] and t ↦ a(t)x is norm continuous on [0, 1).

The countable shift realizes the amplification in Ozawa's comment and
provides the isometries used in Dixmier's homotopy.
https://mathoverflow.net/questions/393961#comment1005805_393961
-/

open Filter Set Topology
open scoped unitInterval NNReal ENNReal
open OMA.S_mo_393961

namespace OMA.Mo393961

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev B (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

private theorem isometry_of_star_mul {a : B H} (ha : star a * a = 1) : Isometry a :=
  a.isometry_iff_adjoint_comp_self.mpr ha

private theorem norm_apply_le_of_star_mul {a : B H} (ha : star a * a = 1) (x : H) :
    ‖a x‖ ≤ ‖x‖ :=
  ((isometry_of_star_mul ha).norm_map_of_map_zero (map_zero a) x).le

private theorem adjoint_norm_apply_le {a : B H} (ha : star a * a = 1) (x : H) :
    ‖star a x‖ ≤ ‖x‖ := by
  have hn : ‖a‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun y ↦ by simpa using norm_apply_le_of_star_mul ha y)
  exact (ContinuousLinearMap.le_opNorm (star a) x).trans
    (by simpa only [norm_star, one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg x))

private theorem pow_isometry {v : B H} (hv : star v * v = 1) (n : ℕ) :
    star (v ^ n) * v ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' v n, star_mul, mul_assoc, ← mul_assoc (star v), hv, one_mul, ih]

private theorem mem_of_strong_limit (M : VonNeumannAlgebra H) {a : ℕ → B H} {p : B H}
    (ha : ∀ n, a n ∈ M) (hp : ∀ x, Tendsto (fun n ↦ a n x) atTop (𝓝 (p x))) :
    p ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  ext x
  have hl := (b.continuous.tendsto (p x)).comp (hp x)
  have hr := hp (b x)
  refine tendsto_nhds_unique hl (hr.congr fun n ↦ ?_)
  exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb _ (ha n)) x

private noncomputable def rangeProj (v : B H) (n : ℕ) : B H := v ^ n * star (v ^ n)

private theorem rangeProj_star (v : B H) (n : ℕ) :
    star (rangeProj v n) = rangeProj v n := by simp [rangeProj, star_mul]

private theorem rangeProj_idem {v : B H} (hv : star v * v = 1) (n : ℕ) :
    rangeProj v n * rangeProj v n = rangeProj v n := by
  unfold rangeProj
  rw [mul_assoc, ← mul_assoc (star (v ^ n)), pow_isometry hv, one_mul]

private theorem rangeProj_succ_mul {v : B H} (hv : star v * v = 1) (n : ℕ) :
    rangeProj v (n + 1) * v = v * rangeProj v n := by
  unfold rangeProj
  rw [pow_succ' v n, star_mul, mul_assoc, mul_assoc, mul_assoc (star (v ^ n)), hv, mul_one]

private theorem rangeProj_compl_succ {v : B H} (hv : star v * v = 1) (n : ℕ) :
    rangeProj v n * rangeProj v (n + 1) = rangeProj v (n + 1) := by
  unfold rangeProj
  rw [pow_succ v n, ← mul_assoc, mul_assoc (v ^ n), ← mul_assoc (star (v ^ n)),
    pow_isometry hv, one_mul]

-- Replace the unitary part of v by its image under the orthogonal isometry w.
private theorem exists_pure_shift (M : VonNeumannAlgebra H) (hM : IsProperlyInfinite M) :
    ∃ s : B H, s ∈ M ∧ star s * s = 1 ∧
      ∀ x : H, Tendsto (fun n : ℕ ↦ star (s ^ n) x) atTop (𝓝 0) := by
  obtain ⟨_, v', w', hv', hw', hvw'⟩ := hM
  let v : B H := v'.val
  let w : B H := w'.val
  have hv : star v * v = 1 := congrArg Subtype.val hv'
  have hw : star w * w = 1 := congrArg Subtype.val hw'
  have hvw : star v * w = 0 := congrArg Subtype.val hvw'
  have hwv : star w * v = 0 := by simpa [star_mul] using congrArg star hvw
  have hvM : v ∈ M := v'.property
  have hwM : w ∈ M := w'.property
  let Q (n : ℕ) : B H := 1 - rangeProj v n
  have hQ (n : ℕ) : IsStarProjection (Q n) := by
    have h : IsStarProjection (rangeProj v n) := ⟨rangeProj_idem hv n, rangeProj_star v n⟩
    exact h.one_sub
  let K (n : ℕ) := (Q n).range
  have hK (n : ℕ) : ∃ _ : (K n).HasOrthogonalProjection, Q n = (K n).starProjection :=
    isStarProjection_iff_eq_starProjection_range.mp (hQ n)
  choose hKP hQeq using hK
  letI (n : ℕ) : (K n).HasOrthogonalProjection := hKP n
  have hanti : Monotone K := monotone_nat_of_le_succ fun n ↦ by
    rintro x ⟨y, rfl⟩
    refine ⟨Q n y, ?_⟩
    have h := congrArg star (rangeProj_compl_succ hv n)
    simp only [star_mul, rangeProj_star] at h
    have hmul : Q (n + 1) * Q n = Q n := by
      dsimp [Q]
      calc
        _ = 1 - rangeProj v n - rangeProj v (n + 1) +
            rangeProj v (n + 1) * rangeProj v n := by noncomm_ring
        _ = _ := by rw [h, sub_add_cancel]
    exact DFunLike.congr_fun hmul y
  let L := (⨆ n, K n).topologicalClosure
  let P : B H := 1 - L.starProjection
  have hP : IsStarProjection P := (isStarProjection_starProjection).one_sub
  have hlimit (x : H) : Tendsto (fun n ↦ rangeProj v n x) atTop (𝓝 (P x)) := by
    have hproj (n : ℕ) : (K n).starProjection = Q n :=
      (hQeq n).symm
    have h := Submodule.starProjection_tendsto_closure_iSup K hanti x
    simp_rw [hproj] at h
    have hh := tendsto_const_nhds (x := x) |>.sub h
    simpa [Q, P, L, ContinuousLinearMap.sub_apply] using hh
  have hPM : P ∈ M :=
    mem_of_strong_limit M (fun n ↦ mul_mem (pow_mem hvM _) (star_mem (pow_mem hvM _))) hlimit
  have hPcomm : P * v = v * P := by
    ext x
    have hl := (hlimit (v x)).comp (tendsto_add_atTop_nat 1)
    have hr := (v.continuous.tendsto (P x)).comp (hlimit x)
    apply tendsto_nhds_unique hl
    exact hr.congr fun n ↦ (DFunLike.congr_fun (rangeProj_succ_mul hv n) x).symm
  have hPw : P * w = 0 := by
    ext x
    have hl := (hlimit (w x)).comp (tendsto_add_atTop_nat 1)
    apply tendsto_nhds_unique hl
    refine (tendsto_const_nhds (x := (0 : H))).congr fun n ↦ ?_
    have he : rangeProj v (n + 1) * w = 0 := by
      unfold rangeProj
      rw [pow_succ' v n, star_mul, mul_assoc, mul_assoc, mul_assoc (star (v ^ n)), hvw, mul_zero, mul_zero, mul_zero]
    exact (DFunLike.congr_fun he x).symm
  let R : B H := 1 - P
  have hR : IsStarProjection R := hP.one_sub
  have hPR : P * R = 0 := by
    dsimp [R]
    rw [mul_sub, mul_one, hP.isIdempotentElem, sub_self]
  have hRP : R * P = 0 := by
    dsimp [R]
    rw [sub_mul, one_mul, hP.isIdempotentElem, sub_self]
  have hRv : R * v = v * R := by
    dsimp [R]
    rw [sub_mul, mul_sub, one_mul, mul_one, hPcomm]
  have hRw : R * w = w := by simp [R, sub_mul, hPw]
  let s : B H := v * R + w * P
  have hs : star s * s = 1 := by
    have hPP := hP.isIdempotentElem
    have hRR := hR.isIdempotentElem
    change P * P = P at hPP
    change R * R = R at hRR
    have hsum : R + P = 1 := sub_add_cancel _ _
    simp only [s, star_add, star_mul, hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq,
      add_mul, mul_add, mul_assoc, ← mul_assoc (star v), ← mul_assoc (star w),
      hv, hw, hvw, hwv, zero_mul, one_mul, mul_zero, zero_add, add_zero, hPP, hRR, hsum]
  have hfactor (n : ℕ) : s ^ (n + 1) = v ^ n * s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ s (n + 1), ih, pow_succ v n, mul_assoc, mul_assoc]
      congr 1
      have hRs : R * s = s := by
        dsimp [s]
        rw [mul_add, ← mul_assoc, hRv, mul_assoc, hR.isIdempotentElem, ← mul_assoc, hRw]
      have hPs : P * s = 0 := by
        dsimp [s]
        rw [mul_add, ← mul_assoc, hPcomm, mul_assoc, hPR, ← mul_assoc, hPw,
          mul_zero, zero_mul, zero_add]
      conv_lhs => rw [show s = v * R + w * P from rfl]
      rw [add_mul, mul_assoc, mul_assoc, hRs, hPs, mul_zero, add_zero]
  have hPs : P * s = 0 := by
    dsimp [s]
    rw [mul_add, ← mul_assoc, hPcomm, mul_assoc, hPR, ← mul_assoc, hPw,
      mul_zero, zero_mul, zero_add]
  have hPpow (n : ℕ) : P * v ^ n = v ^ n * P := (show Commute P v from hPcomm).pow_right n
  refine ⟨s, add_mem (mul_mem hvM (sub_mem (one_mem M) hPM)) (mul_mem hwM hPM), hs, fun x ↦ ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp (hlimit x)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hn
  have he : star (s ^ (n + 1)) * (rangeProj v n - P) = star (s ^ (n + 1)) := by
    rw [hfactor, star_mul, mul_sub]
    have hzero : star (v ^ n) * P = P * star (v ^ n) := by
      simpa only [star_mul, hP.isSelfAdjoint.star_eq] using congrArg star (hPpow n)
    have hz : star s * P = 0 := by
      simpa only [star_mul, star_zero, hP.isSelfAdjoint.star_eq] using congrArg star hPs
    unfold rangeProj
    rw [mul_assoc (star s), ← mul_assoc (star (v ^ n)), pow_isometry hv, one_mul,
      mul_assoc (star s) (star (v ^ n)), hzero, ← mul_assoc (star s) P, hz, zero_mul, sub_zero]
  have hxe : star (s ^ (n + 1)) (rangeProj v n x - P x) = star (s ^ (n + 1)) x :=
    DFunLike.congr_fun he x
  rw [← hxe]
  exact adjoint_norm_apply_le (pow_isometry hs _) _

-- This is the identity off the range of sⁿ, and the shift on that range.
private noncomputable def tailShift (s : B H) (n : ℕ) : B H :=
  1 - rangeProj s n + s * rangeProj s n

private theorem tailShift_zero (s : B H) : tailShift s 0 = s := by
  simp [tailShift, rangeProj]

private theorem tailShift_products {s : B H} (hs : star s * s = 1) (n : ℕ) :
    star (tailShift s n) * tailShift s n = 1 ∧
      star (tailShift s n) * tailShift s (n + 1) = 1 - rangeProj s n + rangeProj s (n + 1) := by
  let p := rangeProj s n
  let q := rangeProj s (n + 1)
  have hp : star p = p := rangeProj_star s n
  have hq : star q = q := rangeProj_star s (n + 1)
  have hpp : p * p = p := rangeProj_idem hs n
  have hqq : q * q = q := rangeProj_idem hs (n + 1)
  have hpq : p * q = q := rangeProj_compl_succ hs n
  have hqp : q * p = q := by simpa only [star_mul, hp, hq] using congrArg star hpq
  have hsp : s * p = q * s := (rangeProj_succ_mul hs n).symm
  have h1 : (1 - p) * (s * p) = 0 := by
    rw [hsp, ← mul_assoc, sub_mul, one_mul, hpq, sub_self, zero_mul]
  have h2 : (1 - p) * (s * q) = 0 := by
    calc
      _ = ((1 - p) * (s * p)) * q := by rw [mul_assoc, mul_assoc, hpq]
      _ = 0 := by rw [h1, zero_mul]
  have h3 : (p * star s) * (1 - p) = 0 := by
    simpa only [star_mul, star_sub, star_one, star_zero, hp] using congrArg star h1
  have h4 : (p * star s) * (1 - q) = 0 := by
    have h : p * star s = star s * q := by
      simpa only [star_mul, hp, hq] using congrArg star hsp
    rw [h, mul_assoc, mul_sub, mul_one, hqq, sub_self, mul_zero]
  constructor
  · change star (1 - p + s * p) * (1 - p + s * p) = 1
    simp only [star_add, star_sub, star_one, star_mul, hp, mul_add, add_mul, h1, h3,
      zero_add, add_zero]
    calc
      _ = 1 - p - p + p * p + p * ((star s * s) * p) := by noncomm_ring
      _ = 1 := by rw [hs, one_mul, hpp, sub_add_cancel, sub_add_cancel]
  · change star (1 - p + s * p) * (1 - q + s * q) = 1 - p + q
    simp only [star_add, star_sub, star_one, star_mul, hp, mul_add, add_mul, h2, h4,
      zero_add, add_zero]
    calc
      _ = 1 - p - q + p * q + p * ((star s * s) * q) := by noncomm_ring
      _ = _ := by rw [hs, one_mul, hpq, sub_add_cancel]

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp ((↑(Real.pi * t) : ℂ) * Complex.I)

private theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private noncomputable def blend (a b : B H) (t : ℝ) : B H :=
  (2 : ℂ)⁻¹ • (a + b + phase t • (a - b))

private theorem blend_zero (a b : B H) : blend a b 0 = a := by
  have h : phase 0 = 1 := by simp [phase]
  rw [blend, h, one_smul, show a + b + (a - b) = (2 : ℂ) • a by rw [two_smul]; abel,
    smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem blend_one (a b : B H) : blend a b 1 = b := by
  have h : phase 1 = -1 := by simp [phase, Complex.exp_pi_mul_I]
  rw [blend, h, neg_smul, one_smul,
    show a + b + -(a - b) = (2 : ℂ) • b by rw [two_smul]; abel,
    smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private theorem blend_continuous (a b : B H) : Continuous (blend a b) := by
  unfold blend
  have h₁ : Continuous (fun _ : ℝ ↦ a + b) := continuous_const
  have h₂ : Continuous (fun _ : ℝ ↦ a - b) := continuous_const
  exact (h₁.add (phase_continuous.smul h₂)).const_smul ((2 : ℂ)⁻¹)

private theorem blend_isometry {a b : B H} (ha : star a * a = 1) (hb : star b * b = 1)
    (hab : star a * b = star b * a) (t : ℝ) :
    star (blend a b t) * blend a b t = 1 := by
  let z := phase t
  have hz : star z * z = 1 := by
    change star (phase t) * phase t = 1
    rw [Complex.star_def, Complex.conj_mul', phase_norm]
    norm_num
  have hc : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
  have hsum : star (a + b) * (a + b) + star (a - b) * (a - b) = (4 : ℂ) • (1 : B H) := by
    rw [star_add, star_sub]
    calc
      _ = star a * a + star a * a + (star b * b + star b * b) := by noncomm_ring
      _ = _ := by rw [ha, hb]; module
  have hcross : star (a + b) * (a - b) = 0 := by
    rw [star_add]
    calc
      _ = star a * a - star b * b + (star b * a - star a * b) := by noncomm_ring
      _ = 0 := by rw [ha, hb, hab, sub_self, sub_self, add_zero]
  have hcross' : star (a - b) * (a + b) = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hcross
  change star ((2 : ℂ)⁻¹ • (a + b + z • (a - b))) *
    ((2 : ℂ)⁻¹ • (a + b + z • (a - b))) = 1
  rw [star_smul, hc, smul_mul_assoc, mul_smul_comm, smul_smul]
  have h₁ : star (a + b) * (z • (a - b)) = 0 := by
    rw [mul_smul_comm, hcross, smul_zero]
  have h₂ : star (z • (a - b)) * (a + b) = 0 := by
    rw [star_smul, smul_mul_assoc, hcross', smul_zero]
  have h₃ : star (z • (a - b)) * (z • (a - b)) = star (a - b) * (a - b) := by
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hz, one_smul]
  rw [star_add, add_mul, mul_add (star (a + b)), mul_add (star (z • (a - b)))]
  simp only [h₁, h₂, h₃, add_zero, zero_add, hsum]
  rw [smul_smul, show (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 4 = 1 by norm_num, one_smul]

private theorem tailBlend_limit {s : B H} (hs : star s * s = 1)
    (hlim : ∀ x : H, Tendsto (fun n : ℕ ↦ star (s ^ n) x) atTop (𝓝 0))
    (x : H) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ,
      ‖blend (tailShift s n) (tailShift s (n + 1)) t x - x‖ < ε := by
  have htend (y : H) : Tendsto (fun n : ℕ ↦ ‖rangeProj s n y‖) atTop (𝓝 0) := by
    simp only [rangeProj, ContinuousLinearMap.mul_apply,
      (isometry_of_star_mul (pow_isometry hs _)).norm_map_of_map_zero (map_zero _)]
    simpa using (hlim y).norm
  have herr (n : ℕ) : ‖tailShift s n x - x‖ ≤ 2 * ‖rangeProj s n x‖ := by
    change ‖x - rangeProj s n x + s (rangeProj s n x) - x‖ ≤ _
    rw [show x - rangeProj s n x + s (rangeProj s n x) - x =
      -(rangeProj s n x) + s (rangeProj s n x) by abel, two_mul]
    exact (norm_add_le _ _).trans (by
      rw [norm_neg]
      exact add_le_add le_rfl (norm_apply_le_of_star_mul hs _))
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((htend x).eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
  refine ⟨N, fun n hn t ↦ ?_⟩
  let a := tailShift s n x - x
  let b := tailShift s (n + 1) x - x
  have heq : blend (tailShift s n) (tailShift s (n + 1)) t x - x =
      (2 : ℂ)⁻¹ • (a + b + phase t • (a - b)) := by
    simp only [blend, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, a, b, sub_sub_sub_cancel_right]
    module
  have he : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [heq, norm_smul, he]
  have hsum : ‖a + b + phase t • (a - b)‖ ≤ 2 * (‖a‖ + ‖b‖) := by
    calc
      _ ≤ ‖a + b‖ + ‖phase t • (a - b)‖ := norm_add_le _ _
      _ ≤ (‖a‖ + ‖b‖) + (‖a‖ + ‖b‖) := by
        rw [norm_smul, phase_norm, one_mul]
        exact add_le_add (norm_add_le _ _) (norm_sub_le _ _)
      _ = _ := by ring
  have ha : ‖b‖ < ε / 2 := (herr (n + 1)).trans_lt (by
    have := hN (n + 1) (by omega)
    change ‖rangeProj s (n + 1) x‖ < ε / 4 at this
    linarith)
  have hb : ‖a‖ < ε / 2 := (herr n).trans_lt (by
    have := hN n hn
    change ‖rangeProj s n x‖ < ε / 4 at this
    linarith)
  linarith

private noncomputable def glueNat {X : Type*} (f : ℕ → ℝ → X) (r : ℝ≥0) : X :=
  f ⌊(r : ℝ)⌋₊ ((r : ℝ) - (⌊(r : ℝ)⌋₊ : ℕ))

private theorem glueNat_zero {X : Type*} (f : ℕ → ℝ → X) : glueNat f 0 = f 0 0 := by
  simp [glueNat]

private theorem continuous_glueNat {X Y : Type*} [TopologicalSpace Y]
    (f : ℕ → ℝ → X) (g : X → Y) (hjoin : ∀ n, f n 1 = f (n + 1) 0)
    (hcont : ∀ n, Continuous fun r ↦ g (f n r)) :
    Continuous fun r ↦ g (glueNat f r) := by
  let J (n : ℕ) : Set ℝ≥0 := Icc (n : ℝ≥0) ((n : ℝ≥0) + 1)
  have hcov : ⋃ n, J n = univ := by
    apply eq_univ_of_forall
    intro r
    have h1 := Nat.floor_le (NNReal.zero_le_coe (q := r))
    have h2 := Nat.lt_floor_add_one (r : ℝ)
    refine mem_iUnion.mpr ⟨⌊(r : ℝ)⌋₊, ?_⟩
    change (⌊(r : ℝ)⌋₊ : ℝ≥0) ≤ r ∧ r ≤ (⌊(r : ℝ)⌋₊ : ℝ≥0) + 1
    constructor
    · exact_mod_cast h1
    · exact_mod_cast h2.le
  have hlocal : LocallyFinite J := by
    intro r
    obtain ⟨N, hN⟩ := exists_nat_gt r
    refine ⟨Iio (N : ℝ≥0), Iio_mem_nhds hN, (finite_Iio N).subset ?_⟩
    rintro n ⟨z, hz, hz'⟩
    exact_mod_cast hz.1.trans_lt hz'
  refine hlocal.continuous hcov (fun _ ↦ isClosed_Icc) fun n ↦ ?_
  have hshift : Continuous (fun r : ℝ≥0 ↦ (r : ℝ) - (n : ℝ)) :=
    continuous_subtype_val.sub continuous_const
  refine ((hcont n).comp hshift).continuousOn.congr ?_
  intro r hr
  change g (glueNat f r) = g (f n ((r : ℝ) - (n : ℝ)))
  have hlo : (n : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
  have hhi : (r : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hr.2
  obtain hlt | heq := hhi.lt_or_eq
  · rw [glueNat, (Nat.floor_eq_iff (NNReal.zero_le_coe (q := r))).mpr ⟨hlo, hlt⟩]
  · have hf : ⌊(r : ℝ)⌋₊ = n + 1 := by
      rw [heq, ← Nat.cast_succ, Nat.floor_natCast]
    rw [glueNat, hf, heq, Nat.cast_succ, sub_self, add_sub_cancel_left, hjoin]

private theorem tendsto_floor_nnreal :
    Tendsto (fun r : ℝ≥0 ↦ ⌊(r : ℝ)⌋₊) atTop atTop := by
  refine tendsto_atTop.mpr fun n ↦ (eventually_ge_atTop (n : ℝ≥0)).mono fun r hr ↦ ?_
  exact (Nat.le_floor_iff (NNReal.zero_le_coe (q := r))).mpr (by exact_mod_cast hr)

private noncomputable def extendTop {X : Type*} (f : ℝ≥0 → X) (a : X) (r : ℝ≥0∞) : X :=
  if r = ⊤ then a else f r.toNNReal

private theorem extendTop_continuousAt {X Y : Type*} [TopologicalSpace Y] {f : ℝ≥0 → X}
    {g : X → Y} {a : X} {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (h : Continuous fun t ↦ g (f t)) :
    ContinuousAt (fun t ↦ g (extendTop f a t)) r := by
  have heq : (fun t ↦ g (f (ENNReal.toNNReal t))) =ᶠ[𝓝 r]
      (fun t ↦ g (extendTop f a t)) := by
    have hh : {t : ℝ≥0∞ | t ≠ ⊤} ∈ 𝓝 r := ENNReal.isOpen_ne_top.mem_nhds hr
    filter_upwards [hh] with t ht
    change t ≠ ⊤ at ht
    simp [extendTop, ht]
  have ht := (h.tendsto _).comp (ENNReal.tendsto_toNNReal hr)
  simpa only [ContinuousAt, extendTop, if_neg hr] using ht.congr' heq

private theorem extendTop_continuous {X Y : Type*} [TopologicalSpace Y] {f : ℝ≥0 → X}
    {g : X → Y} {a : X} (h : Continuous fun t ↦ g (f t))
    (hlim : Tendsto (fun t ↦ g (f t)) atTop (𝓝 (g a))) :
    Continuous fun t ↦ g (extendTop f a t) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r = ⊤
  · subst r
    change Tendsto (fun t ↦ g (extendTop f a t)) (𝓝 ⊤) (𝓝 (g (extendTop f a ⊤)))
    rw [show extendTop f a ⊤ = a by simp [extendTop]]
    rw [tendsto_def]
    intro S hS
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim hS)
    refine mem_of_superset (Ioi_mem_nhds (ENNReal.coe_lt_top (r := N))) fun t ht ↦ ?_
    change g (extendTop f a t) ∈ S
    by_cases hti : t = ⊤
    · simpa only [extendTop, if_pos hti] using (mem_of_mem_nhds hS : g a ∈ S)
    · have hle : N ≤ t.toNNReal := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hti]
        exact ht.le
      simpa only [extendTop, if_neg hti] using hN _ hle
  · exact extendTop_continuousAt hr h

private theorem adjoint_near_one {a : B H} (ha : star a * a = 1) (x : H) :
    ‖star a x - x‖ ≤ ‖a x - x‖ := by
  have he : star a (a x) = x := DFunLike.congr_fun ha x
  rw [show star a x - x = star a (x - a x) by rw [map_sub, he]]
  exact (adjoint_norm_apply_le ha _).trans_eq (norm_sub_rev _ _)

-- The tail shifts converge strongly to the identity. Reverse the glued path.
private theorem path_to_shift (M : VonNeumannAlgebra H) {s : B H} (hsM : s ∈ M)
    (hs : star s * s = 1) (hpure : ∀ x : H, Tendsto (fun n : ℕ ↦ star (s ^ n) x) atTop (𝓝 0)) :
    ∃ A : I → B H, A 0 = 1 ∧ A 1 = s ∧ (∀ t, A t ∈ M) ∧
      (∀ t, star (A t) * A t = 1) ∧
      (∀ x : H, Continuous fun t ↦ A t x) ∧
      (∀ x : H, Continuous fun t ↦ star (A t) x) := by
  let f (n : ℕ) := blend (tailShift s n) (tailShift s (n + 1))
  have hfjoin (n : ℕ) : f n 1 = f (n + 1) 0 := by simp [f, blend_zero, blend_one]
  have hfiso (n : ℕ) (r : ℝ) : star (f n r) * f n r = 1 := by
    have h := (tailShift_products hs n).2
    have h' := congrArg star h
    simp only [star_mul, star_star, star_add, star_sub, star_one, rangeProj_star] at h'
    exact blend_isometry (tailShift_products hs n).1 (tailShift_products hs (n + 1)).1
      (h.trans h'.symm) _
  have hTail (n : ℕ) : tailShift s n ∈ M := by
    have hp : rangeProj s n ∈ M := mul_mem (pow_mem hsM _) (star_mem (pow_mem hsM _))
    exact add_mem (sub_mem (one_mem M) hp) (mul_mem hsM hp)
  have hfM (n : ℕ) (r : ℝ) : f n r ∈ M :=
    M.toStarSubalgebra.smul_mem (add_mem (add_mem (hTail n) (hTail (n + 1)))
      (M.toStarSubalgebra.smul_mem (sub_mem (hTail n) (hTail (n + 1))) _)) _
  have hnorm (n : ℕ) : Continuous (f n) := blend_continuous _ _
  have hstrong (x : H) : Continuous fun r ↦ glueNat f r x :=
    continuous_glueNat f (fun T ↦ T x) hfjoin
      (fun n ↦ (hnorm n).clm_apply continuous_const)
  have hstar (x : H) : Continuous fun r ↦ star (glueNat f r) x :=
    continuous_glueNat f (fun T ↦ star T x) hfjoin
      (fun n ↦ (hnorm n).star.clm_apply continuous_const)
  have htend (x : H) : Tendsto (fun r ↦ glueNat f r x) atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := tailBlend_limit hs hpure x ε hε
    exact (tendsto_floor_nnreal.eventually_ge_atTop N).mono fun r hr ↦ by
      simpa only [dist_eq_norm, glueNat, f] using hN _ hr ((r : ℝ) - (⌊(r : ℝ)⌋₊ : ℕ))
  have htendStar (x : H) : Tendsto (fun r ↦ star (glueNat f r) x) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun r ↦ adjoint_near_one (hfiso _ _) x)
      (tendsto_iff_norm_sub_tendsto_zero.mp (htend x))
  let e := ENNReal.orderIsoUnitIntervalBirational
  let A (t : I) := extendTop (glueNat f) (1 : B H) (e.symm (unitInterval.symm t))
  have heq0 : e.symm (0 : I) = 0 := e.symm.map_bot
  have heq1 : e.symm (1 : I) = ⊤ := e.symm.map_top
  have hparam : Continuous fun t : I ↦ e.symm (unitInterval.symm t) :=
    e.symm.continuous.comp unitInterval.symmHomeomorph.continuous
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold A
    rw [unitInterval.symm_zero, heq1]
    exact if_pos rfl
  · unfold A
    rw [unitInterval.symm_one, heq0, extendTop, if_neg ENNReal.zero_ne_top,
      ENNReal.toNNReal_zero, glueNat_zero]
    exact (blend_zero _ _).trans (tailShift_zero _)
  · intro t
    unfold A extendTop
    split
    · exact one_mem M
    · exact hfM _ _
  · intro t
    unfold A extendTop
    split
    · simp
    · exact hfiso _ _
  · intro x
    exact (extendTop_continuous (g := fun T : B H ↦ T x) (hstrong x)
      (by simpa using htend x)).comp hparam
  · intro x
    exact (extendTop_continuous (g := fun T : B H ↦ star T x) (hstar x)
      (by simpa using htendStar x)).comp hparam

private theorem crux (M : VonNeumannAlgebra H) (hM : IsProperlyInfinite M) :
    ∃ a : I → B H, (∀ t, a t ∈ M) ∧ a 0 = 1 ∧ a 1 = 0 ∧
      (∀ t ≠ 1, star (a t) * a t = 1) ∧
      (∀ x : H, Continuous fun t ↦ star (a t) x) ∧
      (∀ x : H, ContinuousOn (fun t ↦ a t x) ({1}ᶜ : Set I)) := by
  obtain ⟨s, hsM, hs, hpure⟩ := exists_pure_shift M hM
  obtain ⟨A, hA0, hA1, hAM, hAiso, hAcont, hAstar⟩ := path_to_shift M hsM hs hpure
  let j : ℝ → I := projIcc 0 1 zero_le_one
  have hj0 : j 0 = 0 := projIcc_left zero_le_one
  have hj1 : j 1 = 1 := projIcc_right zero_le_one
  have hj : Continuous j := continuous_projIcc
  -- The n-th segment joins sⁿ to sⁿ⁺¹. Its adjoint is bounded pointwise by (sⁿ)†.
  let f (n : ℕ) (r : ℝ) := s ^ n * A (j r)
  have hfjoin (n : ℕ) : f n 1 = f (n + 1) 0 := by simp [f, hj0, hj1, hA0, hA1, pow_succ]
  have hfiso (n : ℕ) (r : ℝ) : star (f n r) * f n r = 1 := by
    dsimp only [f]
    rw [star_mul, mul_assoc, ← mul_assoc (star (s ^ n)), pow_isometry hs, one_mul, hAiso]
  have hfM (n : ℕ) (r : ℝ) : f n r ∈ M := mul_mem (pow_mem hsM _) (hAM _)
  have hstrong (x : H) : Continuous fun r ↦ glueNat f r x := by
    apply continuous_glueNat f (fun T ↦ T x) hfjoin
    intro n
    exact (s ^ n).continuous.comp ((hAcont x).comp hj)
  have hstar (x : H) : Continuous fun r ↦ star (glueNat f r) x := by
    apply continuous_glueNat f (fun T ↦ star T x) hfjoin
    intro n
    simp only [f, star_mul, ContinuousLinearMap.mul_apply]
    exact (hAstar (star (s ^ n) x)).comp hj
  have hlim (x : H) : Tendsto (fun r ↦ star (glueNat f r) x) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hnorm : Tendsto (fun r : ℝ≥0 ↦ ‖star (s ^ ⌊(r : ℝ)⌋₊) x‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using ((hpure x).norm.comp tendsto_floor_nnreal)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hnorm
    simp only [glueNat, f, star_mul, ContinuousLinearMap.mul_apply]
    exact adjoint_norm_apply_le (hAiso _) _
  let e := ENNReal.orderIsoUnitIntervalBirational
  let a (t : I) := extendTop (glueNat f) (0 : B H) (e.symm t)
  have heq0 : e.symm (0 : I) = 0 := e.symm.map_bot
  have heq1 : e.symm (1 : I) = ⊤ := e.symm.map_top
  have hne (t : I) (ht : t ≠ 1) : e.symm t ≠ ⊤ :=
    fun h ↦ ht (e.symm.injective (h.trans heq1.symm))
  refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    unfold a extendTop
    split
    · exact zero_mem M
    · exact hfM _ _
  · unfold a
    rw [heq0, extendTop, if_neg ENNReal.zero_ne_top, ENNReal.toNNReal_zero, glueNat_zero]
    simp [f, hj0, hA0]
  · unfold a
    rw [heq1]
    exact if_pos rfl
  · intro t ht
    dsimp only [a]
    rw [extendTop, if_neg (hne t ht)]
    exact hfiso _ _
  · intro x
    exact (extendTop_continuous (g := fun T : B H ↦ star T x) (hstar x)
      (by simpa using hlim x)).comp e.symm.continuous
  · intro x t ht
    exact ((extendTop_continuousAt (a := (0 : B H)) (g := fun T : B H ↦ T x)
      (hne t ht) (hstrong x)).comp e.symm.continuous.continuousAt).continuousWithinAt

private theorem corner_star_mul {s u : B H} (hs : star s * s = 1)
    (hu : star u * u = 1) :
    star (1 + s * (u - 1) * star s) * (1 + s * (u - 1) * star s) = 1 := by
  have h : star (u - 1) + (u - 1) + star (u - 1) * (u - 1) = 0 := by
    rw [star_sub, star_one]
    calc
      _ = star u * u - 1 := by noncomm_ring
      _ = 0 := by rw [hu, sub_self]
  rw [star_add, star_one, star_mul, star_mul, star_star]
  have hmid :
      s * (star (u - 1) * star s) * (s * (u - 1) * star s) =
        s * (star (u - 1) * (u - 1)) * star s := by
    calc
      _ = s * (star (u - 1) * ((star s * s) * (u - 1))) * star s := by noncomm_ring
      _ = _ := by rw [hs, one_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, hmid]
  calc
    _ = 1 + s * (star (u - 1) + (u - 1) + star (u - 1) * (u - 1)) * star s := by
      noncomm_ring
    _ = 1 := by rw [h, mul_zero, zero_mul, add_zero]

private theorem corner_mul_star {s u : B H} (hs : star s * s = 1)
    (hu : u * star u = 1) :
    (1 + s * (u - 1) * star s) * star (1 + s * (u - 1) * star s) = 1 := by
  convert corner_star_mul hs (u := star u) (by simpa only [star_star] using hu) using 1
  simp [star_add, star_mul, star_sub, mul_assoc]

private theorem tendsto_apply_of_bound {X : Type*} {l : Filter X} {f : X → B H}
    {g : X → H} {a : B H} {b : H}
    (hbound : ∀ i x, ‖f i x‖ ≤ ‖x‖)
    (hf : Tendsto (fun i ↦ f i b) l (𝓝 (a b))) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ f i (g i)) l (𝓝 (a b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf hg ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hg.add hf)
  calc
    ‖f i (g i) - a b‖ = ‖f i (g i - b) + (f i b - a b)‖ := by
      rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖f i (g i - b)‖ + ‖f i b - a b‖ := norm_add_le _ _
    _ ≤ ‖g i - b‖ + ‖f i b - a b‖ := add_le_add_left (hbound _ _) _

private theorem contractible (M : VonNeumannAlgebra H) (hM : IsProperlyInfinite M) :
    @ContractibleSpace (unitary M.toStarSubalgebra) (strongUnitaryTopology M) := by
  let U := unitary M.toStarSubalgebra
  letI : TopologicalSpace U := strongUnitaryTopology M
  let coeU (u : U) : B H := u.val.val
  obtain ⟨a, haM, ha0, ha1, ha, hstar, hcont⟩ := crux M hM
  have bound (t : I) (x : H) : ‖a t x‖ ≤ ‖x‖ := by
    by_cases ht : t = 1
    · simp [ht, ha1]
    · exact norm_apply_le_of_star_mul (ha t ht) x
  have ustar (u : U) : star (coeU u) * coeU u = 1 :=
    congrArg Subtype.val u.property.1
  have uunstar (u : U) : coeU u * star (coeU u) = 1 :=
    congrArg Subtype.val u.property.2
  have ubound (u : U) (x : H) : ‖coeU u x‖ ≤ ‖x‖ :=
    norm_apply_le_of_star_mul (ustar u) x
  have ucont (x : H) : Continuous fun u : U ↦ coeU u x :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) H x).continuous.comp continuous_induced_dom
  let F (p : I × U) : B H := 1 + a p.1 * (coeU p.2 - 1) * star (a p.1)
  let hom (p : I × U) : U :=
    ⟨⟨F p, add_mem (one_mem M) (mul_mem
      (mul_mem (haM _) (sub_mem p.2.val.property (one_mem M))) (star_mem (haM _)))⟩,
      by
        constructor <;> apply Subtype.ext
        · change star (F p) * F p = 1
          by_cases ht : p.1 = 1
          · simp [F, ht, ha1]
          · exact corner_star_mul (ha _ ht) (ustar _)
        · change F p * star (F p) = 1
          by_cases ht : p.1 = 1
          · simp [F, ht, ha1]
          · exact corner_mul_star (ha _ ht) (uunstar _)⟩
  have hF (x : H) : Continuous fun p : I × U ↦ F p x := by
    let g (p : I × U) := star (a p.1) x
    have hg : Continuous g := (hstar x).comp continuous_fst
    let k (p : I × U) := coeU p.2 (g p) - g p
    have hk : Continuous k := by
      apply Continuous.sub _ hg
      exact continuous_iff_continuousAt.mpr fun p ↦
        tendsto_apply_of_bound (fun i ↦ ubound i.2)
          (((ucont (g p)).comp continuous_snd).continuousAt) hg.continuousAt
    have hkzero (p : I × U) (ht : p.1 = 1) : k p = 0 := by
      simp [k, g, ht, ha1]
    have hprod : Continuous fun p : I × U ↦ a p.1 (k p) := by
      apply continuous_iff_continuousAt.mpr
      intro p
      apply tendsto_apply_of_bound (fun i ↦ bound i.1) _ hk.continuousAt
      by_cases ht : p.1 = 1
      · simpa only [hkzero p ht, map_zero] using tendsto_const_nhds (x := (0 : H))
      · have hne : ({1}ᶜ : Set I) ∈ 𝓝 p.1 :=
          isClosed_singleton.isOpen_compl.mem_nhds ht
        have hc := (hcont (k p) p.1 ht).continuousAt hne
        exact hc.comp continuous_fst.continuousAt
    change Continuous (fun p : I × U ↦ x + a p.1 (k p))
    exact continuous_const.add hprod
  apply (contractible_iff_id_nullhomotopic U).mpr
  refine ⟨1, ⟨⟨⟨hom, ?_⟩, ?_, ?_⟩⟩⟩
  · apply continuous_induced_rng.mpr
    exact PointwiseConvergenceCLM.continuous_of_continuous_eval (fun x ↦ hF x)
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    change F (0, u) = coeU u
    simp [F, ha0]
  · intro u
    apply Subtype.ext
    apply Subtype.ext
    change F (1, u) = 1
    simp [F, ha1]

end OMA.Mo393961

theorem OMA.solution : type_of% @OMA.S_mo_393961.main := by
  exact OMA.Mo393961.contractible
