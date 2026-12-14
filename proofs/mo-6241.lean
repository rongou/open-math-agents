import OMAStatements.S_mo_6241

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_6241

-- Crux: ∀ (n : ℕ) (r : ℝ), 0 < r → ∀ i : Fin n,
-- ∃ η : TwoForm n, IsKahlerForm (blowupChartDomain i r) η ∧
-- ∀ (z : Coord n), normSq z < r ^ 2 → z i ≠ 0 → ∀ (v : Fin 2 → Coord n),
--   η (quotientChart 0 i z) (fun k => fderiv ℝ (quotientChart 0 i) z (v k)) =
--     radialForm r z v.

namespace OMA
namespace Mo6241

private noncomputable def blend (r s : ℝ) : ℝ :=
  Real.smoothTransition (4 * s / r ^ 2 - 1)

private noncomputable def innerSlope (r s : ℝ) : ℝ :=
  r ^ 2 / 16 + s ^ 2 / (8 * r ^ 2)

private noncomputable def slope (r s : ℝ) : ℝ :=
  (1 - blend r s) * innerSlope r s + blend r s * s

private theorem blend_smooth (r : ℝ) : ContDiff ℝ ∞ (blend r) := by
  unfold blend
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)

private theorem slope_smooth (r : ℝ) : ContDiff ℝ ∞ (slope r) := by
  unfold slope innerSlope
  exact ((contDiff_const.sub (blend_smooth r)).mul
    (contDiff_const.add ((contDiff_id.pow 2).div_const _))).add
    ((blend_smooth r).mul contDiff_id)

private theorem blend_zero {r s : ℝ} (hr : 0 < r) (hs : s ≤ r ^ 2 / 4) :
    blend r s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hr' : 0 < r ^ 2 := by positivity
  apply sub_nonpos.mpr
  apply (div_le_iff₀ hr').2
  linarith

private theorem blend_one {r s : ℝ} (hr : 0 < r) (hs : r ^ 2 / 2 ≤ s) :
    blend r s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hr' : 0 < r ^ 2 := by positivity
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ hr').2
  linarith

private theorem slope_inner {r s : ℝ} (hr : 0 < r) (hs : s ≤ r ^ 2 / 4) :
    slope r s = innerSlope r s := by simp [slope, blend_zero hr hs]

private theorem slope_outer {r s : ℝ} (hr : 0 < r) (hs : r ^ 2 / 2 ≤ s) :
    slope r s = s := by simp [slope, blend_one hr hs]

private theorem slope_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : 0 < slope r s := by
  have hi : 0 < innerSlope r s := by unfold innerSlope; positivity
  have hb : 0 ≤ blend r s := Real.smoothTransition.nonneg _
  have hb' : blend r s ≤ 1 := Real.smoothTransition.le_one _
  unfold slope
  by_cases h : blend r s = 1
  · simpa [h] using hs
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne hb' h)) hi)
      (mul_nonneg hb hs.le)

private theorem blend_deriv_nonneg (r s : ℝ) : 0 ≤ deriv (blend r) s := by
  apply Monotone.deriv_nonneg
  intro x y hxy
  apply Real.smoothTransition.monotone
  exact sub_le_sub_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxy (by norm_num)) (sq_nonneg r)) 1

private theorem innerSlope_hasDerivAt (r s : ℝ) :
    HasDerivAt (innerSlope r) (2 * s / (8 * r ^ 2)) s := by
  unfold innerSlope
  simpa [pow_one] using (((hasDerivAt_id s).pow 2).div_const (8 * r ^ 2)).const_add (r ^ 2 / 16)

private theorem slope_deriv_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < deriv (slope r) s := by
  rcases lt_or_ge s (r ^ 2 / 4) with hsmall | hsmall
  · have hEq : slope r =ᶠ[𝓝 s] innerSlope r := by
      filter_upwards [eventually_lt_nhds hsmall] with t ht
      exact slope_inner hr ht.le
    rw [hEq.deriv_eq, (innerSlope_hasDerivAt r s).deriv]
    positivity
  rcases lt_or_ge (r ^ 2 / 2) s with hlarge | hlarge
  · have hEq : slope r =ᶠ[𝓝 s] id := by
      filter_upwards [eventually_gt_nhds hlarge] with t ht
      exact slope_outer hr ht.le
    rw [hEq.deriv_eq, deriv_id]
    norm_num
  have hb : HasDerivAt (blend r) (deriv (blend r) s) s :=
    ((blend_smooth r).differentiable (by simp) s).hasDerivAt
  have hi := innerSlope_hasDerivAt r s
  have hD := (((hasDerivAt_const s (1 : ℝ)).sub hb).mul hi).add
    (hb.mul (hasDerivAt_id s))
  have he : deriv (slope r) s = (1 - blend r s) * (2 * s / (8 * r ^ 2)) +
      blend r s + deriv (blend r) s * (s - innerSlope r s) := by
    rw [show deriv (slope r) s = _ from hD.deriv]
    dsimp
    ring
  have hinner : innerSlope r s ≤ s := by
    have hr' : 0 < r ^ 2 := by positivity
    have hbnd : s ^ 2 ≤ s * (r ^ 2 / 2) := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hlarge)]
    have hdiv : s ^ 2 / (8 * r ^ 2) ≤ s / 16 := by
      apply (div_le_iff₀ (show 0 < 8 * r ^ 2 by positivity)).2
      nlinarith
    unfold innerSlope
    linarith
  have h0 : 0 ≤ blend r s := Real.smoothTransition.nonneg _
  have h1 : blend r s ≤ 1 := Real.smoothTransition.le_one _
  have hj : 0 < 2 * s / (8 * r ^ 2) := by positivity
  have hpos : 0 < (1 - blend r s) * (2 * s / (8 * r ^ 2)) + blend r s := by
    by_cases h : blend r s = 1
    · simp [h]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne h1 h)) hj) h0
  rw [he]
  exact add_pos_of_pos_of_nonneg hpos (mul_nonneg (blend_deriv_nonneg _ _) (sub_nonneg.mpr hinner))

private noncomputable def dot {n : ℕ} (z v : Coord n) : ℂ :=
  ∑ j, (starRingEnd ℂ) (z j) * v j

private noncomputable def dotCLM (n : ℕ) : Coord n →L[ℝ] Coord n →L[ℝ] ℂ :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ dot
    (fun a b v => by simp [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c a v => by
      simp [dot, Pi.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc])
    (fun a v w => by simp [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c a v => by
      simp only [dot, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring)

private theorem dotCLM_apply {n : ℕ} (z v : Coord n) : dotCLM n z v = dot z v := rfl

private theorem dot_swap {n : ℕ} (z v : Coord n) : dot v z = (starRingEnd ℂ) (dot z v) := by
  simp only [dot, map_sum, map_mul, starRingEnd_apply, star_star]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

private theorem dot_diag {n : ℕ} (z : Coord n) : dot z z = (normSq z : ℂ) := by
  simp only [dot, OMA.S_mo_6241.normSq, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

private theorem dot_smul {n : ℕ} (z v : Coord n) (c : ℂ) :
    dot z (c • v) = dot z v * c := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem dot_smul_left {n : ℕ} (z v : Coord n) (c : ℂ) :
    dot (c • z) v = (starRingEnd ℂ) c * dot z v := by
  rw [dot_swap v (c • z), dot_smul, map_mul, dot_swap z v]
  simp only [starRingEnd_apply, star_star]
  ring

private theorem sq_nonneg' {n : ℕ} (z : Coord n) : 0 ≤ normSq z :=
  Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

private theorem sq_pos {n : ℕ} {z : Coord n} (hz : z ≠ 0) : 0 < normSq z := by
  have h : ∃ i, z i ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  obtain ⟨i, hi⟩ := h
  have hi' : 0 < Complex.normSq (z i) :=
    lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (Complex.normSq_eq_zero.not.mpr hi))
  exact hi'.trans_le (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i))

private theorem dot_bound {n : ℕ} (z v : Coord n) :
    Complex.normSq (dot z v) ≤ normSq z * normSq v := by
  let Z : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 z
  let V : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hdot : inner ℂ Z V = dot z v := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [RCLike.inner_apply, mul_comm]
  have hb := norm_inner_le_norm (𝕜 := ℂ) Z V
  rw [hdot] at hb
  rw [Complex.normSq_eq_norm_sq, ← show ‖Z‖ ^ 2 = normSq z by
    simp [Z, EuclideanSpace.norm_sq_eq, OMA.S_mo_6241.normSq, Complex.normSq_eq_norm_sq],
    ← show ‖V‖ ^ 2 = normSq v by
    simp [V, EuclideanSpace.norm_sq_eq, OMA.S_mo_6241.normSq, Complex.normSq_eq_norm_sq],
    ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

private noncomputable def oneFormCLM (n : ℕ) :
    (Coord n →L[ℝ] ℝ) →L[ℝ] Coord n [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap

private theorem oneFormCLM_apply {n : ℕ} (l : Coord n →L[ℝ] ℝ) (v : Fin 1 → Coord n) :
    oneFormCLM n l v = l (v 0) := rfl

private noncomputable def theta {n : ℕ} (z : Coord n) : Coord n →L[ℝ] ℝ :=
  Complex.imCLM.comp (dotCLM n z)

private theorem theta_apply {n : ℕ} (z v : Coord n) : theta z v = (dot z v).im := rfl

private theorem theta_smooth {n : ℕ} : ContDiff ℝ ∞ (@theta n) :=
  ((ContinuousLinearMap.compL ℝ (Coord n) ℂ ℝ) Complex.imCLM).contDiff.comp
    (dotCLM n).contDiff

private theorem theta_hasFDerivAt {n : ℕ} (z v : Coord n) :
    HasFDerivAt (fun y : Coord n => theta y v)
      (Complex.imCLM.comp ((dotCLM n).flip v)) z :=
  (Complex.imCLM.comp ((dotCLM n).flip v)).hasFDerivAt

private theorem sq_smooth {n : ℕ} : ContDiff ℝ ∞ (@normSq n) := by
  have h : (fun z : Coord n => Complex.reCLM (dotCLM n z z)) = @normSq n := by
    funext z
    simp [dotCLM_apply, dot_diag]
  rw [← h]
  exact Complex.reCLM.contDiff.comp ((dotCLM n).contDiff.clm_apply contDiff_id)

private theorem sq_hasFDerivAt {n : ℕ} (z : Coord n) :
    ∃ L : Coord n →L[ℝ] ℝ, HasFDerivAt normSq L z ∧ ∀ v, L v = 2 * (dot z v).re := by
  have h := (dotCLM n).hasFDerivAt.clm_apply (hasFDerivAt_id z)
  let L := Complex.reCLM.comp (dotCLM n z ∘SL ContinuousLinearMap.id ℝ (Coord n) +
    (dotCLM n).flip z)
  refine ⟨L, ?_, ?_⟩
  · have he : (fun y : Coord n => Complex.reCLM (dotCLM n y y)) = @normSq n := by
      funext y
      simp [dotCLM_apply, dot_diag]
    rw [← he]
    exact Complex.reCLM.hasFDerivAt.comp z h
  · intro v
    change (dot z v + dot v z).re = 2 * (dot z v).re
    rw [dot_swap z v, Complex.add_re, Complex.conj_re]
    ring

private theorem extOne_eval {n : ℕ} {α : Coord n → Coord n [⋀^Fin 1]→L[ℝ] ℝ}
    {z : Coord n} (hα : DifferentiableAt ℝ α z) (v : Fin 2 → Coord n) :
    extDeriv α z v =
      fderiv ℝ (fun x => α x ![v 1]) z (v 0) -
      fderiv ℝ (fun x => α x ![v 0]) z (v 1) := by
  rw [extDeriv_apply hα, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth v = ![v 1] := by
    funext k
    fin_cases k
    rfl
  have h1 : (1 : Fin 2).removeNth v = ![v 0] := by
    funext k
    fin_cases k
    rfl
  rw [h0, h1]
  norm_num [sub_eq_add_neg]

private theorem ext_smooth_closed {n : ℕ} {α : Coord n → Coord n [⋀^Fin 1]→L[ℝ] ℝ}
    {z : Coord n} (hα : ContDiffAt ℝ ∞ α z) :
    ContDiffAt ℝ ∞ (extDeriv α) z ∧ extDeriv (extDeriv α) z = 0 := by
  constructor
  · have horder : (∞ : ℕ∞ω) + 1 ≤ ∞ := by
      change (↑(⊤ : ℕ∞) : ℕ∞ω) + ↑(1 : ℕ∞) ≤ ↑(⊤ : ℕ∞)
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr le_top
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coord n) ℝ (n := 1)).contDiff.contDiffAt.comp z
      (hα.fderiv_right horder)
  · apply extDeriv_extDeriv_apply hα
    norm_num [minSmoothness]
    exact WithTop.coe_le_coe.mpr (by exact le_top)


-- The radial primitive rescales theta by slope divided by the squared radius.
private noncomputable def radialPrimitive {n : ℕ} (q : ℝ → ℝ) (z : Coord n) :
    Coord n [⋀^Fin 1]→L[ℝ] ℝ :=
  oneFormCLM n (q (normSq z) • theta z)

private theorem radialPrimitive_smooth {n : ℕ} {q : ℝ → ℝ} {z : Coord n}
    (hq : ContDiffAt ℝ ∞ q (normSq z)) :
    ContDiffAt ℝ ∞ (radialPrimitive q) z :=
  (oneFormCLM n).contDiff.contDiffAt.comp z ((hq.comp z sq_smooth.contDiffAt).smul
    theta_smooth.contDiffAt)

private theorem radial_eval {n : ℕ} {q : ℝ → ℝ} {z : Coord n} {dq : ℝ}
    (hq : HasDerivAt q dq (normSq z)) (hα : DifferentiableAt ℝ (radialPrimitive q) z)
    (v : Fin 2 → Coord n) :
    extDeriv (radialPrimitive q) z v =
      2 * q (normSq z) * (dot (v 0) (v 1)).im +
      2 * dq * ((dot z (v 0)).re * (dot z (v 1)).im -
        (dot z (v 1)).re * (dot z (v 0)).im) := by
  obtain ⟨L, hL, hL'⟩ := sq_hasFDerivAt z
  have hd (u w : Coord n) :
      fderiv ℝ (fun y => radialPrimitive q y ![w]) z u =
        q (normSq z) * (dot u w).im + dq * (2 * (dot z u).re) * (dot z w).im := by
    have he : (fun y : Coord n => radialPrimitive q y ![w]) =
        fun y => q (normSq y) * theta y w := by
      funext y
      simp [radialPrimitive, oneFormCLM_apply]
    rw [he]
    have hD := (hq.comp_hasFDerivAt z hL).mul (theta_hasFDerivAt z w)
    change HasFDerivAt (fun y => q (normSq y) * theta y w) _ z at hD
    rw [hD.fderiv]
    simp [hL', theta_apply, dotCLM_apply, mul_comm, mul_left_comm, add_comm]
  rw [extOne_eval hα, hd, hd, dot_swap (v 0) (v 1), Complex.conj_im]
  ring

private theorem radial_type {n : ℕ} {q : ℝ → ℝ} {z : Coord n} {dq : ℝ}
    (hq : HasDerivAt q dq (normSq z)) (hα : DifferentiableAt ℝ (radialPrimitive q) z)
    (u v : Coord n) :
    extDeriv (radialPrimitive q) z ![Complex.I • u, Complex.I • v] =
      extDeriv (radialPrimitive q) z ![u, v] := by
  rw [radial_eval hq hα, radial_eval hq hα]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dot_smul_left, dot_smul,
    Complex.conj_I]
  have hi (a : ℂ) : -Complex.I * a * Complex.I = a := by
    calc
      -Complex.I * a * Complex.I = -(Complex.I ^ 2) * a := by ring
      _ = a := by simp [Complex.I_sq]
  rw [hi]
  simp only [Complex.mul_I_re, Complex.mul_I_im]
  ring

private theorem radial_diag {n : ℕ} {q : ℝ → ℝ} {z : Coord n} {dq : ℝ}
    (hq : HasDerivAt q dq (normSq z)) (hα : DifferentiableAt ℝ (radialPrimitive q) z)
    (v : Coord n) :
    extDeriv (radialPrimitive q) z ![v, Complex.I • v] =
      2 * (q (normSq z) * normSq v + dq * Complex.normSq (dot z v)) := by
  rw [radial_eval hq hα]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dot_smul, Complex.mul_I_re,
    Complex.mul_I_im, dot_diag, Complex.ofReal_re, Complex.normSq_apply]
  ring

private noncomputable def radialForm {n : ℕ} (r : ℝ) : TwoForm n :=
  extDeriv (radialPrimitive fun s => slope r s / s)

private theorem radial_smooth {n : ℕ} (r : ℝ) {z : Coord n} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (radialPrimitive (n := n) (fun s => slope r s / s)) z := by
  apply radialPrimitive_smooth
  exact (slope_smooth r).contDiffAt.div contDiffAt_id (sq_pos hz).ne'

private theorem radial_form_pos {n : ℕ} {r : ℝ} (hr : 0 < r) {z : Coord n} (hz : z ≠ 0)
    {v : Coord n} (hv : v ≠ 0) : 0 < radialForm r z ![v, Complex.I • v] := by
  let s := normSq z
  have hs : 0 < s := sq_pos hz
  have hp := slope_pos hr hs
  have hdp := slope_deriv_pos hr hs
  have hq := ((slope_smooth r).differentiable (by simp) s).hasDerivAt.div
    (hasDerivAt_id s) hs.ne'
  change HasDerivAt (fun t => slope r t / t) _ _ at hq
  unfold radialForm
  rw [radial_diag hq ((radial_smooth r hz).differentiableAt (by simp))]
  let P := Complex.normSq (dot z v) / s
  have hP : 0 ≤ P := div_nonneg (Complex.normSq_nonneg _) hs.le
  have hPV : P ≤ normSq v := (div_le_iff₀ hs).2 (by simpa [mul_comm] using dot_bound z v)
  have he : slope r s / s * normSq v +
      ((deriv (slope r) s * id s - slope r s * 1) / (id s) ^ 2) * Complex.normSq (dot z v) =
      slope r s / s * (normSq v - P) + deriv (slope r) s * P := by
    dsimp [P]
    field_simp [hs.ne']
    <;> ring
  change 0 < 2 * (slope r s / s * normSq v +
      ((deriv (slope r) s * id s - slope r s * 1) / (id s) ^ 2) * Complex.normSq (dot z v))
  rw [he]
  apply mul_pos (by norm_num)
  by_cases hzero : P = 0
  · simp [hzero, div_pos hp hs, sq_pos hv]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_pos hp hs).le (sub_nonneg.mpr hPV))
      (mul_pos hdp (lt_of_le_of_ne hP (Ne.symm hzero)))

private noncomputable def flatForm {n : ℕ} : Coord n [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (radialPrimitive fun _ => 1) (0 : Coord n)

private theorem flat_eval {n : ℕ} (z : Coord n) (v : Fin 2 → Coord n) :
    extDeriv (radialPrimitive fun _ => 1) z v = 2 * (dot (v 0) (v 1)).im := by
  rw [radial_eval (hasDerivAt_const (normSq z) (1 : ℝ))
    ((radialPrimitive_smooth contDiffAt_const).differentiableAt (by simp))]
  ring

private theorem flat_Kahler {n : ℕ} :
    IsKahlerForm Set.univ (fun _ : Coord n => flatForm) := by
  refine ⟨contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _
    have hconst : HasFDerivAt (fun _ : Coord n => flatForm) 0 x := hasFDerivAt_const (𝕜 := ℝ) (@flatForm n) x
    rw [extDerivWithin_univ, extDeriv, hconst.fderiv]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coord n) ℝ (n := 2)).map_zero
  · intro x _ u v
    exact radial_type (hasDerivAt_const (normSq (0 : Coord n)) (1 : ℝ))
      ((radialPrimitive_smooth contDiffAt_const).differentiableAt (by simp)) u v
  · intro x _ v hv
    change 0 < extDeriv (radialPrimitive fun _ => 1) (0 : Coord n) ![v, Complex.I • v]
    rw [flat_eval]
    simp [dot_smul, Complex.mul_I_im, dot_diag, sq_pos hv]

private theorem radialKahler {n : ℕ} {r : ℝ} (hr : 0 < r) :
    IsKahlerForm ({0}ᶜ : Set (Coord n)) (radialForm r) := by
  have hs (z : Coord n) (hz : z ∈ ({0}ᶜ : Set (Coord n))) :=
    radial_smooth r (show z ≠ 0 from hz)
  refine ⟨fun z hz => (ext_smooth_closed (hs z hz)).1.contDiffWithinAt, ?_, ?_, ?_⟩
  · intro z hz
    have ho : IsOpen ({0}ᶜ : Set (Coord n)) := isClosed_singleton.isOpen_compl
    rw [extDerivWithin, fderivWithin_of_mem_nhds (ho.mem_nhds hz), ← extDeriv]
    exact (ext_smooth_closed (hs z hz)).2
  · intro z hz u v
    have hq := ((slope_smooth r).differentiable (by simp) (normSq z)).hasDerivAt.div
      (hasDerivAt_id (normSq z)) (sq_pos (show z ≠ 0 from hz)).ne'
    change HasDerivAt (fun s => slope r s / s) _ _ at hq
    exact radial_type hq ((hs z hz).differentiableAt (by simp)) u v
  · intro z hz v hv
    exact radial_form_pos hr (show z ≠ 0 from hz) hv

private theorem radial_neg {n : ℕ} {r : ℝ} (z : Coord n) : radialForm r (-z) = radialForm r z := by
  by_cases hz : z = 0
  · simp [hz]
  have he : normSq (-z) = normSq z := by
    simp [OMA.S_mo_6241.normSq, Complex.normSq_neg]
  have hdot (v : Coord n) : dot (-z) v = -dot z v := by
    rw [← dotCLM_apply, map_neg, ContinuousLinearMap.neg_apply, dotCLM_apply]
  have hq := ((slope_smooth r).differentiable (by simp) (normSq z)).hasDerivAt.div
    (hasDerivAt_id (normSq z)) (sq_pos hz).ne'
  change HasDerivAt (fun s => slope r s / s) _ _ at hq
  ext v
  unfold radialForm
  rw [radial_eval (he.symm ▸ hq) ((radial_smooth r (neg_ne_zero.mpr hz)).differentiableAt (by simp)),
    radial_eval hq ((radial_smooth r hz).differentiableAt (by simp))]
  simp only [he, hdot, Complex.neg_re, Complex.neg_im]
  ring

private theorem radial_outer {n : ℕ} {r : ℝ} (hr : 0 < r) (z : Coord n)
    (hz : 9 * r ^ 2 / 16 ≤ normSq z) : radialForm r z = flatForm := by
  have hsz : r ^ 2 / 2 < normSq z := by nlinarith [mul_pos hr hr]
  have hlarge : ∀ᶠ y : Coord n in 𝓝 z, r ^ 2 / 2 < normSq y :=
    (sq_smooth.continuous.continuousAt (x := z)).tendsto.eventually (eventually_gt_nhds hsz)
  have hEq : radialPrimitive (fun s => slope r s / s) =ᶠ[𝓝 z] radialPrimitive (fun _ => 1) := by
    filter_upwards [hlarge] with y hy
    have hy0 : 0 < normSq y := lt_trans (by positivity) hy
    simp [radialPrimitive, slope_outer hr hy.le, hy0.ne']
  have hd := hEq.extDerivWithin_eq_nhds (s := univ)
  have he : extDeriv (radialPrimitive (fun _ => 1)) z = flatForm := by
    ext v
    rw [flatForm, flat_eval, flat_eval]
  simpa only [extDerivWithin_univ, he, radialForm] using hd

private noncomputable def baseLin {n : ℕ} (i : Fin n) : Coord n →L[ℂ] Coord n :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j

private noncomputable def fiberLin {n : ℕ} (i : Fin n) : Coord n →L[ℂ] Coord n :=
  ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.proj i else 0

private def base {n : ℕ} (i : Fin n) (w : Coord n) : Coord n :=
  Function.update w i 1

private theorem baseLin_apply {n : ℕ} (i j : Fin n) (v : Coord n) :
    baseLin i v j = if j = i then 0 else v j := by
  by_cases h : j = i <;> simp [baseLin, h]

private theorem fiberLin_apply {n : ℕ} (i j : Fin n) (v : Coord n) :
    fiberLin i v j = if j = i then v i else 0 := by
  by_cases h : j = i <;> simp [fiberLin, h]

private theorem base_eq {n : ℕ} (i : Fin n) (w : Coord n) :
    base i w = baseLin i w + Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [base, baseLin_apply]
  · simp [base, baseLin_apply, h, Pi.single_eq_of_ne h]

private theorem base_hasFDerivAt {n : ℕ} (i : Fin n) (w : Coord n) :
    HasFDerivAt (base i) (baseLin i) w := by
  rw [show base i = _ from funext (base_eq i)]
  exact (baseLin i).hasFDerivAt.add_const (Pi.single i 1)

private theorem base_smooth {n : ℕ} (i : Fin n) : ContDiff ℂ ∞ (base i) := by
  rw [show base i = _ from funext (base_eq i)]
  exact (baseLin i).contDiff.add contDiff_const

private theorem fiber_sq {n : ℕ} (i : Fin n) (w : Coord n) :
    normSq (fiberLin i w) = Complex.normSq (w i) := by
  unfold OMA.S_mo_6241.normSq
  simp [fiberLin_apply, apply_ite Complex.normSq]

private theorem base_pos {n : ℕ} (i : Fin n) (w : Coord n) : 0 < normSq (base i w) :=
  sq_pos (fun he => by
    have hi := congrFun he i
    simpa [base] using hi)

private theorem dot_fiber {n : ℕ} (i : Fin n) (w v : Coord n) :
    dot (fiberLin i w) (fiberLin i v) = (starRingEnd ℂ) (w i) * v i := by
  classical
  unfold dot
  simp only [fiberLin_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem dot_add_left {n : ℕ} (a b v : Coord n) :
    dot (a + b) v = dot a v + dot b v := by
  simp only [← dotCLM_apply, map_add, ContinuousLinearMap.add_apply]

private theorem dot_add_right {n : ℕ} (a v w : Coord n) :
    dot a (v + w) = dot a v + dot a w := by
  simp only [← dotCLM_apply, map_add]

private theorem sq_smul {n : ℕ} (c : ℂ) (v : Coord n) :
    normSq (c • v) = Complex.normSq c * normSq v := by
  simp [OMA.S_mo_6241.normSq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum]

-- Split a chart point into an affine base and a fiber. The cover squares the fiber,
-- while down maps the unsquared fiber and base back to the original coordinates.
private noncomputable def cover {n : ℕ} (i : Fin n) (w : Coord n) : Coord n :=
  Function.update w i (w i ^ 2)

private noncomputable def down {n : ℕ} (i : Fin n) (w : Coord n) : Coord n :=
  w i • base i w

private noncomputable def coverD {n : ℕ} (i : Fin n) (w : Coord n) : Coord n →L[ℂ] Coord n :=
  baseLin i + (2 * w i) • fiberLin i

private noncomputable def downD {n : ℕ} (i : Fin n) (w : Coord n) : Coord n →L[ℂ] Coord n :=
  w i • baseLin i + (ContinuousLinearMap.proj i).smulRight (base i w)

private theorem cover_apply {n : ℕ} (i j : Fin n) (w : Coord n) :
    cover i w j = if j = i then w i ^ 2 else w j := by
  simp [cover, Function.update_apply]

private theorem coverD_apply {n : ℕ} (i j : Fin n) (w v : Coord n) :
    coverD i w v j = if j = i then 2 * w i * v i else v j := by
  by_cases h : j = i <;> simp [coverD, baseLin_apply, fiberLin_apply, h, smul_eq_mul]

private theorem downD_apply {n : ℕ} (i j : Fin n) (w v : Coord n) :
    downD i w v j = w i * (baseLin i v j) + v i * (base i w j) := by
  simp [downD, smul_eq_mul]

private theorem cover_hasFDerivAt {n : ℕ} (i : Fin n) (w : Coord n) :
    HasFDerivAt (cover i) (coverD i w) w := by
  have he : cover i = fun v => baseLin i v + (v i) • fiberLin i v := by
    funext v j
    by_cases h : j = i
    · simp [cover_apply, baseLin_apply, fiberLin_apply, h, pow_two, smul_eq_mul]
    · simp [cover_apply, baseLin_apply, fiberLin_apply, h]
  have hd := (baseLin i).hasFDerivAt.add
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt).smul
      (fiberLin i).hasFDerivAt (x := w))
  change HasFDerivAt (fun v : Coord n => baseLin i v + (v i) • fiberLin i v) _ w at hd
  have hD : coverD i w =
      baseLin i + (w i • fiberLin i + (ContinuousLinearMap.proj i).smulRight (fiberLin i w)) := by
    ext v j
    by_cases h : j = i
    · simp [coverD_apply, baseLin_apply, fiberLin_apply, h, smul_eq_mul, two_mul]
      ring
    · simp [coverD_apply, baseLin_apply, fiberLin_apply, h]
  rw [he, hD]
  exact hd

private theorem down_hasFDerivAt {n : ℕ} (i : Fin n) (w : Coord n) :
    HasFDerivAt (down i) (downD i w) w :=
  (ContinuousLinearMap.proj i).hasFDerivAt.smul (base_hasFDerivAt i w)

private theorem down_smooth {n : ℕ} (i : Fin n) : ContDiff ℂ ∞ (down i) :=
  (contDiff_apply ℂ ℂ i).smul (base_smooth i)

private theorem cover_smooth {n : ℕ} (i : Fin n) : ContDiff ℂ ∞ (cover i) := by
  apply contDiff_pi.2
  intro j
  by_cases h : j = i
  · simp only [cover_apply, h, if_true]
    fun_prop
  · simpa only [cover_apply, h, if_false] using (contDiff_apply ℂ ℂ j)

private theorem cover_base {n : ℕ} (i : Fin n) (w : Coord n) :
    base i (cover i w) = base i w := by
  funext j
  by_cases h : j = i <;> simp [base, cover_apply, h]

private theorem chart_down {n : ℕ} (i : Fin n) {w : Coord n} (hw : w i ≠ 0) :
    quotientChart 0 i (down i w) = cover i w := by
  funext j
  by_cases h : j = i
  · subst j
    simp [quotientChart, cover, down, base]
  · simp [quotientChart, cover, down, base, h, smul_eq_mul, hw]

private theorem coverD_inj {n : ℕ} (i : Fin n) {w : Coord n} (hw : w i ≠ 0) :
    Function.Injective (coverD i w) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  funext j
  have hj := congrFun hv j
  by_cases h : j = i
  · subst j
    simpa [coverD_apply, hw] using hj
  · simpa [coverD_apply, h] using hj

private theorem downD_inj {n : ℕ} (i : Fin n) {w : Coord n} (hw : w i ≠ 0) :
    Function.Injective (downD i w) := by
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  have hvi : v i = 0 := by
    simpa [downD_apply, baseLin_apply, base] using congrFun hv i
  funext j
  by_cases h : j = i
  · simpa [h] using hvi
  · simpa [downD_apply, baseLin_apply, h, hvi, hw] using congrFun hv j

private noncomputable def chartRadius {n : ℕ} (i : Fin n) (w : Coord n) : ℝ :=
  ‖w i‖ * normSq (base i w)

private theorem chartRadius_continuous {n : ℕ} (i : Fin n) : Continuous (chartRadius i) :=
  (continuous_apply i).norm.mul (sq_smooth.continuous.comp (base_smooth i).continuous)

private theorem chartRadius_cover {n : ℕ} (i : Fin n) (w : Coord n) :
    chartRadius i (cover i w) = normSq (down i w) := by
  simp [chartRadius, cover_apply, cover_base, down, sq_smul, norm_pow,
    Complex.normSq_eq_norm_sq]

private theorem chartDomain_open {n : ℕ} (i : Fin n) (r : ℝ) :
    IsOpen (blowupChartDomain i r) :=
  isOpen_lt (chartRadius_continuous i) continuous_const

private noncomputable def baseWeight {n : ℕ} (r : ℝ) (i : Fin n) (w : Coord n) : ℝ :=
  slope r (chartRadius i w) / normSq (base i w)

private noncomputable def fiberWeight {n : ℕ} (r : ℝ) (i : Fin n) (w : Coord n) : ℝ :=
  if w i = 0 then normSq (base i w) ^ 2 / (16 * r ^ 2)
  else (slope r (chartRadius i w) - r ^ 2 / 16) / (2 * normSq (fiberLin i w))

private noncomputable def baseWeightInner {n : ℕ} (r : ℝ) (i : Fin n) (w : Coord n) : ℝ :=
  (r ^ 2 / 16 + normSq (fiberLin i w) * normSq (base i w) ^ 2 / (8 * r ^ 2)) /
    normSq (base i w)

private theorem weights_inner {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n) (w : Coord n)
    (hw : chartRadius i w ≤ r ^ 2 / 4) :
    baseWeight r i w = baseWeightInner r i w ∧
      fiberWeight r i w = normSq (base i w) ^ 2 / (16 * r ^ 2) := by
  have hsq : chartRadius i w ^ 2 =
      normSq (fiberLin i w) * normSq (base i w) ^ 2 := by
    rw [chartRadius, mul_pow, fiber_sq, Complex.normSq_eq_norm_sq]
  constructor
  · simp only [baseWeight, baseWeightInner, slope_inner hr hw, innerSlope, hsq]
  · by_cases h : w i = 0
    · simp [fiberWeight, h]
    · have hF : normSq (fiberLin i w) ≠ 0 := by
        rw [fiber_sq]
        exact Complex.normSq_pos.mpr h |>.ne'
      simp only [fiberWeight, h, if_false, slope_inner hr hw, innerSlope, hsq, add_sub_cancel_left]
      field_simp [hr.ne', hF]
      <;> ring

private noncomputable def weightedTheta {n : ℕ} (q : Coord n → ℝ) (a : Coord n → Coord n)
    (D : Coord n →L[ℂ] Coord n) (w : Coord n) : Coord n [⋀^Fin 1]→L[ℝ] ℝ :=
  oneFormCLM n (q w • (theta (a w)).comp (D.restrictScalars ℝ))

private theorem weightedTheta_apply {n : ℕ} (q : Coord n → ℝ) (a : Coord n → Coord n)
    (D : Coord n →L[ℂ] Coord n) (w : Coord n) (v : Fin 1 → Coord n) :
    weightedTheta q a D w v = q w * (dot (a w) (D (v 0))).im := rfl

private theorem weightedTheta_smooth {n : ℕ} {q : Coord n → ℝ} {a : Coord n → Coord n}
    {D : Coord n →L[ℂ] Coord n} {w : Coord n} (hq : ContDiffAt ℝ ∞ q w)
    (ha : ContDiffAt ℂ ∞ a w) : ContDiffAt ℝ ∞ (weightedTheta q a D) w := by
  let hc := (ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip (D.restrictScalars ℝ)
  have hh : ContDiffAt ℝ ∞
      (fun y => (theta (a y)).comp (D.restrictScalars ℝ)) w := by
    have hs := hc.contDiff.contDiffAt.comp w
      (theta_smooth.contDiffAt.comp w (ha.restrict_scalars ℝ))
    have he : (fun y => (theta (a y)).comp (D.restrictScalars ℝ)) = hc ∘ theta ∘ a := by
      funext y
      ext v
      simp [hc]
    rw [he]
    exact hs
  exact (oneFormCLM n).contDiff.contDiffAt.comp w (hq.smul hh)

private theorem weightedTheta_eval {n : ℕ} {q : Coord n → ℝ} {a : Coord n → Coord n}
    {D : Coord n →L[ℂ] Coord n} {L : Coord n →L[ℝ] ℝ} {w : Coord n}
    (hq : HasFDerivAt q L w) (ha : HasFDerivAt a D w)
    (hη : DifferentiableAt ℝ (weightedTheta q a D) w) (v : Fin 2 → Coord n) :
    extDeriv (weightedTheta q a D) w v =
      2 * q w * (dot (D (v 0)) (D (v 1))).im +
      L (v 0) * (dot (a w) (D (v 1))).im - L (v 1) * (dot (a w) (D (v 0))).im := by
  have he (u v : Coord n) :
      fderiv ℝ (fun y => weightedTheta q a D y ![v]) w u =
        q w * (dot (D u) (D v)).im + L u * (dot (a w) (D v)).im := by
    have h := hq.mul ((theta_hasFDerivAt (a w) (D v)).comp w (ha.restrictScalars ℝ))
    change HasFDerivAt (fun y => q y * theta (a y) (D v)) _ w at h
    simp only [weightedTheta_apply, Matrix.cons_val_zero, ← theta_apply, h.fderiv]
    simp [theta_apply, dotCLM_apply, add_comm, mul_comm]
  rw [extOne_eval hη, he, he, dot_swap (D (v 0)) (D (v 1)), Complex.conj_im]
  ring

private noncomputable def chartPrimitive {n : ℕ} (r : ℝ) (i : Fin n) (w : Coord n) :
    Coord n [⋀^Fin 1]→L[ℝ] ℝ :=
  weightedTheta (baseWeight r i) (base i) (baseLin i) w +
    weightedTheta (fiberWeight r i) (fiberLin i) (fiberLin i) w

-- Near the exceptional divisor both weights are smooth functions of squared norms.
private noncomputable def chartPrimitiveInner {n : ℕ} (r : ℝ) (i : Fin n) (w : Coord n) :
    Coord n [⋀^Fin 1]→L[ℝ] ℝ :=
  weightedTheta (baseWeightInner r i) (base i) (baseLin i) w +
    weightedTheta (fun z => normSq (base i z) ^ 2 / (16 * r ^ 2))
      (fiberLin i) (fiberLin i) w

private theorem baseSq_smooth {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun w => normSq (base i w)) :=
  sq_smooth.comp ((base_smooth i).restrict_scalars ℝ)

private theorem fiberSq_smooth {n : ℕ} (i : Fin n) :
    ContDiff ℝ ∞ (fun w => normSq (fiberLin i w)) :=
  sq_smooth.comp ((fiberLin i).restrictScalars ℝ).contDiff

private theorem chartPrimitive_inner_smooth {n : ℕ} (r : ℝ) (i : Fin n) (w : Coord n) :
    ContDiffAt ℝ ∞ (chartPrimitiveInner r i) w := by
  have hb := (baseSq_smooth i).contDiffAt (x := w)
  have hf := (fiberSq_smooth i).contDiffAt (x := w)
  have hq : ContDiffAt ℝ ∞ (baseWeightInner r i) w := by
    unfold baseWeightInner
    exact (contDiffAt_const.add ((hf.mul (hb.pow 2)).div_const _)).div hb (base_pos i w).ne'
  exact (weightedTheta_smooth hq (base_smooth i).contDiffAt).add
    (weightedTheta_smooth ((hb.pow 2).div_const _) (fiberLin i).contDiff.contDiffAt)

private theorem chartPrimitive_eventually_inner {n : ℕ} {r : ℝ} (hr : 0 < r)
    (i : Fin n) {w : Coord n} (hw : w i = 0) :
    chartPrimitive r i =ᶠ[𝓝 w] chartPrimitiveInner r i := by
  have h0 : chartRadius i w < r ^ 2 / 4 := by simp [chartRadius, hw, hr]
  filter_upwards [(chartRadius_continuous i).continuousAt.tendsto.eventually
    (eventually_lt_nhds h0)] with z hz
  obtain ⟨hb, hf⟩ := weights_inner hr i z hz.le
  simp only [chartPrimitive, chartPrimitiveInner, weightedTheta, hb, hf]

private theorem chartPrimitive_smooth {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n) (w : Coord n) :
    ContDiffAt ℝ ∞ (chartPrimitive r i) w := by
  by_cases hw : w i = 0
  · exact (chartPrimitive_inner_smooth r i w).congr_of_eventuallyEq
      (chartPrimitive_eventually_inner hr i hw)
  have hrad : ContDiffAt ℝ ∞ (chartRadius i) w := by
    exact ((contDiff_apply ℝ ℂ i).contDiffAt.norm ℂ hw).mul (baseSq_smooth i).contDiffAt
  have hs := (slope_smooth r).contDiffAt.comp w hrad
  have hb : ContDiffAt ℝ ∞ (baseWeight r i) w :=
    hs.div (baseSq_smooth i).contDiffAt (base_pos i w).ne'
  have hf : ContDiffAt ℝ ∞ (fiberWeight r i) w := by
    have hs' : ContDiffAt ℝ ∞
        (fun z => (slope r (chartRadius i z) - r ^ 2 / 16) / (2 * normSq (fiberLin i z))) w := by
      exact (hs.sub contDiffAt_const).div
        (contDiffAt_const.mul (fiberSq_smooth i).contDiffAt)
        (by rw [fiber_sq]; exact mul_ne_zero (by norm_num) (Complex.normSq_pos.mpr hw).ne')
    apply hs'.congr_of_eventuallyEq
    filter_upwards [(continuous_apply i).continuousAt.eventually_ne hw] with z hz
    simp [fiberWeight, hz]
  exact (weightedTheta_smooth hb (base_smooth i).contDiffAt).add
    (weightedTheta_smooth hf (fiberLin i).contDiff.contDiffAt)

private noncomputable def localChartForm {n : ℕ} (r : ℝ) (i : Fin n) : TwoForm n :=
  extDeriv (chartPrimitive r i)

private theorem restrict_eval {n : ℕ} (D : Coord n →L[ℂ] Coord n) (v : Coord n) :
    D.restrictScalars ℝ v = D v := rfl

private noncomputable def angular {n : ℕ} (i : Fin n) (w : Coord n) :
    Coord n [⋀^Fin 1]→L[ℝ] ℝ :=
  weightedTheta (fun y => (normSq (fiberLin i y))⁻¹) (fiberLin i) (fiberLin i) w

private theorem angular_smooth {n : ℕ} (i : Fin n) {w : Coord n} (hw : w i ≠ 0) :
    ContDiffAt ℝ ∞ (angular i) w :=
  weightedTheta_smooth ((fiberSq_smooth i).contDiffAt.inv (by
    rw [fiber_sq]; exact (Complex.normSq_pos.mpr hw).ne')) (fiberLin i).contDiff.contDiffAt

private theorem angular_closed {n : ℕ} (i : Fin n) {w : Coord n} (hw : w i ≠ 0) :
    extDeriv (angular i) w = 0 := by
  obtain ⟨L, hL, hLe⟩ := sq_hasFDerivAt (fiberLin i w)
  have hF : normSq (fiberLin i w) ≠ 0 := by
    rw [fiber_sq]
    exact (Complex.normSq_pos.mpr hw).ne'
  have hd := (hasDerivAt_inv hF).comp_hasFDerivAt w
    (hL.comp w ((fiberLin i).restrictScalars ℝ).hasFDerivAt)
  change HasFDerivAt (fun y => (normSq (fiberLin i y))⁻¹) _ w at hd
  ext v
  unfold angular
  rw [weightedTheta_eval hd (fiberLin i).hasFDerivAt
    ((angular_smooth i hw).differentiableAt (by simp))]
  change _ = (0 : ℝ)
  simp only [ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, restrict_eval, hLe,
    dot_fiber, fiber_sq, smul_eq_mul]
  have ht : Complex.normSq (w i) ≠ 0 := (Complex.normSq_pos.mpr hw).ne'
  field_simp [ht]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

private theorem down_dot {n : ℕ} (i : Fin n) (w v : Coord n) :
    (dot (down i w) (downD i w v)).im =
      Complex.normSq (w i) * (dot (base i w) (baseLin i v)).im +
      normSq (base i w) * ((starRingEnd ℂ) (w i) * v i).im := by
  have hd : downD i w v = w i • baseLin i v + v i • base i w := by
    funext j
    exact downD_apply i j w v
  rw [down, hd, dot_smul_left, dot_add_right, dot_smul, dot_smul, dot_diag]
  have he : (starRingEnd ℂ) (w i) * w i = (Complex.normSq (w i) : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm
  have h : (starRingEnd ℂ) (w i) *
      (dot (base i w) (baseLin i v) * w i + (normSq (base i w) : ℂ) * v i) =
      ((starRingEnd ℂ) (w i) * w i) * dot (base i w) (baseLin i v) +
      (normSq (base i w) : ℂ) * ((starRingEnd ℂ) (w i) * v i) := by ring
  rw [h, he]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem cover_fiber_dot {n : ℕ} (i : Fin n) (w v : Coord n) :
    (dot (fiberLin i (cover i w)) (fiberLin i (coverD i w v))).im =
      2 * Complex.normSq (w i) * ((starRingEnd ℂ) (w i) * v i).im := by
  rw [dot_fiber, cover_apply, coverD_apply]
  simp only [if_true, pow_two, map_mul]
  have he : (starRingEnd ℂ) (w i) * (starRingEnd ℂ) (w i) * (2 * w i * v i) =
      (2 * (Complex.normSq (w i) : ℂ)) * ((starRingEnd ℂ) (w i) * v i) := by
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [he]
  simp [Complex.mul_im]

private theorem cover_baseLin {n : ℕ} (i : Fin n) (w v : Coord n) :
    baseLin i (coverD i w v) = baseLin i v := by
  funext j
  by_cases h : j = i <;> simp [baseLin_apply, coverD_apply, h]

-- Away from the divisor the pulled-back primitives differ by a closed angular form.
private theorem primitive_match {n : ℕ} {r : ℝ} (i : Fin n) {w : Coord n} (hw : w i ≠ 0) :
    (chartPrimitive r i (cover i w)).compContinuousLinearMap ((coverD i w).restrictScalars ℝ) =
      (radialPrimitive (fun s => slope r s / s) (down i w)).compContinuousLinearMap
        ((downD i w).restrictScalars ℝ) - (r ^ 2 / 16) • angular i w := by
  ext v
  have hcv : cover i w i = w i ^ 2 := by simp [cover_apply]
  have hcv' : cover i w i ≠ 0 := hcv.symm ▸ pow_ne_zero _ hw
  have hA := (base_pos i w).ne'
  have hF := (Complex.normSq_pos.mpr hw).ne'
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
    chartPrimitive, radialPrimitive, angular, ContinuousAlternatingMap.add_apply,
    weightedTheta_apply, oneFormCLM_apply, ContinuousLinearMap.smul_apply, theta_apply,
    Function.comp_apply, restrict_eval, smul_eq_mul]
  rw [cover_baseLin, cover_base, cover_fiber_dot, down_dot, dot_fiber]
  rw [baseWeight, fiberWeight, if_neg hcv', chartRadius_cover, cover_base, fiber_sq, fiber_sq, hcv]
  rw [pow_two (w i), Complex.normSq_mul]
  rw [show normSq (down i w) = Complex.normSq (w i) * normSq (base i w) from sq_smul _ _]
  field_simp [hF, hA]
  <;> ring

private theorem smoothOrderTwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
  norm_num [minSmoothness]
  exact WithTop.coe_le_coe.mpr (by exact le_top)

private theorem forms_match_cover {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n)
    {w : Coord n} (hw : w i ≠ 0) :
    (localChartForm r i (cover i w)).compContinuousLinearMap ((coverD i w).restrictScalars ℝ) =
      (radialForm r (down i w)).compContinuousLinearMap ((downD i w).restrictScalars ℝ) := by
  let cp := fun y : Coord n => (chartPrimitive r i (cover i y)).compContinuousLinearMap
    (fderiv ℝ (cover i) y)
  let dp := fun y : Coord n => (radialPrimitive (fun s => slope r s / s) (down i y)).compContinuousLinearMap
    (fderiv ℝ (down i) y)
  have hEq : cp =ᶠ[𝓝 w] (fun y => dp y - (r ^ 2 / 16) • angular i y) := by
    filter_upwards [(continuous_apply i).continuousAt.eventually_ne hw] with y hy
    simpa only [cp, dp, ((cover_hasFDerivAt i y).restrictScalars ℝ).fderiv,
      ((down_hasFDerivAt i y).restrictScalars ℝ).fderiv] using primitive_match (r := r) i hy
  have hDown : down i w ≠ 0 := by
    intro hh
    exact hw (by simpa [down, base] using congrFun hh i)
  have hc := extDeriv_pullback
    ((chartPrimitive_smooth hr i (cover i w)).differentiableAt (by simp))
    (((cover_smooth i).restrict_scalars ℝ).contDiffAt (x := w)) smoothOrderTwo
  have hd := extDeriv_pullback ((radial_smooth r hDown).differentiableAt (by simp))
    (((down_smooth i).restrict_scalars ℝ).contDiffAt (x := w)) smoothOrderTwo
  have hdp : DifferentiableAt ℝ dp w := by
    -- Pullback by a smooth map preserves smoothness of one-forms.
    let a := fun y : Coord n => (slope r (normSq (down i y)) / normSq (down i y)) • theta (down i y)
    let d := fun y : Coord n => fderiv ℝ (down i) y
    have he : dp = fun y => oneFormCLM n ((a y).comp (d y)) := by
      funext y
      ext v
      rfl
    have ha : DifferentiableAt ℝ a w := by
      have h₁ := ((slope_smooth r).contDiffAt.div contDiffAt_id (sq_pos hDown).ne').comp
        w (sq_smooth.contDiffAt.comp w ((down_smooth i).restrict_scalars ℝ).contDiffAt)
      exact (h₁.smul (theta_smooth.contDiffAt.comp w
        ((down_smooth i).restrict_scalars ℝ).contDiffAt)).differentiableAt (by simp)
    have hD : DifferentiableAt ℝ d w := by
      have hh := ((down_smooth i).restrict_scalars ℝ).contDiffAt (x := w)
      have horder : (∞ : ℕ∞ω) + 1 ≤ ∞ := by
        change (↑(⊤ : ℕ∞) : ℕ∞ω) + ↑(1 : ℕ∞) ≤ ↑(⊤ : ℕ∞)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top
      exact (hh.fderiv_right horder).differentiableAt (by simp)
    rw [he]
    exact (oneFormCLM n).differentiableAt.comp w
      (ha.hasFDerivAt.clm_comp hD.hasFDerivAt).differentiableAt
  have h := hEq.extDerivWithin_eq_nhds (s := univ)
  rw [extDerivWithin_univ, extDerivWithin_univ] at h
  have hsub : extDeriv (fun y => dp y - (r ^ 2 / 16) • angular i y) w =
      extDeriv dp w := by
    let k : ℝ := -(r ^ 2 / 16)
    have hfun : (fun y => dp y - (r ^ 2 / 16) • angular i y) = fun y => dp y + k • angular i y := by
      funext y
      rw [sub_eq_add_neg]
      congr 1
      exact (neg_smul (r ^ 2 / 16) (angular i y)).symm
    rw [hfun, extDeriv_fun_add hdp ((angular_smooth i hw).const_smul k |>.differentiableAt (by simp))]
    have hk : extDeriv (fun y => k • angular i y) w = 0 := by
      change extDeriv (k • angular i) w = 0
      rw [extDeriv_fun_smul, angular_closed i hw, smul_zero]
    rw [hk, add_zero]
  rw [hsub] at h
  change extDeriv _ w = _ at hc hd
  rw [show extDeriv cp w = _ from hc, show extDeriv dp w = _ from hd] at h
  simpa only [localChartForm, radialForm, ((cover_hasFDerivAt i w).restrictScalars ℝ).fderiv,
    ((down_hasFDerivAt i w).restrictScalars ℝ).fderiv] using h


-- At a zero fiber the exterior derivative splits into a base term and a fiber term.
private theorem exceptional_eval {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n)
    {w : Coord n} (hw : w i = 0) (v : Fin 2 → Coord n) :
    localChartForm r i w v =
      2 * (r ^ 2 / 16 / normSq (base i w)) * (dot (baseLin i (v 0)) (baseLin i (v 1))).im -
      (2 * (r ^ 2 / 16) / normSq (base i w) ^ 2) *
        ((dot (base i w) (baseLin i (v 0))).re * (dot (base i w) (baseLin i (v 1))).im -
          (dot (base i w) (baseLin i (v 1))).re * (dot (base i w) (baseLin i (v 0))).im) +
      2 * (normSq (base i w) ^ 2 / (16 * r ^ 2)) *
        (dot (fiberLin i (v 0)) (fiberLin i (v 1))).im := by
  have hF0 : fiberLin i w = 0 := by
    funext j
    simp [fiberLin_apply, hw]
  have hF0sq : normSq (fiberLin i w) = 0 := by simp [fiber_sq, hw]
  obtain ⟨F, hF, hFval⟩ := sq_hasFDerivAt (fiberLin i w)
  have hFder := hF.comp w ((fiberLin i).restrictScalars ℝ).hasFDerivAt
  have hFder0 : F.comp ((fiberLin i).restrictScalars ℝ) = 0 := by
    ext u
    simp [hFval, hF0, ← dotCLM_apply]
  rw [hFder0] at hFder
  have hFzero : HasFDerivAt (fun y => normSq (fiberLin i y)) 0 w := hFder
  obtain ⟨L, hL, hLval⟩ := sq_hasFDerivAt (base i w)
  have hB := hL.comp w ((base_hasFDerivAt i w).restrictScalars ℝ)
  change HasFDerivAt (fun y => normSq (base i y)) _ w at hB
  have hConst (c : ℝ) : HasFDerivAt (fun _ : Coord n => c) (0 : Coord n →L[ℝ] ℝ) w :=
    hasFDerivAt_const (𝕜 := ℝ) c w
  have hNumRaw := (hConst (r ^ 2 / 16)).add
    ((hFzero.mul (hB.pow 2)).mul (hConst ((8 * r ^ 2)⁻¹)))
  change HasFDerivAt (fun y => r ^ 2 / 16 +
    normSq (fiberLin i y) * normSq (base i y) ^ 2 * (8 * r ^ 2)⁻¹) _ w at hNumRaw
  have hNum : HasFDerivAt (𝕜 := ℝ) (fun y => r ^ 2 / 16 +
      normSq (fiberLin i y) * normSq (base i y) ^ 2 / (8 * r ^ 2)) 0 w := by
    simpa [div_eq_mul_inv, hF0sq] using hNumRaw
  have hInv := (hasDerivAt_inv (base_pos i w).ne').comp_hasFDerivAt w hB
  change HasFDerivAt (fun y => (normSq (base i y))⁻¹) _ w at hInv
  have hQraw := hNum.mul hInv
  change HasFDerivAt (fun y => (r ^ 2 / 16 +
    normSq (fiberLin i y) * normSq (base i y) ^ 2 / (8 * r ^ 2)) *
    (normSq (base i y))⁻¹) _ w at hQraw
  rw [show (fun y => (r ^ 2 / 16 +
    normSq (fiberLin i y) * normSq (base i y) ^ 2 / (8 * r ^ 2)) *
    (normSq (base i y))⁻¹) = baseWeightInner r i from by
      funext y
      exact (div_eq_mul_inv _ _).symm] at hQraw
  have hQ := hQraw
  have hFiberDer := (hB.pow 2).mul (hConst ((16 * r ^ 2)⁻¹))
  change HasFDerivAt (fun y => normSq (base i y) ^ 2 * (16 * r ^ 2)⁻¹) _ w at hFiberDer
  rw [show (fun y => normSq (base i y) ^ 2 * (16 * r ^ 2)⁻¹) =
      (fun y => normSq (base i y) ^ 2 / (16 * r ^ 2)) from by
        funext y
        exact (div_eq_mul_inv _ _).symm] at hFiberDer
  have hQval (u : Coord n) :
      fderiv ℝ (baseWeightInner r i) w u =
        -(2 * (r ^ 2 / 16) / normSq (base i w) ^ 2) * (dot (base i w) (baseLin i u)).re := by
    rw [hQ.fderiv]
    simp [hF0sq, hLval, restrict_eval]
    ring
  have hbs := (baseSq_smooth i).contDiffAt (x := w)
  have hfs := (fiberSq_smooth i).contDiffAt (x := w)
  have hQsm : ContDiffAt ℝ ∞ (baseWeightInner r i) w := by
    unfold baseWeightInner
    exact (contDiffAt_const.add ((hfs.mul (hbs.pow 2)).div_const _)).div hbs (base_pos i w).ne'
  have hBase := (weightedTheta_smooth (D := baseLin i) hQsm
    (base_smooth i).contDiffAt).differentiableAt (by simp)
  have hFiber := (weightedTheta_smooth (D := fiberLin i) ((hbs.pow 2).div_const (16 * r ^ 2))
    (fiberLin i).contDiff.contDiffAt).differentiableAt (by simp)
  have hEq := (chartPrimitive_eventually_inner hr i hw).extDerivWithin_eq_nhds (s := univ)
  rw [extDerivWithin_univ, extDerivWithin_univ] at hEq
  rw [localChartForm, hEq]
  unfold chartPrimitiveInner
  rw [extDeriv_fun_add hBase hFiber, ContinuousAlternatingMap.add_apply, weightedTheta_eval hQ.differentiableAt.hasFDerivAt
      (base_hasFDerivAt i w) hBase v, weightedTheta_eval hFiberDer
      (fiberLin i).hasFDerivAt hFiber v]
  simp only [hQval, baseWeightInner, hF0sq]
  simp [hF0, ← dotCLM_apply] <;>
    simp only [dotCLM_apply] <;> ring

private theorem dot_I_both {n : ℕ} (u v : Coord n) :
    dot (Complex.I • u) (Complex.I • v) = dot u v := by
  rw [dot_smul, dot_smul_left, Complex.conj_I]
  calc
    -Complex.I * dot u v * Complex.I = -(Complex.I ^ 2) * dot u v := by ring
    _ = dot u v := by simp [Complex.I_sq]

private theorem exceptional_type {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n)
    {w : Coord n} (hw : w i = 0) (u v : Coord n) :
    localChartForm r i w ![Complex.I • u, Complex.I • v] = localChartForm r i w ![u, v] := by
  rw [exceptional_eval hr i hw, exceptional_eval hr i hw]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, dot_I_both]
  simp only [dot_smul, Complex.mul_I_re, Complex.mul_I_im]
  ring

private theorem baseSq_split {n : ℕ} (i : Fin n) (w : Coord n) :
    normSq (base i w) = normSq (baseLin i w) + 1 := by
  have h (j : Fin n) : Complex.normSq (base i w j) =
      Complex.normSq (baseLin i w j) + (if j = i then 1 else 0) := by
    by_cases hj : j = i <;> simp [base, baseLin_apply, hj]
  simp only [OMA.S_mo_6241.normSq, h, Finset.sum_add_distrib]
  simp

private theorem baseDot_split {n : ℕ} (i : Fin n) (w v : Coord n) :
    dot (base i w) (baseLin i v) = dot (baseLin i w) (baseLin i v) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [base, baseLin_apply, hj]

private theorem exceptional_pos {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n)
    {w : Coord n} (hw : w i = 0) (v : Coord n) (hv : v ≠ 0) :
    0 < localChartForm r i w ![v, Complex.I • v] := by
  let A := normSq (base i w)
  let B := normSq (baseLin i v)
  let F := normSq (fiberLin i v)
  let T := Complex.normSq (dot (base i w) (baseLin i v))
  have hA : 0 < A := base_pos i w
  have hB : 0 ≤ B := sq_nonneg' _
  have hF : 0 ≤ F := sq_nonneg' _
  have hT : T ≤ (A - 1) * B := by
    dsimp [T, A, B]
    rw [baseDot_split, baseSq_split, add_sub_cancel_right]
    exact dot_bound _ _
  have hs : 0 < (r ^ 2 / 16) / (A ^ 2) := by positivity
  have hf : 0 < A ^ 2 / (16 * r ^ 2) := by positivity
  have hSum : 0 < B + F := by
    by_cases h : baseLin i v = 0
    · have h' : fiberLin i v ≠ 0 := by
        intro hz
        apply hv
        funext j
        by_cases hj : j = i
        · simpa [fiberLin_apply, hj] using congrFun hz j
        · simpa [baseLin_apply, hj] using congrFun h j
      exact add_pos_of_nonneg_of_pos hB (sq_pos h')
    · exact add_pos_of_pos_of_nonneg (sq_pos h) hF
  have hexpr : localChartForm r i w ![v, Complex.I • v] =
      2 * ((r ^ 2 / 16) / A ^ 2 * (A * B - T) + (A ^ 2 / (16 * r ^ 2)) * F) := by
    rw [exceptional_eval hr i hw]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul, dot_smul,
      Complex.mul_I_re, Complex.mul_I_im, dot_diag, Complex.ofReal_re]
    dsimp only [A, B, F, T]
    rw [Complex.normSq_apply]
    field_simp [hA.ne', hr.ne']
    <;> ring
  rw [hexpr]
  apply mul_pos (by norm_num)
  have hAB : B ≤ A * B - T := by linarith
  calc
    0 < (r ^ 2 / 16) / A ^ 2 * B + A ^ 2 / (16 * r ^ 2) * F := by
      by_cases hz : B = 0
      · have : 0 < F := by linarith
        simpa [hz] using mul_pos hf this
      · exact add_pos_of_pos_of_nonneg (mul_pos hs (lt_of_le_of_ne hB (Ne.symm hz)))
          (mul_nonneg hf.le hF)
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hAB hs.le) le_rfl

private theorem down_ne_zero {n : ℕ} (i : Fin n) {w : Coord n} (hw : w i ≠ 0) :
    down i w ≠ 0 := by
  intro hh
  exact hw (by simpa [down, base] using congrFun hh i)

private theorem radial_type_form {n : ℕ} (r : ℝ) {z : Coord n} (hz : z ≠ 0) (u v : Coord n) :
    radialForm r z ![Complex.I • u, Complex.I • v] = radialForm r z ![u, v] := by
  have hq := ((slope_smooth r).differentiable (by simp) (normSq z)).hasDerivAt.div
    (hasDerivAt_id (normSq z)) (sq_pos hz).ne'
  change HasDerivAt (fun s => slope r s / s) _ _ at hq
  exact radial_type hq ((radial_smooth r hz).differentiableAt (by simp)) u v

private theorem chart_regular_point {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n)
    {w : Coord n} (hw : w i ≠ 0) :
    (∀ u v : Coord n, localChartForm r i w ![Complex.I • u, Complex.I • v] =
      localChartForm r i w ![u, v]) ∧
    (∀ v : Coord n, v ≠ 0 → 0 < localChartForm r i w ![v, Complex.I • v]) := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (w i) (n := 2) (by norm_num)
  have ht' : t ≠ 0 := by
    intro h
    exact hw (by simpa [h] using ht.symm)
  let y := Function.update w i t
  have hy : y i ≠ 0 := by simpa [y] using ht'
  have hc : cover i y = w := by
    funext j
    by_cases hj : j = i <;> simp [cover_apply, y, hj, ht]
  have hinj := coverD_inj i hy
  have hsurj := (LinearMap.injective_iff_surjective (f := (coverD i y).toLinearMap)).1 hinj
  have hdown := downD_inj i hy
  have hmatch (v : Fin 2 → Coord n) :
      localChartForm r i w (fun k => coverD i y (v k)) =
        radialForm r (down i y) (fun k => downD i y (v k)) := by
    have h := congrArg (fun e : Coord n [⋀^Fin 2]→L[ℝ] ℝ => e v) (forms_match_cover hr i hy)
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      restrict_eval, hc] using h
  have he (D : Coord n →L[ℂ] Coord n) (a b : Coord n) :
      (fun k => D (![a, b] k)) = ![D a, D b] := by
    funext k
    fin_cases k <;> rfl
  have hpair (a b : Coord n) :
      localChartForm r i w ![coverD i y a, coverD i y b] =
        radialForm r (down i y) ![downD i y a, downD i y b] := by
    simpa only [he] using hmatch ![a, b]
  constructor
  · intro u v
    obtain ⟨a, ha⟩ := hsurj u
    obtain ⟨b, hb⟩ := hsurj v
    change coverD i y a = u at ha
    change coverD i y b = v at hb
    rw [← ha, ← hb, ← map_smul, ← map_smul, hpair, hpair, map_smul, map_smul]
    exact radial_type_form r (down_ne_zero i hy) _ _
  · intro v hv
    obtain ⟨a, ha⟩ := hsurj v
    change coverD i y a = v at ha
    have ha0 : a ≠ 0 := fun h => hv (by simpa [h] using ha.symm)
    have hd0 : downD i y a ≠ 0 := by
      intro h
      exact ha0 (hdown (h.trans (map_zero _).symm))
    rw [← ha, ← map_smul, hpair, map_smul]
    exact radial_form_pos hr (down_ne_zero i hy) hd0

private theorem localChartKahler {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n) :
    IsKahlerForm (blowupChartDomain i r) (localChartForm r i) := by
  have hpt (w : Coord n) := ext_smooth_closed (chartPrimitive_smooth hr i w)
  have htypepos (w : Coord n) :
      (∀ u v : Coord n, localChartForm r i w ![Complex.I • u, Complex.I • v] =
        localChartForm r i w ![u, v]) ∧
      (∀ v : Coord n, v ≠ 0 → 0 < localChartForm r i w ![v, Complex.I • v]) := by
    by_cases hw : w i = 0
    · exact ⟨exceptional_type hr i hw, exceptional_pos hr i hw⟩
    · exact chart_regular_point hr i hw
  refine ⟨fun w _ => (hpt w).1.contDiffWithinAt, ?_, fun w _ => (htypepos w).1,
    fun w _ => (htypepos w).2⟩
  intro w hw
  rw [extDerivWithin, fderivWithin_of_mem_nhds ((chartDomain_open i r).mem_nhds hw), ← extDeriv]
  exact (hpt w).2

private theorem chartDiff {n : ℕ} {y : Coord n} {i : Fin n} (hy : y i ≠ 0) :
    DifferentiableAt ℝ (quotientChart 0 i) y := by
  suffices h : DifferentiableAt ℂ (quotientChart 0 i) y from h.restrictScalars ℝ
  apply differentiableAt_pi.2
  intro j
  by_cases hj : j = i
  · subst j
    simp only [quotientChart, Function.update_self, Pi.zero_apply, sub_zero]
    fun_prop
  · simp only [quotientChart, Function.update_of_ne hj, Pi.zero_apply, sub_zero]
    fun_prop (disch := assumption)

private theorem chartModel {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n) :
    ∃ chartForm : TwoForm n, IsKahlerForm (blowupChartDomain i r) chartForm ∧
      ∀ z : Coord n, normSq z < r ^ 2 → z i ≠ 0 → ∀ v : Fin 2 → Coord n,
        chartForm (quotientChart 0 i z)
          (fun k => fderiv ℝ (quotientChart 0 i) z (v k)) = radialForm r z v := by
  refine ⟨localChartForm r i, localChartKahler hr i, ?_⟩
  intro z _ hz v
  let w := Function.update (quotientChart 0 i z) i (z i)
  have hw : w i ≠ 0 := by simpa [w] using hz
  have hd : down i w = z := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [down, base, w]
    · simp [down, base, quotientChart, hj, w, smul_eq_mul, hz]
      field_simp
  have hcover : quotientChart 0 i z = cover i w := hd ▸ chart_down i hw
  have hEq : quotientChart 0 i ∘ down i =ᶠ[𝓝 w] cover i := by
    filter_upwards [(continuous_apply i).continuousAt.eventually_ne hw] with y hy
    exact chart_down i hy
  have hDdown := (down_hasFDerivAt i w).restrictScalars ℝ
  have hdc : fderiv ℝ (quotientChart 0 i) z ∘SL (downD i w).restrictScalars ℝ =
      (coverD i w).restrictScalars ℝ := by
    have hh' : HasFDerivAt (quotientChart 0 i ∘ down i)
        (fderiv ℝ (quotientChart 0 i) z ∘SL (downD i w).restrictScalars ℝ) w := by
      have hq : HasFDerivAt (quotientChart 0 i) (fderiv ℝ (quotientChart 0 i) z) (down i w) :=
        hd.symm ▸ (chartDiff hz).hasFDerivAt
      exact hq.comp w hDdown
    rw [← hh'.fderiv, hEq.fderiv_eq, ((cover_hasFDerivAt i w).restrictScalars ℝ).fderiv]
  have hsurj := (LinearMap.injective_iff_surjective (f := (downD i w).toLinearMap)).1
    (downD_inj i hw)
  choose u hu using fun k => hsurj (v k)
  have hu' (k : Fin 2) : downD i w (u k) = v k := hu k
  have hu'' (k : Fin 2) : coverD i w (u k) = fderiv ℝ (quotientChart 0 i) z (v k) := by
    have h := congrArg (fun D : Coord n →L[ℝ] Coord n => D (u k)) hdc
    simpa only [ContinuousLinearMap.comp_apply, restrict_eval, hu'] using h.symm
  have hm := congrArg (fun e : Coord n [⋀^Fin 2]→L[ℝ] ℝ => e u) (forms_match_cover hr i hw)
  simpa only [hcover, hd, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def, restrict_eval, hu', hu''] using hm

private theorem localModel (n : ℕ) (_hn : 2 ≤ n) (r : ℝ) (hr : 0 < r) :
    ∃ flat : Coord n [⋀^Fin 2]→L[ℝ] ℝ, ∃ localForm : TwoForm n,
      IsKahlerForm Set.univ (fun _ => flat) ∧
      IsKahlerForm ({0}ᶜ : Set (Coord n)) localForm ∧
      (∀ z, localForm (-z) = localForm z) ∧
      (∀ z, 9 * r ^ 2 / 16 ≤ normSq z → localForm z = flat) ∧
      ∀ i : Fin n, ∃ chartForm : TwoForm n, IsKahlerForm (blowupChartDomain i r) chartForm ∧
        ∀ z : Coord n, normSq z < r ^ 2 → z i ≠ 0 → ∀ v : Fin 2 → Coord n,
          chartForm (quotientChart 0 i z)
            (fun k => fderiv ℝ (quotientChart 0 i) z (v k)) = localForm z v :=
  ⟨flatForm, radialForm r, flat_Kahler, radialKahler hr, radial_neg, radial_outer hr,
    chartModel hr⟩

private theorem isKahlerForm_iff {n : ℕ} {U : Set (Coord n)} (hU : IsOpen U) (form : TwoForm n) :
    IsKahlerForm U form ↔ ∀ x ∈ U,
      ContDiffAt ℝ ∞ form x ∧ extDeriv form x = 0 ∧
      (∀ u v : Coord n, form x ![Complex.I • u, Complex.I • v] = form x ![u, v]) ∧
      (∀ v : Coord n, v ≠ 0 → 0 < form x ![v, Complex.I • v]) := by
  have hd (x : Coord n) (hx : x ∈ U) : extDerivWithin form U x = extDeriv form x := by
    rw [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (hU.mem_nhds hx)]
  constructor
  · rintro ⟨hs, hc, ht, hp⟩ x hx
    exact ⟨hs.contDiffAt (hU.mem_nhds hx), (hd x hx).symm ▸ hc x hx, ht x hx, hp x hx⟩
  · intro h
    exact ⟨fun x hx => (h x hx).1.contDiffWithinAt,
      fun x hx => (hd x hx).trans (h x hx).2.1,
      fun x hx => (h x hx).2.2.1, fun x hx => (h x hx).2.2.2⟩

private theorem translatedKahler {n : ℕ} {form : TwoForm n} {U : Set (Coord n)}
    (hU : IsOpen U) (hform : IsKahlerForm U form) (c : Coord n) :
    IsKahlerForm ((fun z => z - c) ⁻¹' U) (fun z => form (z - c)) := by
  apply (isKahlerForm_iff (hU.preimage (continuous_id.sub continuous_const)) _).2
  intro x hx
  obtain ⟨hs, hd, ht, hp⟩ := (isKahlerForm_iff hU form).1 hform (x - c) hx
  have hsub : ContDiffAt ℝ ∞ (fun z : Coord n => z - c) x :=
    contDiffAt_id.sub contDiffAt_const
  have df (y : Coord n) : fderiv ℝ (fun z : Coord n => z - c) y =
      ContinuousLinearMap.id ℝ (Coord n) := ((hasFDerivAt_id y).sub_const c).fderiv
  refine ⟨hs.comp x hsub, ?_, ht, hp⟩
  have hpull := extDeriv_pullback (f := fun z : Coord n => z - c)
    (hs.differentiableAt (by simp)) hsub (by
      norm_num [minSmoothness]
      exact WithTop.coe_le_coe.mpr (by exact le_top))
  have hcomp {k : ℕ} (f : Coord n [⋀^Fin k]→L[ℝ] ℝ) :
      f.compContinuousLinearMap (ContinuousLinearMap.id ℝ (Coord n)) = f := by
    ext v
    rfl
  simpa only [df, hcomp, hd] using hpull

private theorem norm_le_of_normSq_le {n : ℕ} (z : Coord n) (t : ℝ) (ht : 0 ≤ t)
    (hz : normSq z ≤ t ^ 2) : ‖z‖ ≤ t := by
  apply (pi_norm_le_iff_of_nonneg ht).2
  intro i
  have hi : Complex.normSq (z i) ≤ normSq z :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (z j)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hi
  nlinarith [norm_nonneg (z i)]

private theorem chart_translate {n : ℕ} (c : Coord n) (i : Fin n) :
    quotientChart c i = fun z => quotientChart 0 i (z - c) := by
  funext z
  simp [quotientChart, Pi.sub_apply]

private theorem separation {n : ℕ} (Λ : AddSubgroup (Coord n)) [DiscreteTopology ↥Λ] :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Λ, a ≠ 0 → 4 * r ≤ ‖a‖ := by
  have ho : IsOpen ({0} : Set ↥Λ) := isOpen_discrete _
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 0 (by simp)
  refine ⟨ε / 4, by positivity, ?_⟩
  intro a ha hna
  have hh : ε ≤ ‖a‖ := by
    by_contra! h
    have hmem : (⟨a, ha⟩ : ↥Λ) ∈ Metric.ball 0 ε := by
      change dist a 0 < ε
      simpa using h
    exact hna (congrArg Subtype.val (Set.mem_singleton_iff.1 (hb hmem)))
  linarith

end Mo6241
end OMA

open OMA

theorem OMA.solution : type_of% @OMA.S_mo_6241.main := by
  classical
  intro n hn Λ hΛ _
  letI := hΛ
  obtain ⟨r, hr, hs⟩ := Mo6241.separation Λ
  obtain ⟨flat, form, hflat, hform, hneg, hout, hchart⟩ := Mo6241.localModel n hn r hr
  let C : Set (Coord n) := {c | c + c ∈ Λ}
  have hC : IsClosed C := AddSubgroup.isClosed_of_discrete.preimage
    (continuous_id.add continuous_id)
  have hsep {c d : Coord n} (hc : c ∈ C) (hd : d ∈ C) (hne : c ≠ d) :
      2 * r ≤ ‖c - d‖ := by
    have he : (c - d) + (c - d) = (c + c) - (d + d) := by abel
    have ha : (c - d) + (c - d) ∈ Λ := he.symm ▸ Λ.sub_mem hc hd
    have hne' : (c - d) + (c - d) ≠ 0 := by
      rw [← two_smul ℝ]
      exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
    linarith [hs _ ha hne', norm_add_le (c - d) (c - d)]
  let Near (z c : Coord n) : Prop := c ∈ C ∧ ‖z - c‖ < r
  have huniq {z c d : Coord n} (hc : Near z c) (hd : Near z d) : c = d := by
    by_contra hh
    have he : c - d = (c - z) + (z - d) := by abel
    have hc' : ‖c - z‖ < r := by simpa only [norm_sub_rev c z] using hc.2
    linarith [hsep hc.1 hd.1 hh, norm_add_le (c - z) (z - d),
      congrArg norm he, hd.2]
  -- The separation estimate makes the nearby center unique. The local form agrees
  -- with the flat form on a collar, giving smooth gluing at the edge of the balls.
  let Ω : TwoForm n := fun z =>
    if h : ∃ c, Near z c then form (z - h.choose) else flat
  have heval {z c : Coord n} (hc : Near z c) : Ω z = form (z - c) := by
    have h : ∃ d, Near z d := ⟨c, hc⟩
    simpa only [Ω, dif_pos h, huniq h.choose_spec hc]
  have hflatAt {z : Coord n} (hz : ¬ ∃ c, Near z c) : Ω z = flat := dif_neg hz
  refine ⟨Ω, ?_, ?_, ?_, r, hr, hs, ?_⟩
  · apply (Mo6241.isKahlerForm_iff hC.isOpen_compl _).2
    intro x hx
    have liftLocal {η : TwoForm n} {V : Set (Coord n)} (hV : IsOpen V) (hxV : x ∈ V)
        (hη : IsKahlerForm V η) (heq : Ω =ᶠ[𝓝 x] η) :
        ContDiffAt ℝ ∞ Ω x ∧ extDeriv Ω x = 0 ∧
          (∀ u v : Coord n, Ω x ![Complex.I • u, Complex.I • v] = Ω x ![u, v]) ∧
          (∀ v : Coord n, v ≠ 0 → 0 < Ω x ![v, Complex.I • v]) := by
      obtain ⟨h1, h2, h3, h4⟩ := (Mo6241.isKahlerForm_iff hV η).1 hη x hxV
      have hd : extDeriv Ω x = extDeriv η x := by
        simpa only [extDerivWithin_univ] using heq.extDerivWithin_eq_nhds (s := univ)
      exact ⟨h1.congr_of_eventuallyEq heq, hd.trans h2,
        heq.eq_of_nhds.symm ▸ h3, heq.eq_of_nhds.symm ▸ h4⟩
    by_cases hx' : ∃ c, Near x c
    · obtain ⟨c, hc⟩ := hx'
      refine liftLocal (isOpen_compl_iff.mpr isClosed_singleton |>.preimage
        (continuous_id.sub continuous_const)) ?_
        (Mo6241.translatedKahler (isOpen_compl_iff.mpr isClosed_singleton) hform c) ?_
      · change x - c ≠ 0
        exact sub_ne_zero.mpr (fun h => hx (h ▸ hc.1))
      · have hball : Metric.ball c r ∈ 𝓝 x :=
          Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball c r from by
            rw [Metric.mem_ball, dist_eq_norm]
            exact hc.2)
        filter_upwards [hball] with y hy
        exact heval ⟨hc.1, by simpa only [Metric.mem_ball, dist_eq_norm] using hy⟩
    · refine liftLocal isOpen_univ (mem_univ x) hflat ?_
      have hball : Metric.ball x (r / 4) ∈ 𝓝 x := Metric.ball_mem_nhds x (by positivity)
      filter_upwards [hball] with y hy
      by_cases hy' : ∃ c, Near y c
      · obtain ⟨c, hc⟩ := hy'
        rw [heval hc]
        apply hout
        by_contra! hbad
        have hsmall : ‖y - c‖ ≤ 3 * r / 4 := by
          apply Mo6241.norm_le_of_normSq_le _ _ (by positivity)
          nlinarith
        have hxy : ‖x - y‖ < r / 4 := by
          simpa [dist_eq_norm, norm_sub_rev x y] using hy
        have htriangle := norm_add_le (x - y) (y - c)
        rw [show (x - y) + (y - c) = x - c by abel] at htriangle
        exact hx' ⟨c, hc.1, by linarith⟩
      · exact hflatAt hy'
  · intro z hz a ha
    have shift (c : Coord n) : c ∈ C ↔ c + a ∈ C := by
      change c + c ∈ Λ ↔ (c + a) + (c + a) ∈ Λ
      rw [show (c + a) + (c + a) = (c + c) + (a + a) by abel]
      exact ⟨fun h => Λ.add_mem h (Λ.add_mem ha ha),
        fun h => by simpa using Λ.sub_mem h (Λ.add_mem ha ha)⟩
    by_cases h : ∃ c, Near z c
    · obtain ⟨c, hc⟩ := h
      have hh : Near (z + a) (c + a) :=
        ⟨(shift c).1 hc.1, by simpa only [add_sub_add_right_eq_sub] using hc.2⟩
      rw [heval hc, heval hh, add_sub_add_right_eq_sub]
    · apply (hflatAt _).trans (hflatAt h).symm
      rintro ⟨d, hd⟩
      have he : d - a + a = d := sub_add_cancel d a
      apply h
      refine ⟨d - a, (shift (d - a)).2 (he.symm ▸ hd.1), ?_⟩
      have hh : z - (d - a) = z + a - d := by abel
      exact hh.symm ▸ hd.2
  · intro z hz
    have negC {c : Coord n} (hc : c ∈ C) : -c ∈ C := by
      change (-c) + (-c) ∈ Λ
      rw [← neg_add]
      exact Λ.neg_mem hc
    have negNear {z c : Coord n} (hc : Near z c) : Near (-z) (-c) :=
      ⟨negC hc.1, by simpa only [neg_sub_neg, norm_sub_rev c z] using hc.2⟩
    by_cases h : ∃ c, Near z c
    · obtain ⟨c, hc⟩ := h
      rw [heval hc, heval (negNear hc), neg_sub_neg, ← neg_sub, hneg]
    · apply (hflatAt _).trans (hflatAt h).symm
      rintro ⟨d, hd⟩
      exact h ⟨-d, by simpa only [neg_neg] using negNear hd⟩
  · intro c hc i
    obtain ⟨η, hη, hmatch⟩ := hchart i
    refine ⟨η, hη, ?_⟩
    intro z hz hzi v
    have hci : (z - c) i ≠ 0 := sub_ne_zero.mpr hzi
    have hnorm : ‖z - c‖ < r := by
      have hle := Mo6241.norm_le_of_normSq_le (z - c) (Real.sqrt (normSq (z - c)))
        (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt]; exact Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
      exact hle.trans_lt (by
        apply (Real.sqrt_lt' hr).2
        exact hz)
    rw [heval (show Near z c from ⟨hc, hnorm⟩), Mo6241.chart_translate]
    have hd : fderiv ℝ (fun y => quotientChart 0 i (y - c)) z =
        fderiv ℝ (quotientChart 0 i) (z - c) := by
      have hh : HasFDerivAt (fun y : Coord n => y - c)
          (ContinuousLinearMap.id ℝ (Coord n)) z := (hasFDerivAt_id z).sub_const c
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
        ((Mo6241.chartDiff hci).hasFDerivAt.comp z hh).fderiv
    rw [hd]
    exact hmatch (z - c) hz hci v

