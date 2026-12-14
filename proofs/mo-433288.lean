import OMAStatements.S_mo_433288
import Mathlib

-- Problem: Optimization problem with quadratic form of an arbitrary matrix
-- Upstream: formal-conjectures statements/mo-433288.lean:0 (declaration OMA.S_mo_433288.main)
-- Credit: @YevhenDiachenko0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Proof sketch

Proof sketch. Write q(v) = ⟪v, A v⟫.
* A minimizer x of ‖q‖² on the unit sphere exists by compactness of the sphere in finite dimension.
* Upper bound: if ‖z‖ ≤ 1 and d‖y‖² ≤ Re(z̄ q(y)) for all y, then at y = x we get
  d ≤ Re(z̄ q(x)) ≤ ‖z‖‖q(x)‖ ≤ ‖q(x)‖.
* Attainment: if q(x) = 0 take z = 0. Otherwise put m = ‖q(x)‖, z = q(x)/m. By homogeneity,
  ‖q(v)‖² ≥ m²‖v‖⁴ for all v. For w ⊥ x the quartic t ↦ ‖q(x+tw)‖² - m²‖x+tw‖⁴ ≥ 0 vanishes at 0,
  so its linear coefficient is 0 and its quadratic coefficient is ≥ 0. The first-order conditions
  in directions w and i·w give conj(q x)⟪w,Ax⟫ = -conj(conj(q x)⟪x,Aw⟫); choosing a scalar
  multiple of w that kills the first variation, the second-order condition gives
  Re(conj(q x) q(w)) ≥ m²‖w‖². Decomposing y = ⟪x,y⟫x + w with w ⊥ x, the cross terms cancel and
  Re(conj(q x) q(y)) ≥ m²‖y‖², i.e. m‖y‖² ≤ Re(z̄ q(y)).
-/

namespace OMA.Aux433288

open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The quadratic form `v ↦ ⟪v, T v⟫` of a linear map. -/
noncomputable def qf (T : E →ₗ[ℂ] E) (v : E) : ℂ := ⟪v, T v⟫_ℂ

lemma qf_smul (T : E →ₗ[ℂ] E) (c : ℂ) (v : E) : qf T (c • v) = conj c * c * qf T v := by
  simp only [qf, map_smul, inner_smul_left, inner_smul_right]; ring

lemma qf_add_smul (T : E →ₗ[ℂ] E) (x w : E) (t : ℝ) :
    qf T (x + (t : ℂ) • w) =
      qf T x + (t : ℂ) * (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ) + (t : ℂ) * (t : ℂ) * qf T w := by
  simp only [qf, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  ring

lemma lim_nonneg (a0 a1 a2 a3 : ℝ)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) : 0 ≤ a0 := by
  have hc : Continuous (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) := by fun_prop
  have ht : Filter.Tendsto (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds a0) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => h t ht)

/-- A quartic without constant term that is nonnegative on `ℝ` has vanishing linear coefficient
and nonnegative quadratic coefficient. -/
lemma quartic (a b c e : ℝ) (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2 + c * t ^ 3 + e * t ^ 4) :
    a = 0 ∧ 0 ≤ b := by
  have h1 : 0 ≤ a := lim_nonneg a b c e (fun t ht => by
    have h' := h t
    have e1 : a * t + b * t ^ 2 + c * t ^ 3 + e * t ^ 4 =
        t * (a + b * t + c * t ^ 2 + e * t ^ 3) := by ring
    rw [e1] at h'
    exact (mul_nonneg_iff_of_pos_left ht).mp h')
  have h2 : 0 ≤ -a := lim_nonneg (-a) b (-c) e (fun t ht => by
    have h' := h (-t)
    have e1 : a * (-t) + b * (-t) ^ 2 + c * (-t) ^ 3 + e * (-t) ^ 4 =
        t * (-a + b * t + (-c) * t ^ 2 + e * t ^ 3) := by ring
    rw [e1] at h'
    exact (mul_nonneg_iff_of_pos_left ht).mp h')
  have ha : a = 0 := by linarith
  refine ⟨ha, lim_nonneg b c e 0 (fun t ht => ?_)⟩
  have h' := h t
  have e1 : a * t + b * t ^ 2 + c * t ^ 3 + e * t ^ 4 =
      t ^ 2 * (b + c * t + e * t ^ 2 + 0 * t ^ 3) := by rw [ha]; ring
  rw [e1] at h'
  exact (mul_nonneg_iff_of_pos_left (pow_pos ht 2)).mp h'

/-- Homogeneous form of the minimality of `x` on the unit sphere. -/
lemma homog (T : E →ₗ[ℂ] E) (x : E)
    (hmin : ∀ y : E, ‖y‖ = 1 → ‖qf T x‖ ^ 2 ≤ ‖qf T y‖ ^ 2) (v : E) :
    ‖qf T x‖ ^ 2 * ‖v‖ ^ 4 ≤ ‖qf T v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [qf]
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hn' : ‖v‖ ≠ 0 := hn.ne'
    have h := hmin _ (norm_smul_inv_norm (𝕜 := ℂ) hv)
    rw [qf_smul, map_inv₀, RCLike.conj_ofReal, norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal,
      abs_norm] at h
    calc ‖qf T x‖ ^ 2 * ‖v‖ ^ 4 ≤ (‖v‖⁻¹ * ‖v‖⁻¹ * ‖qf T v‖) ^ 2 * ‖v‖ ^ 4 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ‖qf T v‖ ^ 2 * (‖v‖ * ‖v‖⁻¹) ^ 4 := by ring
      _ = ‖qf T v‖ ^ 2 := by rw [mul_inv_cancel₀ hn', one_pow, mul_one]

/-- First and second variation of `‖qf‖² - m²‖·‖⁴ ≥ 0` at the minimizer `x` in a direction
orthogonal to `x`. -/
lemma variation (T : E →ₗ[ℂ] E) (x : E) (hx : ‖x‖ = 1)
    (hmin : ∀ v : E, ‖qf T x‖ ^ 2 * ‖v‖ ^ 4 ≤ ‖qf T v‖ ^ 2)
    (w : E) (hw : ⟪x, w⟫_ℂ = 0) :
    (conj (qf T x) * (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ)).re = 0 ∧
    2 * ‖qf T x‖ ^ 2 * ‖w‖ ^ 2 ≤
      ‖⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ‖ ^ 2 + 2 * (conj (qf T x) * qf T w).re := by
  have hnorm : ∀ t : ℝ, ‖x + (t : ℂ) • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
    intro t
    have h0 : ⟪x, (t : ℂ) • w⟫_ℂ = 0 := by rw [inner_smul_right, hw, mul_zero]
    have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x ((t : ℂ) • w) h0
    rw [sq, h1, hx, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [show |t| * ‖w‖ * (|t| * ‖w‖) = |t| ^ 2 * ‖w‖ ^ 2 by ring, sq_abs]; ring
  have hpoly : ∀ t : ℝ, 0 ≤
      (2 * (conj (qf T x) * (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ)).re) * t +
      (‖⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ‖ ^ 2 + 2 * (conj (qf T x) * qf T w).re
        - 2 * ‖qf T x‖ ^ 2 * ‖w‖ ^ 2) * t ^ 2 +
      (2 * (conj (⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ) * qf T w).re) * t ^ 3 +
      (‖qf T w‖ ^ 2 - ‖qf T x‖ ^ 2 * ‖w‖ ^ 4) * t ^ 4 := by
    intro t
    have h := hmin (x + (t : ℂ) • w)
    rw [qf_add_smul, show ‖x + (t : ℂ) • w‖ ^ 4 = (‖x + (t : ℂ) • w‖ ^ 2) ^ 2 by ring,
      hnorm t] at h
    generalize qf T x = a at h ⊢
    generalize ⟪x, T w⟫_ℂ + ⟪w, T x⟫_ℂ = b at h ⊢
    generalize qf T w = c at h ⊢
    generalize ‖w‖ = N at h ⊢
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im] at h ⊢
    linarith
  obtain ⟨ha, hb⟩ := quartic _ _ _ _ hpoly
  constructor <;> linarith

/-- The algebraic core: first-order conditions in the directions `w` and `i w` force the cross
terms to cancel, and the second-order condition in a direction killing the first variation gives
the half-plane inequality. -/
lemma alg (a p r D g : ℂ) (N : ℝ) (ha : a ≠ 0)
    (hvar : ∀ c : ℂ, (conj a * (c * p + conj c * r)).re = 0 ∧
      2 * ‖a‖ ^ 2 * (‖c‖ ^ 2 * N) ≤
        ‖c * p + conj c * r‖ ^ 2 + 2 * (conj a * (conj c * c * D)).re) :
    ‖a‖ ^ 2 * (‖g‖ ^ 2 + N) ≤ (conj a * (conj g * g * a + conj g * p + g * r + D)).re := by
  obtain ⟨P, hP⟩ : ∃ P, P = conj a * p := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = conj a * r := ⟨_, rfl⟩
  have h1 := (hvar 1).1
  have hI := (hvar Complex.I).1
  have e1 : conj a * (1 * p + conj 1 * r) = P + Q := by rw [map_one, hP, hQ]; ring
  have eI : conj a * (Complex.I * p + conj Complex.I * r) = Complex.I * P - Complex.I * Q := by
    rw [Complex.conj_I, hP, hQ]; ring
  rw [e1, Complex.add_re] at h1
  rw [eI, Complex.sub_re, Complex.mul_re Complex.I P, Complex.mul_re Complex.I Q, Complex.I_re,
    Complex.I_im] at hI
  have hQP : Q = -conj P := by
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.conj_re]; linarith
    · simp only [Complex.neg_im, Complex.conj_im, neg_neg]; linarith
  have hR : ‖a‖ ^ 2 * N ≤ (conj a * D).re := by
    obtain ⟨c, hc0, hcP⟩ : ∃ c : ℂ, c ≠ 0 ∧ (c * P).im = 0 := by
      by_cases hP0 : P = 0
      · exact ⟨1, one_ne_zero, by simp [hP0]⟩
      · refine ⟨conj P, by simpa using hP0, ?_⟩
        simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hLz : c * p + conj c * r = 0 := by
      have hz : conj a * (c * p + conj c * r) = 0 := by
        have e : conj a * (c * p + conj c * r) = c * P + conj c * Q := by rw [hP, hQ]; ring
        rw [e, hQP]
        rw [Complex.mul_im] at hcP
        apply Complex.ext
        · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
            Complex.conj_re, Complex.conj_im, Complex.zero_re]
          ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
            Complex.conj_re, Complex.conj_im, Complex.zero_im]
          linarith
      rcases mul_eq_zero.mp hz with h | h
      · exact absurd (by simpa using h) ha
      · exact h
    have h2 := (hvar c).2
    rw [hLz, norm_zero] at h2
    have e : (conj a * (conj c * c * D)).re = ‖c‖ ^ 2 * (conj a * D).re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [e] at h2
    have hc : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc0) 2
    have h3 : ‖c‖ ^ 2 * (‖a‖ ^ 2 * N) ≤ ‖c‖ ^ 2 * (conj a * D).re := by linarith
    exact le_of_mul_le_mul_left h3 hc
  have e : conj a * (conj g * g * a + conj g * p + g * r + D) =
      (conj g * g) * (conj a * a) + (conj g * P + g * Q) + conj a * D := by rw [hP, hQ]; ring
  rw [e, hQP]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply] at hR ⊢
  linarith

/-- At a minimizer `x` of `‖qf‖` on the unit sphere with `qf T x ≠ 0`, the whole numerical range
lies in the half-plane `Re (conj (qf T x) · w) ≥ ‖qf T x‖²`. -/
lemma key (T : E →ₗ[ℂ] E) (x : E) (hx : ‖x‖ = 1)
    (hmin : ∀ v : E, ‖qf T x‖ ^ 2 * ‖v‖ ^ 4 ≤ ‖qf T v‖ ^ 2) (hm : qf T x ≠ 0) (y : E) :
    ‖qf T x‖ ^ 2 * ‖y‖ ^ 2 ≤ (conj (qf T x) * qf T y).re := by
  have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hw : ⟪x, y - ⟪x, y⟫_ℂ • x⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]
  generalize hg : ⟪x, y⟫_ℂ = g at hw
  generalize hwd : y - g • x = w at hw
  have hy : y = g • x + w := by rw [← hwd]; abel
  have hcw : ∀ c : ℂ, ⟪x, c • w⟫_ℂ = 0 := fun c => by rw [inner_smul_right, hw, mul_zero]
  have hnormy : ‖y‖ ^ 2 = ‖g‖ ^ 2 + ‖w‖ ^ 2 := by
    have h0 : ⟪g • x, w⟫_ℂ = 0 := by rw [inner_smul_left, hw, mul_zero]
    rw [hy, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0, norm_smul, hx]
    ring
  have hqy : qf T y =
      conj g * g * qf T x + conj g * ⟪x, T w⟫_ℂ + g * ⟪w, T x⟫_ℂ + qf T w := by
    rw [hy]
    simp only [qf, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    ring
  rw [hnormy, hqy]
  refine alg (qf T x) ⟪x, T w⟫_ℂ ⟪w, T x⟫_ℂ (qf T w) g (‖w‖ ^ 2) hm (fun c => ?_)
  have hv := variation T x hx hmin (c • w) (hcw c)
  rw [map_smul, inner_smul_right, inner_smul_left, qf_smul, norm_smul] at hv
  refine ⟨hv.1, ?_⟩
  have h2 := hv.2
  rw [mul_pow] at h2
  exact h2

end OMA.Aux433288

open OMA.Aux433288 in
open scoped InnerProductSpace ComplexConjugate in
/-- The minimum of `|⟪x, A x⟫|` over the unit sphere is attained (compactness), and it equals the
largest `d` admitting a unit-disk `z` with `Re (z̄ ⟪y, A y⟫) ≥ d ‖y‖²`: the bound `d ≤ min` is
immediate at the minimizer, and the minimum itself is admissible with `z = q(x)/|q(x)|` because a
second-variation argument at the minimizer puts the numerical range in that half-plane. -/
theorem OMA.solution : type_of% @OMA.S_mo_433288.main := by
  intro n _ _ _ A
  have hq : ∀ v, OMA.S_mo_433288.quadraticValue A v = qf (Matrix.toEuclideanLin A) v :=
    fun v => rfl
  simp only [hq]
  set T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n := Matrix.toEuclideanLin A
  obtain ⟨i⟩ := ‹Nonempty n›
  have hS : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
    ⟨EuclideanSpace.single i 1, by simp⟩
  have hTc : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hcont : Continuous (fun v : EuclideanSpace ℂ n => ‖qf T v‖ ^ 2) := by
    simp only [qf]
    exact ((continuous_id.inner hTc).norm).pow 2
  obtain ⟨x, hxS, hxmin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ n) 1).exists_isMinOn hS hcont.continuousOn
  have hx : ‖x‖ = 1 := by simpa using hxS
  have hmin1 : ∀ y : EuclideanSpace ℂ n, ‖y‖ = 1 → ‖qf T x‖ ^ 2 ≤ ‖qf T y‖ ^ 2 :=
    fun y hy => isMinOn_iff.mp hxmin y (by simpa using hy)
  refine ⟨x, hx, hmin1, ?_, ?_⟩
  · show ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∀ y : EuclideanSpace ℂ n, ‖qf T x‖ * ‖y‖ ^ 2 ≤ (star z * qf T y).re
    by_cases hm : qf T x = 0
    · exact ⟨0, by simp, fun y => by simp [hm]⟩
    · have hpos : 0 < ‖qf T x‖ := norm_pos_iff.mpr hm
      refine ⟨((‖qf T x‖⁻¹ : ℝ) : ℂ) * qf T x, ?_, fun y => ?_⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hpos.ne']
      · have hk := key T x hx (homog T x hmin1) hm y
        have hs : star (((‖qf T x‖⁻¹ : ℝ) : ℂ)) = ((‖qf T x‖⁻¹ : ℝ) : ℂ) :=
          Complex.conj_ofReal _
        have e : star (((‖qf T x‖⁻¹ : ℝ) : ℂ) * qf T x) * qf T y =
            ((‖qf T x‖⁻¹ : ℝ) : ℂ) * (conj (qf T x) * qf T y) := by
          rw [star_mul', hs, mul_assoc]; rfl
        rw [e, Complex.re_ofReal_mul]
        have e2 : ‖qf T x‖ * ‖y‖ ^ 2 = ‖qf T x‖⁻¹ * (‖qf T x‖ ^ 2 * ‖y‖ ^ 2) := by
          rw [show ‖qf T x‖⁻¹ * (‖qf T x‖ ^ 2 * ‖y‖ ^ 2) =
              (‖qf T x‖⁻¹ * ‖qf T x‖) * (‖qf T x‖ * ‖y‖ ^ 2) by ring,
            inv_mul_cancel₀ hpos.ne', one_mul]
        rw [e2]
        exact mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (norm_nonneg _))
  · rintro d ⟨z, hz, hd⟩
    have h := hd x
    rw [hx, one_pow, mul_one] at h
    calc d ≤ (star z * qf T x).re := h
      _ ≤ ‖star z * qf T x‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖qf T x‖ := by rw [norm_mul, norm_star]
      _ ≤ 1 * ‖qf T x‖ := by gcongr
      _ = ‖qf T x‖ := one_mul _
