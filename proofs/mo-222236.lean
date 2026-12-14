import OMAStatements.S_mo_222236

/-
Crux: local injectivity of the distance coordinates from an almost orthogonal strainer.

For every metric space M, every n : ℕ and every ProperSpace M instance, assume
dimH (Set.univ : Set M) = n, that every x y : M have a geodesic segment
γ : ℝ → M with γ 0 = x and γ 1 = y, that M has curvature bounded below by
minus one in the four-point sense of the statement, and that 0 < n.
There exists κ : ℝ with 0 < κ such that for every p : M and every
a : Fin n ⊕ Fin n → M satisfying a i ≠ p for every i, if for all i j
the comparison cosine of a i and a j at p differs by less than κ from the
real inner product of signedBasis i and signedBasis j, then there exists
R : ℝ with 0 < R such that coshChart p (a ∘ Sum.inl) is injective on
Metric.ball p R. Here the two summands of signedBasis give the negative and
positive standard basis vectors, respectively. Coordinate i of coshChart
at x is (cosh (dist x (a (.inl i))) - cosh (dist p (a (.inl i)))) divided by
sinh (dist p (a (.inl i))).
-/

open Set MeasureTheory OMA.S_mo_222236

namespace OMA

variable {M : Type*} [MetricSpace M]

private theorem comparison_cos {p a b : M} (ha : a ≠ p) (hb : b ≠ p) :
    Real.cos (hyperbolicComparisonAngle p a b) *
        (Real.sinh (dist p a) * Real.sinh (dist p b)) =
      Real.cosh (dist p a) * Real.cosh (dist p b) - Real.cosh (dist a b) := by
  have hpa : 0 < dist p a := dist_pos.mpr (Ne.symm ha)
  have hpb : 0 < dist p b := dist_pos.mpr (Ne.symm hb)
  have hden : 0 < Real.sinh (dist p a) * Real.sinh (dist p b) :=
    mul_pos (Real.sinh_pos_iff.mpr hpa) (Real.sinh_pos_iff.mpr hpb)
  have hfar : Real.cosh (dist a b) ≤ Real.cosh (dist p a + dist p b) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
    simpa only [dist_comm a p] using dist_triangle a p b
  have hnear : Real.cosh (dist p a - dist p b) ≤ Real.cosh (dist a b) := by
    apply Real.cosh_le_cosh.mpr
    simpa only [dist_comm p a, dist_comm p b, abs_of_nonneg dist_nonneg] using
      abs_dist_sub_le a b p
  rw [Real.cosh_add] at hfar
  rw [Real.cosh_sub] at hnear
  unfold hyperbolicComparisonAngle
  rw [Real.cos_arccos, div_mul_cancel₀ _ hden.ne']
  · apply (le_div_iff₀ hden).mpr
    linarith
  · apply (div_le_iff₀ hden).mpr
    linarith

private theorem comparison_flat {x z y : M} (hx : x ≠ z) (hy : y ≠ z)
    (h : dist x y = dist z x + dist z y) :
    hyperbolicComparisonAngle z x y = Real.pi := by
  have hden : 0 < Real.sinh (dist z x) * Real.sinh (dist z y) :=
    mul_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr hx.symm))
      (Real.sinh_pos_iff.mpr (dist_pos.mpr hy.symm))
  unfold hyperbolicComparisonAngle
  rw [h, Real.cosh_add]
  convert Real.arccos_neg_one using 2
  apply (div_eq_iff hden.ne').mpr
  ring

private theorem comparison_symm (p a b : M) :
    hyperbolicComparisonAngle p a b = hyperbolicComparisonAngle p b a := by
  unfold hyperbolicComparisonAngle
  rw [dist_comm a b, mul_comm (Real.cosh (dist p a)), mul_comm (Real.sinh (dist p a))]

private theorem cosh_chord (hcurv : HasCurvatureLowerBoundMinusOne M)
    (a x z y : M) (hx : x ≠ z) (hy : y ≠ z)
    (h : dist x y = dist z x + dist z y) :
    Real.cosh (dist x a) * Real.sinh (dist z y) +
        Real.cosh (dist y a) * Real.sinh (dist z x) ≤
      Real.cosh (dist z a) * Real.sinh (dist x y) := by
  by_cases ha : a = z
  · subst a
    rw [h, Real.sinh_add, dist_self, Real.cosh_zero, one_mul, dist_comm x z, dist_comm y z]
    apply le_of_eq
    ring
  have hangle := hcurv z x y a hx hy ha
  rw [comparison_flat hx hy h, comparison_symm z a x] at hangle
  let A := hyperbolicComparisonAngle z x a
  let B := hyperbolicComparisonAngle z y a
  have hAr : A ∈ Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hBr : B ∈ Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcos : 0 ≤ Real.cos A + Real.cos B := by
    have hAB : B ≤ Real.pi - A := by
      dsimp [A, B]
      linarith
    have hh := Real.strictAntiOn_cos.antitoneOn hBr
      (show Real.pi - A ∈ Icc (0 : ℝ) Real.pi from
        ⟨sub_nonneg.mpr hAr.2, sub_le_self _ hAr.1⟩) hAB
    rw [Real.cos_pi_sub] at hh
    linarith
  have h₁ := comparison_cos hx ha
  have h₂ := comparison_cos hy ha
  change Real.cos A * _ = _ at h₁
  change Real.cos B * _ = _ at h₂
  have hx' := Real.sinh_pos_iff.mpr (dist_pos.mpr hx.symm)
  have hy' := Real.sinh_pos_iff.mpr (dist_pos.mpr hy.symm)
  have ha' := Real.sinh_pos_iff.mpr (dist_pos.mpr (Ne.symm ha))
  have hsum := mul_nonneg hcos (mul_nonneg (mul_nonneg hx'.le hy'.le) ha'.le)
  have H₁ := congrArg (fun u : ℝ => u * Real.sinh (dist z y)) h₁
  have H₂ := congrArg (fun u : ℝ => u * Real.sinh (dist z x)) h₂
  rw [h, Real.sinh_add]
  linarith only [show 0 ≤ (Real.cos A + Real.cos B) *
      (Real.sinh (dist z x) * Real.sinh (dist z y) * Real.sinh (dist z a)) from hsum,
    H₁, H₂]

private theorem sinh_chord_lower {L α β : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hab : α + β = 1) :
    α * Real.sinh L - (Real.sinh L / 2) * (α * β * L ^ 2) ≤
      Real.sinh (α * L) := by
  let c := Real.sinh L / 2
  let f := fun x : ℝ => Real.sinh x - c * x ^ 2
  have hd (x : ℝ) : HasDerivAt f (Real.cosh x - c * (2 * x)) x := by
    simpa [f, Pi.sub_def] using (Real.hasDerivAt_sinh x).sub (((hasDerivAt_id x).pow 2).const_mul c)
  have he (x : ℝ) : HasDerivAt (deriv f) (Real.sinh x - c * 2) x := by
    have heq : deriv f = fun y => Real.cosh y - c * (2 * y) := funext fun y => (hd y).deriv
    rw [heq]
    simpa [Pi.sub_def] using
      (Real.hasDerivAt_cosh x).sub (((hasDerivAt_id x).const_mul 2).const_mul c)
  have hc : ConcaveOn ℝ (Icc 0 L) f := by
    apply concaveOn_of_deriv2_nonpos' (convex_Icc _ _)
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · exact fun x _ => (he x).differentiableAt.differentiableWithinAt
    · intro x hx
      change deriv (deriv f) x ≤ 0
      rw [(he x).deriv]
      have hx' : Real.sinh x ≤ Real.sinh L := Real.sinh_le_sinh.mpr hx.2
      dsimp [c]
      linarith
  have hJ := hc.2 (show L ∈ Icc 0 L from ⟨hL, le_rfl⟩)
    (show (0 : ℝ) ∈ Icc 0 L from ⟨le_rfl, hL⟩) hα hβ hab
  change α * f L + β * f 0 ≤ f (α * L + β * 0) at hJ
  simp only [f, Real.sinh_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero] at hJ
  have ha : 1 - α = β := by linarith
  calc
    α * Real.sinh L - Real.sinh L / 2 * (α * β * L ^ 2) =
        α * (Real.sinh L - c * L ^ 2) + c * (α * L) ^ 2 := by rw [← ha]; dsimp [c]; ring
    _ ≤ Real.sinh (α * L) := by linarith only [hJ]

private theorem cosh_geodesic_upper (hcurv : HasCurvatureLowerBoundMinusOne M)
    {γ : ℝ → M} (hγ : IsGeodesicSegment γ) (a : M)
    {s t α β : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    α * Real.cosh (dist (γ s) a) + β * Real.cosh (dist (γ t) a) ≤
      Real.cosh (dist (γ (α * s + β * t)) a) +
        (Real.cosh (dist (γ s) a) + Real.cosh (dist (γ t) a)) / 2 *
          (α * β * dist (γ s) (γ t) ^ 2) := by
  by_cases ha : α = 0
  · have : β = 1 := by linarith
    simp [ha, this]
  by_cases hb : β = 0
  · have : α = 1 := by linarith
    simp [hb, this]
  let u := α * s + β * t
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hs ht hα hβ hab
  let L := dist (γ s) (γ t)
  have hL : 0 ≤ L := dist_nonneg
  have hLdef : L = |s - t| * dist (γ 0) (γ 1) := hγ s hs t ht
  have hs' : dist (γ u) (γ s) = β * L := by
    have he : u - s = β * (t - s) := by dsimp [u]; linear_combination s * hab
    rw [hγ u hu s hs, he, abs_mul, abs_of_nonneg hβ, abs_sub_comm t s, hLdef]
    ring
  have ht' : dist (γ u) (γ t) = α * L := by
    have he : u - t = α * (s - t) := by dsimp [u]; linear_combination t * hab
    rw [hγ u hu t ht, he, abs_mul, abs_of_nonneg hα, hLdef]
    ring
  change α * Real.cosh (dist (γ s) a) + β * Real.cosh (dist (γ t) a) ≤
    Real.cosh (dist (γ u) a) + _ / 2 * (α * β * L ^ 2)
  rcases hL.eq_or_lt with hzero | hpos
  · have hz := hzero.symm
    have hsu : γ u = γ s := dist_eq_zero.mp (by rw [hs', hz, mul_zero])
    have hst : γ s = γ t := dist_eq_zero.mp hz
    rw [hsu, ← hst, hz]
    linear_combination Real.cosh (dist (γ s) a) * hab
  have hps : γ s ≠ γ u := Ne.symm (dist_pos.mp (hs'.trans_gt
    (mul_pos (lt_of_le_of_ne hβ (Ne.symm hb)) hpos)))
  have hpt : γ t ≠ γ u := Ne.symm (dist_pos.mp (ht'.trans_gt
    (mul_pos (lt_of_le_of_ne hα (Ne.symm ha)) hpos)))
  have hc := cosh_chord hcurv a (γ s) (γ u) (γ t) hps hpt (by
    rw [hs', ht']
    change L = β * L + α * L
    linear_combination -L * hab)
  rw [hs', ht'] at hc
  have hα' := mul_le_mul_of_nonneg_left (sinh_chord_lower hL hα hβ hab)
    (Real.cosh_pos (dist (γ s) a)).le
  have hβ' := mul_le_mul_of_nonneg_left (sinh_chord_lower hL hβ hα (by linarith))
    (Real.cosh_pos (dist (γ t) a)).le
  apply le_of_mul_le_mul_right _ (Real.sinh_pos_iff.mpr hpos)
  nlinarith only [hc, hα', hβ']

end OMA

open Set MeasureTheory OMA.S_mo_222236

namespace OMA

variable {M : Type*} [MetricSpace M]

private noncomputable def coshCoordinate (p a x : M) : ℝ :=
  (Real.cosh (dist x a) - Real.cosh (dist p a)) / Real.sinh (dist p a)

private noncomputable def comparisonCos (p a b : M) : ℝ :=
  Real.cos (hyperbolicComparisonAngle p a b)

private theorem comparisonCos_symm (p a b : M) : comparisonCos p a b = comparisonCos p b a := by
  unfold comparisonCos
  rw [comparison_symm]

private theorem comparisonCos_abs_le_one (x a b : M) : |comparisonCos x a b| ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

private theorem comparisonCos_pair_lower (hcurv : HasCurvatureLowerBoundMinusOne M)
    {x a b y : M} (ha : a ≠ x) (hb : b ≠ x) (hy : y ≠ x) {τ : ℝ} (hτ : 0 ≤ τ)
    (hclose : Real.pi - τ ≤ hyperbolicComparisonAngle x a b) :
    -τ ≤ comparisonCos x a y + comparisonCos x b y := by
  have h := hcurv x a b y ha hb hy
  rw [comparison_symm x y a] at h
  let A := hyperbolicComparisonAngle x a y
  let B := hyperbolicComparisonAngle x b y
  have hAB : B ≤ Real.pi - A + τ := by dsimp [A, B]; linarith
  change -τ ≤ Real.cos A + Real.cos B
  have hA : Real.pi - A ∈ Icc 0 Real.pi :=
    ⟨sub_nonneg.mpr (Real.arccos_le_pi _), sub_le_self _ (Real.arccos_nonneg _)⟩
  have hB : B ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_cases hBA : B ≤ Real.pi - A
  · have hh := Real.strictAntiOn_cos.antitoneOn hB hA hBA
    rw [Real.cos_pi_sub] at hh
    linarith
  have hd := Real.lipschitzWith_cos.dist_le_mul (Real.pi - A) B
  rw [Real.dist_eq, Real.dist_eq, Real.cos_pi_sub, abs_of_nonpos (by linarith : Real.pi - A - B ≤ 0)] at hd
  linarith [(le_abs_self (-Real.cos A - Real.cos B)).trans (by simpa using hd)]

private theorem cosh_hinge_lower (hcurv : HasCurvatureLowerBoundMinusOne M)
    {x q z a : M} (hx : x ≠ z) (hq : q ≠ z) (hqx : q ≠ x) (hax : a ≠ x)
    (h : dist x q = dist x z + dist z q) :
    Real.cosh (dist x a) * Real.cosh (dist x z) -
      comparisonCos x a q * (Real.sinh (dist x a) * Real.sinh (dist x z)) ≤
        Real.cosh (dist z a) := by
  have hq' : 0 < Real.sinh (dist x q) := Real.sinh_pos_iff.mpr (dist_pos.mpr hqx.symm)
  have he : dist z q = dist x q - dist x z := by linarith
  have H := cosh_chord hcurv a x z q hx hq (by simpa only [dist_comm z x] using h)
  rw [dist_comm z x] at H
  have hcos := comparison_cos hax hqx
  change comparisonCos x a q * _ = _ at hcos
  apply le_of_mul_le_mul_right _ hq'
  calc
    _ = Real.cosh (dist x a) * Real.sinh (dist z q) +
        Real.cosh (dist q a) * Real.sinh (dist x z) := by
      rw [he, Real.sinh_sub, dist_comm q a]
      linear_combination -Real.sinh (dist x z) * hcos
    _ ≤ _ := H

private noncomputable def slopeBase (p a x : M) (t : ℝ) : ℝ :=
  (Real.cosh (dist x a) / Real.sinh (dist p a)) * ((Real.cosh t - 1) / t)

private noncomputable def slopeFactor (p a x : M) (t : ℝ) : ℝ :=
  (Real.sinh (dist x a) / Real.sinh (dist p a)) * (Real.sinh t / t)

private theorem slopeBase_nonneg {p a x : M} (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ slopeBase p a x t := by
  have hcos : 1 ≤ Real.cosh t := by
    rw [← Real.cosh_zero]
    exact Real.cosh_le_cosh.mpr (by simp)
  unfold slopeBase
  exact mul_nonneg (div_nonneg (Real.cosh_pos _).le (Real.sinh_nonneg_iff.mpr dist_nonneg))
    (div_nonneg (sub_nonneg.mpr hcos) ht)

private theorem coshCoordinate_slope {p a x y : M} (hap : a ≠ p) (hax : a ≠ x)
    (hyx : y ≠ x) :
    (coshCoordinate p a y - coshCoordinate p a x) / dist x y =
      slopeBase p a x (dist x y) - comparisonCos x a y * slopeFactor p a x (dist x y) := by
  have hd : dist x y ≠ 0 := dist_ne_zero.mpr hyx.symm
  have hA : Real.sinh (dist p a) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hap.symm)).ne'
  have h := comparison_cos hax hyx
  change comparisonCos x a y * _ = _ at h
  unfold coshCoordinate slopeBase slopeFactor
  field_simp [hd, hA]
  rw [dist_comm y a]
  linarith only [h]

private theorem coshCoordinate_slope_near {p a x y : M} (hap : a ≠ p) (hax : a ≠ x)
    (hyx : y ≠ x) {τ : ℝ}
    (h₀ : slopeBase p a x (dist x y) ≤ τ)
    (h₁ : |slopeFactor p a x (dist x y) - 1| ≤ τ) :
    |(coshCoordinate p a y - coshCoordinate p a x) / dist x y +
      comparisonCos x a y| ≤ 2 * τ := by
  let D := dist x y
  let c := comparisonCos x a y
  rw [coshCoordinate_slope hap hax hyx]
  change |slopeBase p a x D - c * slopeFactor p a x D + c| ≤ 2 * τ
  rw [show slopeBase p a x D - c * slopeFactor p a x D + c =
    slopeBase p a x D - c * (slopeFactor p a x D - 1) by ring]
  have hp := mul_le_mul_of_nonneg_right (comparisonCos_abs_le_one x a y)
    (abs_nonneg (slopeFactor p a x D - 1))
  rw [one_mul, ← abs_mul] at hp
  have h := abs_sub (slopeBase p a x D) (c * (slopeFactor p a x D - 1))
  rw [abs_of_nonneg (slopeBase_nonneg D dist_nonneg)] at h
  linarith

private theorem coshCoordinate_hinge_slope_lower {p a x q z : M}
    (hcurv : HasCurvatureLowerBoundMinusOne M)
    (hap : a ≠ p) (hax : a ≠ x) (hx : x ≠ z) (hq : q ≠ z) (hqx : q ≠ x)
    (h : dist x q = dist x z + dist z q) {τ : ℝ}
    (h₁ : |slopeFactor p a x (dist x z) - 1| ≤ τ) :
    -comparisonCos x a q - τ ≤
      (coshCoordinate p a z - coshCoordinate p a x) / dist x z := by
  let D := dist x z
  let den := Real.sinh (dist p a)
  let c := comparisonCos x a q
  have hd : 0 < D := dist_pos.mpr hx
  have hA : 0 < den := Real.sinh_pos_iff.mpr (dist_pos.mpr hap.symm)
  have H := cosh_hinge_lower hcurv hx hq hqx hax h
  have hstep : slopeBase p a x D - c * slopeFactor p a x D ≤
      (coshCoordinate p a z - coshCoordinate p a x) / D := by
    change _ ≤ (coshCoordinate p a z - coshCoordinate p a x) / dist x z
    unfold coshCoordinate slopeBase slopeFactor
    dsimp [D, den, c] at *
    field_simp [hd.ne', hA.ne']
    linarith only [H]
  have hp := mul_le_mul_of_nonneg_right (comparisonCos_abs_le_one x a q)
    (abs_nonneg (slopeFactor p a x D - 1))
  rw [one_mul, ← abs_mul] at hp
  have hneg := (le_abs_self (c * (slopeFactor p a x D - 1))).trans (hp.trans h₁)
  have hbase := slopeBase_nonneg (p := p) (a := a) (x := x) D hd.le
  linarith only [hneg, hbase, hstep]

end OMA

open Set Filter MeasureTheory OMA.S_mo_222236
open scoped Topology

namespace OMA

variable {M : Type*} [MetricSpace M]

private noncomputable def sinhDiv : ℝ → ℝ :=
  Function.update (fun t => Real.sinh t / t) 0 1

private theorem sinhDiv_zero : sinhDiv 0 = 1 := by simp [sinhDiv]

private theorem sinhDiv_of_ne {t : ℝ} (ht : t ≠ 0) :
    sinhDiv t = Real.sinh t / t := Function.update_of_ne ht _ _

private theorem continuous_sinhDiv : Continuous sinhDiv := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    apply continuousAt_update_same.mpr
    simpa only [Real.cosh_zero, Real.sinh_zero, zero_add, sub_zero, smul_eq_mul,
      div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  · exact (continuousAt_update_of_ne ht).mpr
      (Real.continuous_sinh.continuousAt.div continuous_id.continuousAt ht)

private theorem mul_sinhDiv (t : ℝ) : t * sinhDiv t = Real.sinh t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [sinhDiv_of_ne ht, mul_comm, div_mul_cancel₀ _ ht]

private theorem cosh_sub_one (t : ℝ) : Real.cosh t - 1 = t ^ 2 / 2 * sinhDiv (t / 2) ^ 2 := by
  calc
    Real.cosh t - 1 = 2 * (Real.sinh (t / 2)) ^ 2 := by
      rw [show t = 2 * (t / 2) by ring, Real.cosh_two_mul]
      rw [show 2 * (t / 2) / 2 = t / 2 by ring]
      linarith only [Real.cosh_sq_sub_sinh_sq (t / 2)]
    _ = _ := by rw [← mul_sinhDiv]; ring

private theorem slope_control_near_center {p a : M} (ha : a ≠ p) {τ : ℝ} (hτ : 0 < τ) :
    ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ t ∈ Ioo (0 : ℝ) r,
      slopeBase p a x t ≤ τ ∧ |slopeFactor p a x t - 1| ≤ τ := by
  let den := Real.sinh (dist p a)
  have hden : den ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr ha.symm)).ne'
  let F : M × ℝ → ℝ := fun xt => (Real.cosh (dist xt.1 a) / den) *
    ((xt.2 / 2) * sinhDiv (xt.2 / 2) ^ 2)
  let G : M × ℝ → ℝ := fun xt => (Real.sinh (dist xt.1 a) / den) * sinhDiv xt.2
  have hd : Continuous (fun xt : M × ℝ => dist xt.1 a) := continuous_fst.dist continuous_const
  have ht : Continuous (fun xt : M × ℝ => xt.2 / (2 : ℝ)) := continuous_snd.div_const _
  have hF : Continuous F := ((Real.continuous_cosh.comp hd).div_const den).mul
    (ht.mul ((continuous_sinhDiv.comp ht).pow 2))
  have hG : Continuous G := ((Real.continuous_sinh.comp hd).div_const den).mul
    (continuous_sinhDiv.comp continuous_snd)
  have hF₀ : F (p, 0) = 0 := by simp [F]
  have hG₀ : G (p, 0) = 1 := by simp [G, den, sinhDiv_zero, hden]
  obtain ⟨rF, hrF, hF'⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := (p, 0))) τ hτ
  obtain ⟨rG, hrG, hG'⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := (p, 0))) τ hτ
  refine ⟨min rF rG, lt_min hrF hrG, ?_⟩
  intro x hx t ht'
  have hd' : dist (x, t) (p, (0 : ℝ)) < min rF rG := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos ht'.1]
    exact ⟨Metric.mem_ball.mp hx, ht'.2⟩
  have hF'' := hF' ((lt_min_iff.mp hd').1)
  have hG'' := hG' ((lt_min_iff.mp hd').2)
  rw [hF₀, Real.dist_eq, sub_zero] at hF''
  rw [hG₀, Real.dist_eq] at hG''
  have hFE : slopeBase p a x t = F (x, t) := by
    unfold slopeBase
    rw [cosh_sub_one]
    dsimp [F, den]
    field_simp [ht'.1.ne']
  have hGE : slopeFactor p a x t = G (x, t) := by
    simp only [slopeFactor, G, den, sinhDiv_of_ne ht'.1.ne']
  exact ⟨(le_abs_self _).trans (hFE ▸ hF''.le), hGE ▸ hG''.le⟩

private noncomputable def scaledCosine (r u v w : ℝ) : ℝ :=
  (u ^ 2 / 2 * sinhDiv (r * u / 2) ^ 2 * Real.cosh (r * v) +
    v ^ 2 / 2 * sinhDiv (r * v / 2) ^ 2 - w ^ 2 / 2 * sinhDiv (r * w / 2) ^ 2) /
      (u * v * sinhDiv (r * u) * sinhDiv (r * v))

private theorem scaledCosine_zero (w : ℝ) : scaledCosine 0 1 1 w = 1 - w ^ 2 / 2 := by
  simp [scaledCosine, sinhDiv_zero]
  ring

private theorem scaledCosine_continuousAt (w : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => scaledCosine z.1 z.2.1 z.2.2.1 z.2.2.2)
      (0, 1, 1, w) := by
  have hr : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => z.1) := continuous_fst
  have hu : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1) := continuous_fst.comp continuous_snd
  have hv : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hw : Continuous (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hterm {f : ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) :
      Continuous (fun z => f z ^ 2 / 2 * sinhDiv (z.1 * f z / 2) ^ 2) :=
    ((hf.pow 2).div_const _).mul ((continuous_sinhDiv.comp ((hr.mul hf).div_const _)).pow 2)
  have hnum := (((hterm hu).mul (Real.continuous_cosh.comp (hr.mul hv))).add (hterm hv)).sub (hterm hw)
  have hden := (((hu.mul hv).mul (continuous_sinhDiv.comp (hr.mul hu))).mul
    (continuous_sinhDiv.comp (hr.mul hv)))
  exact hnum.continuousAt.div hden.continuousAt (by simp [sinhDiv_zero])

private theorem scaledCosine_identity {r u v : ℝ} (w : ℝ) (hr : r ≠ 0) :
    scaledCosine r u v w =
      (Real.cosh (r * u) * Real.cosh (r * v) - Real.cosh (r * w)) /
        (Real.sinh (r * u) * Real.sinh (r * v)) := by
  have hterm (t : ℝ) : Real.cosh (r * t) - 1 =
      r ^ 2 * (t ^ 2 / 2 * sinhDiv (r * t / 2) ^ 2) := by rw [cosh_sub_one]; ring
  have hnum : Real.cosh (r * u) * Real.cosh (r * v) - Real.cosh (r * w) =
      r ^ 2 * (u ^ 2 / 2 * sinhDiv (r * u / 2) ^ 2 * Real.cosh (r * v) +
        v ^ 2 / 2 * sinhDiv (r * v / 2) ^ 2 - w ^ 2 / 2 * sinhDiv (r * w / 2) ^ 2) := by
    linear_combination Real.cosh (r * v) * hterm u + hterm v - hterm w
  have hden : Real.sinh (r * u) * Real.sinh (r * v) =
      r ^ 2 * (u * v * sinhDiv (r * u) * sinhDiv (r * v)) := by
    rw [← mul_sinhDiv (r * u), ← mul_sinhDiv (r * v)]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]
  rfl

private theorem comparisonCos_scaled {p a b : M} (ha : a ≠ p) (hb : b ≠ p)
    {r : ℝ} (hr : 0 < r) :
    comparisonCos p a b =
      scaledCosine r (dist p a / r) (dist p b / r) (dist a b / r) := by
  rw [scaledCosine_identity _ hr.ne', mul_div_cancel₀ _ hr.ne', mul_div_cancel₀ _ hr.ne',
    mul_div_cancel₀ _ hr.ne']
  have h := comparison_cos ha hb
  exact (eq_div_iff (mul_ne_zero
    (Real.sinh_pos_iff.mpr (dist_pos.mpr ha.symm)).ne'
    (Real.sinh_pos_iff.mpr (dist_pos.mpr hb.symm)).ne')).mpr h

private theorem regular_comparison_anchors {n : ℕ} {p : M} (hp : IsRegularPoint n p)
    {ι : Type*} [Finite ι] (v : ι → Euclidean n) (hv : ∀ i, ‖v i‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ a : ι → M, (∀ i, a i ≠ p) ∧
      ∀ i j, |comparisonCos p (a i) (a j) - inner ℝ (v i) (v j)| < τ := by
  classical
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have hlim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdata (k : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ e k ∧ ∃ a : ι → M,
      (∀ i, |dist p (a i) / r - 1| ≤ 2 * e k) ∧
      ∀ i j, |dist (a i) (a j) / r - dist (v i) (v j)| ≤ 3 * e k := by
    obtain ⟨r₀, hr₀, hf⟩ := hp (e k) (he k)
    let r := min (r₀ / 2) (e k)
    have hr : 0 < r := lt_min (half_pos hr₀) (he k)
    have hrr : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    obtain ⟨f, hfp, _, hdist, hdense⟩ := hf r hr hrr
    have hva (i : ι) : v i ∈ Metric.closedBall (0 : Euclidean n) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hv]
    choose a ha hfa using fun i => hdense (v i) (hva i)
    refine ⟨r, hr, min_le_right _ _, a, ?_, ?_⟩
    · intro i
      have h₁ := hdist p (Metric.mem_closedBall_self hr.le) (a i) (ha i)
      rw [hfp, dist_comm 0 (f (a i)), abs_sub_comm] at h₁
      have h₂ := (abs_dist_sub_le (f (a i)) (v i) (0 : Euclidean n)).trans_lt (hfa i)
      rw [dist_zero_right (v i), hv] at h₂
      have h₁' := abs_lt.mp h₁
      have h₂' := abs_lt.mp h₂
      exact (abs_lt.mpr ⟨by linarith, by linarith⟩).le
    · intro i j
      have h₁ := hdist (a i) (ha i) (a j) (ha j)
      have h₂ := (abs_dist_sub_le (f (a i)) (v i) (f (a j))).trans_lt (hfa i)
      have h₃ := (abs_dist_sub_le (f (a j)) (v j) (v i)).trans_lt (hfa j)
      rw [dist_comm (f (a j)) (v i), dist_comm (v j) (v i)] at h₃
      have h₁' := abs_lt.mp h₁
      have h₂' := abs_lt.mp h₂
      have h₃' := abs_lt.mp h₃
      exact (abs_lt.mpr ⟨by linarith, by linarith⟩).le
  choose r hr hre a ha hab using hdata
  have hclose {g : ℕ → ℝ} {u C : ℝ} (hC : 0 < C)
      (h : ∀ k, |g k - u| ≤ C * e k) : Tendsto g atTop (𝓝 u) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / C) (div_pos hε hC)
    refine ⟨N, fun k hk => ?_⟩
    have hh := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (he k)] at hh
    rw [Real.dist_eq]
    have hm := mul_lt_mul_of_pos_right hh hC
    rw [div_mul_cancel₀ _ hC.ne', mul_comm (e k)] at hm
    exact (h k).trans_lt hm
  have hr' : Tendsto r atTop (𝓝 0) := hclose zero_lt_one (by
    intro k
    simpa [abs_of_pos (hr k)] using hre k)
  have hu (i : ι) : Tendsto (fun k => dist p (a k i) / r k) atTop (𝓝 1) :=
    hclose (by norm_num) (fun k => ha k i)
  have hw (i j : ι) : Tendsto (fun k => dist (a k i) (a k j) / r k) atTop (𝓝 (dist (v i) (v j))) :=
    hclose (by norm_num) (fun k => hab k i j)
  have hpos (i : ι) : ∀ᶠ k in atTop, a k i ≠ p := by
    filter_upwards [(hu i).eventually (lt_mem_nhds zero_lt_one)] with k hk
    intro h
    change 0 < dist p (a k i) / r k at hk
    simp [h] at hk
  have hcos (i j : ι) : ∀ᶠ k in atTop,
      |comparisonCos p (a k i) (a k j) - inner ℝ (v i) (v j)| < τ := by
    have heq : 1 - dist (v i) (v j) ^ 2 / 2 = inner ℝ (v i) (v j) := by
      rw [dist_eq_norm, norm_sub_sq_real, hv, hv]
      ring
    have hh := (scaledCosine_continuousAt (dist (v i) (v j))).tendsto.comp
      (hr'.prodMk_nhds ((hu i).prodMk_nhds ((hu j).prodMk_nhds (hw i j))))
    have ht : Tendsto (fun k => scaledCosine (r k) (dist p (a k i) / r k)
        (dist p (a k j) / r k) (dist (a k i) (a k j) / r k))
        atTop (𝓝 (inner ℝ (v i) (v j))) := by
      change Tendsto (fun k => scaledCosine (r k) (dist p (a k i) / r k)
        (dist p (a k j) / r k) (dist (a k i) (a k j) / r k))
        atTop (𝓝 (scaledCosine 0 1 1 (dist (v i) (v j)))) at hh
      rwa [scaledCosine_zero, heq] at hh
    filter_upwards [hpos i, hpos j, Metric.tendsto_nhds.mp ht τ hτ] with k hi hj hk
    rwa [comparisonCos_scaled hi hj (hr k), ← Real.dist_eq]
  have hP := Filter.eventually_all.mpr hpos
  have hQ := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hcos i))
  obtain ⟨k, hkP, hkQ⟩ := (hP.and hQ).exists
  exact ⟨a k, hkP, hkQ⟩

end OMA

open Set Filter OMA.S_mo_222236

namespace OMA

variable {M : Type*} [MetricSpace M]

private noncomputable def coshChart {n : ℕ} (p : M) (a : Fin n → M) (x : M) : Euclidean n :=
  WithLp.toLp 2 (fun i => coshCoordinate p (a i) x)

private theorem coshChart_continuous {n : ℕ} (p : M) (a : Fin n → M) :
    Continuous (coshChart p a) :=
  (PiLp.continuous_toLp _ _).comp (continuous_pi fun _ =>
    ((Real.continuous_cosh.comp (continuous_id.dist continuous_const)).sub continuous_const).div_const _)

private theorem euclidean_norm_bound {n : ℕ} (z : Euclidean n) {d : ℝ}
    (hd : 0 ≤ d) (hz : ∀ i, |z i| ≤ d) : ‖z‖ ≤ ((n : ℝ) + 1) * d := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have hs : (∑ i, ‖z i‖ ^ 2) ≤ (n : ℝ) * d ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, d ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
      _ = _ := by simp
  have hs' : (n : ℝ) * d ^ 2 ≤ (((n : ℝ) + 1) * d) ^ 2 := by
    have h := mul_nonneg (sq_nonneg d) (show 0 ≤ (n : ℝ) ^ 2 + n + 1 by positivity)
    linarith only [h]
  exact hs.trans hs'

private theorem coshCoordinate_pair_slope_upper (hcurv : HasCurvatureLowerBoundMinusOne M)
    {p a b x y : M}
    (hap : a ≠ p) (hbp : b ≠ p) (hax : a ≠ x) (hbx : b ≠ x) (hyx : y ≠ x)
    {τ : ℝ} (hτ : 0 ≤ τ) (hangle : Real.pi - τ ≤ hyperbolicComparisonAngle x a b)
    (ha : slopeBase p a x (dist x y) ≤ τ ∧ |slopeFactor p a x (dist x y) - 1| ≤ τ)
    (hb : slopeBase p b x (dist x y) ≤ τ ∧ |slopeFactor p b x (dist x y) - 1| ≤ τ) :
    (coshCoordinate p a y - coshCoordinate p a x) / dist x y +
      (coshCoordinate p b y - coshCoordinate p b x) / dist x y ≤ 5 * τ := by
  have ha' := (abs_le.mp (coshCoordinate_slope_near hap hax hyx ha.1 ha.2)).2
  have hb' := (abs_le.mp (coshCoordinate_slope_near hbp hbx hyx hb.1 hb.2)).2
  have hab := comparisonCos_pair_lower hcurv hax hbx hyx hτ hangle
  linarith only [ha', hb', hab]

private theorem coshChart_step {n : ℕ} {p x q y : M} (hcurv : HasCurvatureLowerBoundMinusOne M)
    (a b : Fin n → M) (v : Euclidean n) (hxy : x ≠ y) (hqy : q ≠ y) (hqx : q ≠ x)
    (hpath : dist x q = dist x y + dist y q) {τ : ℝ} (hτ : 0 ≤ τ)
    (ha : ∀ i, a i ≠ p ∧ a i ≠ x) (hb : ∀ i, b i ≠ p ∧ b i ≠ x)
    (hangle : ∀ i, Real.pi - τ ≤ hyperbolicComparisonAngle x (a i) (b i))
    (hsa : ∀ i, slopeBase p (a i) x (dist x y) ≤ τ ∧
      |slopeFactor p (a i) x (dist x y) - 1| ≤ τ)
    (hsb : ∀ i, slopeBase p (b i) x (dist x y) ≤ τ ∧
      |slopeFactor p (b i) x (dist x y) - 1| ≤ τ)
    (hmodel : ∀ i, |comparisonCos x (a i) q + v i| ≤ τ ∧
      |comparisonCos x (b i) q - v i| ≤ τ) :
    dist (coshChart p a y) (coshChart p a x + dist x y • v) ≤
      ((n : ℝ) + 1) * (7 * τ * dist x y) := by
  rw [dist_eq_norm]
  have hd : 0 < dist x y := dist_pos.mpr hxy
  apply euclidean_norm_bound _ (by positivity)
  intro i
  have hsum :=
    coshCoordinate_pair_slope_upper hcurv (ha i).1 (hb i).1 (ha i).2 (hb i).2 hxy.symm hτ
      (hangle i) (hsa i) (hsb i)
  have ha' := coshCoordinate_hinge_slope_lower hcurv (ha i).1 (ha i).2 hxy hqy hqx hpath (hsa i).2
  have hb' := coshCoordinate_hinge_slope_lower hcurv (hb i).1 (hb i).2 hxy hqy hqx hpath (hsb i).2
  have hma := (abs_le.mp (hmodel i).1).2
  have hmb := (abs_le.mp (hmodel i).2).2
  have hlo : v i - 7 * τ ≤ (coshCoordinate p (a i) y - coshCoordinate p (a i) x) / dist x y := by
    linarith only [hτ, hma, ha']
  have hhi : (coshCoordinate p (a i) y - coshCoordinate p (a i) x) / dist x y ≤ v i + 7 * τ := by
    linarith only [hsum, hmb, hb']
  have hl := (le_div_iff₀ hd).mp hlo
  have hh := (div_le_iff₀ hd).mp hhi
  change |coshCoordinate p (a i) y - (coshCoordinate p (a i) x + dist x y * v i)| ≤ 7 * τ * dist x y
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hh]⟩

private theorem geodesic_step
    (hgeo : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ IsGeodesicSegment γ)
    {x q : M} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (dist x q)) :
    ∃ y, dist x y = t ∧ dist y q = dist x q - t := by
  have hd : 0 < dist x q := ht.1.trans ht.2
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := hgeo x q
  let u := t / dist x q
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht.1 hd).le, (div_le_one₀ hd).mpr ht.2.le⟩
  refine ⟨γ u, ?_, ?_⟩
  · have h := hγ 0 (by simp) u hu
    rw [hγ₀, hγ₁, zero_sub, abs_neg, abs_of_nonneg hu.1] at h
    exact h.trans (div_mul_cancel₀ _ hd.ne')
  · have h := hγ u hu 1 (by simp)
    rw [hγ₀, hγ₁, abs_of_nonpos (sub_nonpos.mpr hu.2)] at h
    rw [h, neg_sub, sub_mul, one_mul]
    exact congrArg (fun s => dist x q - s) (div_mul_cancel₀ _ hd.ne')

private theorem comparisonAngle_continuousAt {p a b : M} (ha : a ≠ p) (hb : b ≠ p) :
    ContinuousAt (fun x => hyperbolicComparisonAngle x a b) p := by
  have ha' : Continuous (fun x : M => dist x a) := continuous_id.dist continuous_const
  have hb' : Continuous (fun x : M => dist x b) := continuous_id.dist continuous_const
  have hden := (Real.continuous_sinh.comp ha').mul (Real.continuous_sinh.comp hb')
  have hnum := ((Real.continuous_cosh.comp ha').mul (Real.continuous_cosh.comp hb')).sub
    (continuous_const (y := Real.cosh (dist a b)))
  exact Real.continuous_arccos.continuousAt.comp (hnum.continuousAt.div hden.continuousAt
    (mul_ne_zero (Real.sinh_pos_iff.mpr (dist_pos.mpr ha.symm)).ne'
      (Real.sinh_pos_iff.mpr (dist_pos.mpr hb.symm)).ne'))

private theorem comparisonCos_continuousAt {p a b : M} (ha : a ≠ p) (hb : b ≠ p) :
    ContinuousAt (fun x => comparisonCos x a b) p :=
  Real.continuous_cos.continuousAt.comp (comparisonAngle_continuousAt ha hb)

private theorem comparisonAngle_near_pi {τ : ℝ} (hτ : 0 < τ) :
    ∃ κ > (0 : ℝ), ∀ {x a b : M}, |comparisonCos x a b - (-1)| < κ →
      Real.pi - τ < hyperbolicComparisonAngle x a b := by
  obtain ⟨κ, hκ, hc⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_arccos.continuousAt (x := -1)) τ hτ
  refine ⟨κ, hκ, fun {x a b} h => ?_⟩
  have h' := hc (by rwa [Real.dist_eq] : dist (comparisonCos x a b) (-1) < κ)
  have hangle : hyperbolicComparisonAngle x a b ∈ Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [Real.dist_eq, Real.arccos_neg_one, comparisonCos,
    Real.arccos_cos hangle.1 hangle.2] at h'
  linarith [(abs_lt.mp h').1]

private theorem eventually_anchor_slopes {p a : M} (ha : a ≠ p) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ z : M × ℝ in 𝓝 (p, (0 : ℝ)), a ≠ z.1 ∧ (0 < z.2 →
      slopeBase p a z.1 z.2 ≤ τ ∧ |slopeFactor p a z.1 z.2 - 1| ≤ τ) := by
  obtain ⟨r, hr, hs⟩ := slope_control_near_center ha hτ
  have hcont : Continuous (fun z : M × ℝ => dist z.1 a) := continuous_fst.dist continuous_const
  have hne := (hcont.continuousAt (x := (p, (0 : ℝ)))).eventually
    (lt_mem_nhds (dist_pos.mpr ha.symm))
  filter_upwards [hne, Metric.ball_mem_nhds (p, (0 : ℝ)) hr] with z hz hmem
  change 0 < dist z.1 a at hz
  refine ⟨(dist_pos.mp hz).symm, fun ht => ?_⟩
  have h := Metric.mem_ball.mp hmem
  rw [Prod.dist_eq, max_lt_iff] at h
  have hn : dist z.2 (0 : ℝ) = z.2 := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]
  exact hs z.1 h.1 z.2 ⟨ht, hn ▸ h.2⟩

private theorem uniform_coshChart_steps {n : ℕ} {ι : Type*} [Finite ι] {p : M}
    (hgeo : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ IsGeodesicSegment γ)
    (hcurv : HasCurvatureLowerBoundMinusOne M)
    (a b : Fin n → M) (q : ι → M) (v : ι → Euclidean n)
    (ha : ∀ i, a i ≠ p) (hb : ∀ i, b i ≠ p) (hq : ∀ k, q k ≠ p)
    {τ : ℝ} (hτ : 0 < τ)
    (hangle : ∀ i, Real.pi - τ < hyperbolicComparisonAngle p (a i) (b i))
    (hmodelA : ∀ i k, |comparisonCos p (a i) (q k) + v k i| < τ)
    (hmodelB : ∀ i k, |comparisonCos p (b i) (q k) - v k i| < τ) :
    ∃ R > (0 : ℝ), ∀ x ∈ Metric.ball p R, ∀ k t, t ∈ Ioo (0 : ℝ) R →
      ∃ y, dist y x = t ∧ dist (coshChart p a y) (coshChart p a x + t • v k) ≤
        ((n : ℝ) + 1) * (7 * τ * t) := by
  let o : M × ℝ := (p, 0)
  have hang (i : Fin n) : ∀ᶠ z : M × ℝ in 𝓝 o,
      Real.pi - τ < hyperbolicComparisonAngle z.1 (a i) (b i) := by
    have hh := (comparisonAngle_continuousAt (ha i) (hb i)).comp
      (show ContinuousAt (Prod.fst : M × ℝ → M) o from continuous_fst.continuousAt)
    have hcont : ContinuousAt (fun z : M × ℝ => hyperbolicComparisonAngle z.1 (a i) (b i)) o := hh
    exact hcont.eventually (lt_mem_nhds (hangle i))
  have hma (i : Fin n) (k : ι) : ∀ᶠ z : M × ℝ in 𝓝 o,
      |comparisonCos z.1 (a i) (q k) + v k i| < τ := by
    have hh := (comparisonCos_continuousAt (ha i) (hq k)).comp
      (show ContinuousAt (Prod.fst : M × ℝ → M) o from continuous_fst.continuousAt)
    have H : ContinuousAt (fun z : M × ℝ => comparisonCos z.1 (a i) (q k) + v k i) o :=
      hh.add continuousAt_const
    exact H.abs.eventually (gt_mem_nhds (hmodelA i k))
  have hmb (i : Fin n) (k : ι) : ∀ᶠ z : M × ℝ in 𝓝 o,
      |comparisonCos z.1 (b i) (q k) - v k i| < τ := by
    have hh := (comparisonCos_continuousAt (hb i) (hq k)).comp
      (show ContinuousAt (Prod.fst : M × ℝ → M) o from continuous_fst.continuousAt)
    have H : ContinuousAt (fun z : M × ℝ => comparisonCos z.1 (b i) (q k) - v k i) o :=
      hh.sub continuousAt_const
    exact H.abs.eventually (gt_mem_nhds (hmodelB i k))
  have hq' (k : ι) : ∀ᶠ z : M × ℝ in 𝓝 o, z.2 < dist z.1 (q k) := by
    have hc : Continuous (fun z : M × ℝ => dist z.1 (q k) - z.2) :=
      (continuous_fst.dist continuous_const).sub continuous_snd
    have hp : 0 < dist o.1 (q k) - o.2 := by
      change 0 < dist p (q k) - 0
      simpa only [sub_zero] using dist_pos.mpr (hq k).symm
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with z hz
    exact sub_pos.mp hz
  have ha' := Filter.eventually_all.mpr fun i => eventually_anchor_slopes (ha i) hτ
  have hb' := Filter.eventually_all.mpr fun i => eventually_anchor_slopes (hb i) hτ
  have hmA := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hma i)
  have hmB := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hmb i)
  have Hall := ha'.and (hb'.and ((Filter.eventually_all.mpr hang).and
    (hmA.and (hmB.and (Filter.eventually_all.mpr hq')))))
  obtain ⟨R, hR, hR'⟩ := Metric.mem_nhds_iff.mp Hall
  refine ⟨R, hR, ?_⟩
  intro x hx k t ht
  have hmem : (x, t) ∈ Metric.ball o R := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hx, by
      change dist t (0 : ℝ) < R
      simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2⟩
  obtain ⟨hax, hbx, hangx, hmAx, hmBx, hqx⟩ := hR' hmem
  obtain ⟨y, hxy, hyq⟩ := geodesic_step hgeo (x := x) (q := q k) (t := t) ⟨ht.1, hqx k⟩
  refine ⟨y, by rw [dist_comm, hxy], ?_⟩
  have hxy' : x ≠ y := dist_pos.mp (hxy ▸ ht.1)
  have hyq' : q k ≠ y := (dist_pos.mp (hyq ▸ sub_pos.mpr (hqx k))).symm
  have hxq' : q k ≠ x := (dist_pos.mp (ht.1.trans (hqx k))).symm
  have hpath : dist x (q k) = dist x y + dist y (q k) := by rw [hxy, hyq]; ring
  have hstep := coshChart_step hcurv a b (v k) hxy' hyq' hxq' hpath hτ.le
    (fun i => ⟨ha i, (hax i).1⟩) (fun i => ⟨hb i, (hbx i).1⟩) (fun i => (hangx i).le)
    (fun i => hxy.symm ▸ (hax i).2 ht.1) (fun i => hxy.symm ▸ (hbx i).2 ht.1)
    (fun i => ⟨(hmAx i k).le, (hmBx i k).le⟩)
  simpa only [hxy] using hstep

end OMA

open Set Filter OMA.S_mo_222236
open scoped Topology

namespace OMA

variable {M : Type*} [MetricSpace M]

private noncomputable def signedBasis {n : ℕ} (i : Fin n ⊕ Fin n) : Euclidean n :=
  Sum.elim (fun j => -EuclideanSpace.single j 1) (fun j => EuclideanSpace.single j 1) i

private theorem signedBasis_norm {n : ℕ} (i : Fin n ⊕ Fin n) : ‖signedBasis i‖ = 1 := by
  cases i <;> simp [signedBasis]

private theorem inner_neg_basis {n : ℕ} (v : Euclidean n) (i : Fin n) :
    inner ℝ (signedBasis (.inl i)) v = -v i := by
  simp [signedBasis, EuclideanSpace.inner_single_left]

private theorem inner_pos_basis {n : ℕ} (v : Euclidean n) (i : Fin n) :
    inner ℝ (signedBasis (.inr i)) v = v i := by
  simp [signedBasis, EuclideanSpace.inner_single_left]

private theorem regular_coshChart_steps {n : ℕ} {p : M} (hp : IsRegularPoint n p)
    (hgeo : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ IsGeodesicSegment γ)
    (hcurv : HasCurvatureLowerBoundMinusOne M) {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) :
    ∃ a : Fin n ⊕ Fin n → M, (∀ i, a i ≠ p) ∧
      (∀ i j, |comparisonCos p (a i) (a j) - inner ℝ (signedBasis i) (signedBasis j)| < τ) ∧
      ∃ R > (0 : ℝ), ∀ x ∈ Metric.ball p R, ∀ w : Euclidean n, ‖w‖ = 1 →
        ∀ t ∈ Ioo (0 : ℝ) R, ∃ y : M, dist y x = t ∧
          dist (coshChart p (a ∘ Sum.inl) y) (coshChart p (a ∘ Sum.inl) x + t • w) ≤
            (7 * ((n : ℝ) + 1) * τ + ρ) * t := by
  classical
  let S := Metric.sphere (0 : Euclidean n) 1
  have hS : IsCompact S := isCompact_sphere _ _
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover
    (fun v : S => Metric.ball (v : Euclidean n) ρ) (fun _ => Metric.isOpen_ball) (by
      intro w hw
      exact mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self hρ⟩)
  let ι := (Fin n ⊕ Fin n) ⊕ (↑s : Type)
  let v : ι → Euclidean n := Sum.elim signedBasis (fun i => i.val.val)
  have hv (i : ι) : ‖v i‖ = 1 := by
    cases i with
    | inl j => exact signedBasis_norm j
    | inr j => simpa [v, S, Metric.mem_sphere, dist_zero_right] using j.val.property
  have hnet (w : Euclidean n) (hw : ‖w‖ = 1) : ∃ i : ι, dist (v i) w < ρ := by
    have hw' : w ∈ S := by simpa [S, Metric.mem_sphere, dist_zero_right] using hw
    have hc := hs hw'
    simp only [mem_iUnion] at hc
    obtain ⟨i, hi, hw⟩ := hc
    exact ⟨Sum.inr ⟨i, hi⟩, by simpa [v, dist_comm] using Metric.mem_ball.mp hw⟩
  obtain ⟨κ, hκ, hκ'⟩ := comparisonAngle_near_pi (M := M) hτ
  obtain ⟨A, hA, hcomp⟩ := regular_comparison_anchors hp v hv (lt_min hκ hτ)
  let a : Fin n ⊕ Fin n → M := A ∘ Sum.inl
  let a₁ : Fin n → M := a ∘ Sum.inl
  let a₂ : Fin n → M := a ∘ Sum.inr
  have hpair (i : Fin n) : Real.pi - τ < hyperbolicComparisonAngle p (a₁ i) (a₂ i) := by
    have H := (lt_min_iff.mp (hcomp (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr i)))).1
    have he : inner ℝ (signedBasis (Sum.inl i)) (signedBasis (Sum.inr i)) = -1 := by
      rw [inner_neg_basis]
      simp [signedBasis, EuclideanSpace.single_apply]
    change |comparisonCos p (a₁ i) (a₂ i) -
      inner ℝ (signedBasis (Sum.inl i)) (signedBasis (Sum.inr i))| < κ at H
    exact hκ' (by simpa only [he] using H)
  have hA₁ (i : Fin n) (k : ι) : |comparisonCos p (a₁ i) (A k) + v k i| < τ := by
    have h := (lt_min_iff.mp (hcomp (Sum.inl (Sum.inl i)) k)).2
    change |comparisonCos p (a₁ i) (A k) - inner ℝ (signedBasis (Sum.inl i)) (v k)| < τ at h
    simpa only [inner_neg_basis, sub_neg_eq_add] using h
  have hA₂ (i : Fin n) (k : ι) : |comparisonCos p (a₂ i) (A k) - v k i| < τ := by
    have h := (lt_min_iff.mp (hcomp (Sum.inl (Sum.inr i)) k)).2
    change |comparisonCos p (a₂ i) (A k) - inner ℝ (signedBasis (Sum.inr i)) (v k)| < τ at h
    simpa only [inner_pos_basis] using h
  obtain ⟨R, hR, hsteps⟩ := uniform_coshChart_steps hgeo hcurv a₁ a₂ A v
    (fun i => hA _) (fun i => hA _) hA hτ hpair hA₁ hA₂
  refine ⟨a, fun _ => hA _, fun i j => (lt_min_iff.mp (hcomp (Sum.inl i) (Sum.inl j))).2,
    R, hR, ?_⟩
  intro x hx w hw t ht
  obtain ⟨k, hk⟩ := hnet w hw
  obtain ⟨y, hy, hstep⟩ := hsteps x hx k t ht
  refine ⟨y, hy, ?_⟩
  have he : dist (coshChart p a₁ x + t • v k) (coshChart p a₁ x + t • w) =
      t * dist (v k) w := by
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht.1]
  have h := dist_triangle (coshChart p a₁ y) (coshChart p a₁ x + t • v k)
    (coshChart p a₁ x + t • w)
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left hk.le ht.1.le
  linarith only [h, hstep, hh]

end OMA


open Set MeasureTheory OMA.S_mo_222236

namespace OMA

variable {M : Type*} [MetricSpace M] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

private theorem image_closedBall_of_descent [ProperSpace M] {F : M → E}
    (hcontinuous : Continuous F) {U : Set M} {c : ℝ} (hc : 0 < c)
    (hdesc : ∀ x ∈ U, ∀ b : E, b ≠ F x → ∀ r > (0 : ℝ), ∃ y : M,
      dist y x < r ∧ dist (F y) b + c * dist y x < dist (F x) b)
    {x : M} {R : ℝ} (hR : 0 < R) (hsub : Metric.closedBall x R ⊆ U)
    {b : E} (hb : dist (F x) b < c * R) :
    ∃ y ∈ Metric.closedBall x R, F y = b ∧ dist y x ≤ dist (F x) b / c := by
  let f : M → ℝ := fun z => dist (F z) b + c * dist z x
  have hf : Continuous f := (hcontinuous.dist continuous_const).add
    (continuous_const.mul (continuous_id.dist continuous_const))
  have hx : x ∈ Metric.closedBall x R := Metric.mem_closedBall_self hR.le
  obtain ⟨y, hy, hmin⟩ := (isCompact_closedBall x R).exists_isMinOn ⟨x, hx⟩ hf.continuousOn
  have hxy : dist (F y) b + c * dist y x ≤ dist (F x) b := by
    have h := hmin hx
    simpa [f] using h
  have hyx : dist y x ≤ dist (F x) b / c := by
    apply (le_div_iff₀ hc).mpr
    linarith [dist_nonneg (x := F y) (y := b)]
  refine ⟨y, hy, ?_, hyx⟩
  by_contra he
  have hyR : dist y x < R := hyx.trans_lt ((div_lt_iff₀ hc).mpr (by simpa [mul_comm] using hb))
  obtain ⟨z, hzy, hz⟩ := hdesc y (hsub hy) b (Ne.symm he)
    (R - dist y x) (sub_pos.mpr hyR)
  have hd := dist_triangle z y x
  have hzR : z ∈ Metric.closedBall x R := by
    change dist z x ≤ R
    linarith
  have h := hmin hzR
  change dist (F y) b + c * dist y x ≤ dist (F z) b + c * dist z x at h
  have hd' := mul_le_mul_of_nonneg_left hd hc.le
  linarith

private def HasDirectionalSteps (F : M → E) (U : Set M) (θ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ v : E, ‖v‖ = 1 → ∃ R > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) R,
    ∃ y : M, dist y x = t ∧ dist (F y) (F x + t • v) ≤ θ * t

private theorem descent_of_directional_steps {F : M → E} {U : Set M} {θ c : ℝ}
    (hsteps : HasDirectionalSteps F U θ) (hc : c + θ < 1) :
    ∀ x ∈ U, ∀ b : E, b ≠ F x → ∀ r > (0 : ℝ), ∃ y : M,
      dist y x < r ∧ dist (F y) b + c * dist y x < dist (F x) b := by
  intro x hx b hb r hr
  let d := dist (F x) b
  have hd : 0 < d := dist_pos.mpr hb.symm
  let v := d⁻¹ • (b - F x)
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le),
      ← dist_eq_norm, dist_comm b, inv_mul_cancel₀ hd.ne']
  obtain ⟨R, hR, hstep⟩ := hsteps x hx v hv
  let t := min (r / 2) (min (R / 2) d)
  have ht : 0 < t := lt_min (half_pos hr) (lt_min (half_pos hR) hd)
  have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have htR : t < R := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR)
  have htd : t ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨y, hdy, hfy⟩ := hstep t ⟨ht, htR⟩
  have he : dist (F x + t • v) b = d - t := by
    have hdv : d • v = b - F x := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    have he' : F x + t • v - b = (t - d) • v := by
      rw [sub_smul, hdv]
      abel
    rw [dist_eq_norm, he', norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr htd)]
    ring
  have h := dist_triangle (F y) (F x + t • v) b
  rw [he] at h
  refine ⟨y, hdy.trans_lt htr, ?_⟩
  rw [hdy]
  have hδ := mul_lt_mul_of_pos_right hc ht
  linarith

private theorem open_image_of_descent [ProperSpace M] {F : M → E}
    (hcontinuous : Continuous F) {U : Set M} {c : ℝ} (hc : 0 < c)
    (hdesc : ∀ x ∈ U, ∀ b : E, b ≠ F x → ∀ r > (0 : ℝ), ∃ y : M,
      dist y x < r ∧ dist (F y) b + c * dist y x < dist (F x) b)
    {V : Set M} (hV : IsOpen V) (hsub : V ⊆ U) :
    IsOpen (F '' V) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV x hx
  have hRV' : Metric.closedBall x (R / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRV
  refine ⟨c * (R / 2), mul_pos hc (half_pos hR), ?_⟩
  intro b hb
  obtain ⟨y, hy, rfl, _⟩ := image_closedBall_of_descent hcontinuous hc hdesc
    (half_pos hR) (hRV'.trans hsub) (by simpa only [dist_comm] using Metric.mem_ball.mp hb)
  exact ⟨y, hRV' hy, rfl⟩

private theorem chart_of_uniform_steps [ProperSpace M] {F : M → E}
    (hcontinuous : Continuous F) (p : M) {R T θ c : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hθ : 0 ≤ θ) (hc : 0 < c) (hct : c + θ < 1)
    (hinj : InjOn F (Metric.ball p R))
    (hsteps : ∀ x ∈ Metric.ball p R, ∀ v : E, ‖v‖ = 1 → ∀ t ∈ Ioo (0 : ℝ) T,
      ∃ y : M, dist y x = t ∧ dist (F y) (F x + t • v) ≤ θ * t) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ Metric.ball p 1 ∧ IsOpen (F '' V) ∧
      ∀ x ∈ V, ∀ y ∈ V,
        dist x y ≤ dist (F x) (F y) / c ∧
        (1 - θ / c) * dist (F x) (F y) ≤ dist x y := by
  have hs : HasDirectionalSteps F (Metric.ball p R) θ :=
    fun x hx v hv => ⟨T, hT, hsteps x hx v hv⟩
  have hd := descent_of_directional_steps hs hct
  let H := min T (min (R / 4) (c * (R / 2)))
  have hH : 0 < H := lt_min hT (lt_min (by positivity) (by positivity))
  let V := Metric.ball p (min (R / 4) 1) ∩ F ⁻¹' Metric.ball (F p) (H / 2)
  have hV : IsOpen V := Metric.isOpen_ball.inter (hcontinuous.isOpen_preimage _ Metric.isOpen_ball)
  have hVR (x : M) (hx : x ∈ V) : dist x p < R / 4 :=
    (Metric.mem_ball.mp hx.1).trans_le (min_le_left _ _)
  have hVsub : V ⊆ Metric.ball p R := fun x hx =>
    Metric.mem_ball.mpr ((hVR x hx).trans (by linarith))
  refine ⟨V, hV, ⟨Metric.mem_ball_self (lt_min (by positivity) (by norm_num)),
    Metric.mem_ball_self (half_pos hH)⟩,
    fun x hx => Metric.mem_ball.mpr ((Metric.mem_ball.mp hx.1).trans_le (min_le_right _ _)),
    open_image_of_descent hcontinuous hc hd hV hVsub, ?_⟩
  intro x hx y hy
  have hD : dist (F x) (F y) < H := by
    have h := dist_triangle (F x) (F p) (F y)
    have hx' := Metric.mem_ball.mp hx.2
    have hy' := Metric.mem_ball.mp hy.2
    rw [dist_comm (F p)] at h
    linarith
  have hbound {u v : M} (hu : dist u p < R / 2) (hv : v ∈ Metric.ball p R)
      (he : dist (F u) (F v) < c * (R / 2)) :
      dist u v ≤ dist (F u) (F v) / c := by
    have hball : Metric.closedBall u (R / 2) ⊆ Metric.ball p R := by
      intro z hz
      have hz' := Metric.mem_closedBall.mp hz
      have h := dist_triangle z u p
      apply Metric.mem_ball.mpr
      linarith
    obtain ⟨z, hz, hFz, hdz⟩ := image_closedBall_of_descent hcontinuous hc hd
      (half_pos hR) hball he
    rw [hinj (hball hz) hv hFz, dist_comm v u] at hdz
    exact hdz
  have hVR' : ∀ z ∈ V, dist z p < R / 2 :=
    fun z hz => (hVR z hz).trans (by linarith)
  refine ⟨hbound (hVR' x hx) (hVsub hy)
      (hD.trans_le ((min_le_right _ _).trans (min_le_right _ _))), ?_⟩
  let d := dist (F x) (F y)
  by_cases he : d = 0
  · change (1 - θ / c) * d ≤ _
    rw [he, mul_zero]
    exact dist_nonneg
  have hdp : 0 < d := lt_of_le_of_ne dist_nonneg (Ne.symm he)
  let v := d⁻¹ • (F y - F x)
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdp.le),
      ← dist_eq_norm, dist_comm (F y), inv_mul_cancel₀ hdp.ne']
  obtain ⟨z, hz, hFz⟩ := hsteps x (hVsub hx) v hv d ⟨hdp, hD.trans_le (min_le_left _ _)⟩
  have hve : F x + d • v = F y := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hdp.ne', one_smul]
    abel
  rw [hve] at hFz
  have hzR : dist z p < R / 2 := by
    have hh := dist_triangle z x p
    have hh' : d < R / 4 := hD.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [hz] at hh
    linarith [hVR x hx]
  have hθlt : θ < 1 := by linarith
  have hres := hFz.trans_lt ((mul_lt_of_lt_one_left hdp hθlt).trans
    (hD.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hzy := (hbound hzR (hVsub hy) hres).trans (div_le_div_of_nonneg_right hFz hc.le)
  have hzx := dist_triangle z y x
  rw [hz, dist_comm y x] at hzx
  change (1 - θ / c) * d ≤ dist x y
  rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_comm θ d, mul_comm d θ]
  linarith only [hzy, hzx]

end OMA


open Set MeasureTheory OMA.S_mo_222236

namespace OMA

private theorem isOpen_add_perturbation_image
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {S : Set E}
    {P : E → E} {η : NNReal} (hη : η < 1) (hS : IsOpen S)
    (hP : LipschitzOnWith η P S) :
    IsOpen ((fun x => x + P x) '' S) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hS x hx
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hsub : Metric.closedBall x r ⊆ S :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  have hη' : (η : ℝ) < 1 := hη
  refine ⟨(1 - (η : ℝ)) * r, mul_pos (sub_pos.mpr hη') hr, ?_⟩
  intro z hz
  let B := Metric.closedBall x r
  letI : IsClosed B := Metric.isClosed_closedBall
  letI : CompleteSpace B := IsClosed.completeSpace_coe
  letI : Nonempty B := ⟨⟨x, Metric.mem_closedBall_self hr.le⟩⟩
  have hTmap (y : B) : z - P y.val ∈ B := by
    change dist (z - P y.val) x ≤ r
    have hy : dist y.val x ≤ r := y.property
    have hh := hP.dist_le_mul y.val (hsub y.property) x hx
    have hz' : dist z (x + P x) ≤ (1 - (η : ℝ)) * r := (Metric.mem_ball.mp hz).le
    calc
      dist (z - P y.val) x = ‖(z - (x + P x)) + (P x - P y.val)‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
      _ ≤ dist z (x + P x) + dist (P y.val) (P x) := by
        rw [dist_comm (P y.val), dist_eq_norm, dist_eq_norm]
        exact norm_add_le _ _
      _ ≤ r := by
        have hh' := mul_le_mul_of_nonneg_left hy η.coe_nonneg
        linarith
  let T : B → B := fun y => ⟨z - P y.val, hTmap y⟩
  have hT : ContractingWith η T := by
    refine ⟨hη, LipschitzWith.of_dist_le_mul ?_⟩
    intro y w
    change dist (z - P y.val) (z - P w.val) ≤ (η : ℝ) * dist y.val w.val
    rw [dist_eq_norm, show z - P y.val - (z - P w.val) = -(P y.val - P w.val) by abel,
      norm_neg, ← dist_eq_norm]
    exact hP.dist_le_mul y.val (hsub y.property) w.val (hsub w.property)
  let y := hT.fixedPoint T
  have he := congrArg Subtype.val (hT.fixedPoint_isFixedPt : T y = y)
  change z - P y.val = y.val at he
  exact ⟨y.val, hsub y.property, (sub_eq_iff_eq_add.mp he).symm⟩

private theorem dist_add_perturbation_bounds
    {E : Type*} [NormedAddCommGroup E] {x y : E} {P : E → E} {η : ℝ}
    (h : dist (P x) (P y) ≤ η * dist x y) :
    (1 - η) * dist x y ≤ dist (x + P x) (y + P y) ∧
      dist (x + P x) (y + P y) ≤ (1 + η) * dist x y := by
  have he : x + P x - (y + P y) = (x - y) + (P x - P y) := by abel
  rw [dist_eq_norm, dist_eq_norm, he]
  rw [dist_eq_norm, dist_eq_norm] at h
  constructor
  · have hlow := norm_sub_norm_le (x - y) (-(P x - P y))
    rw [norm_neg, sub_neg_eq_add] at hlow
    linarith
  · have hup := norm_add_le (x - y) (P x - P y)
    linarith

private noncomputable def chartOnes (n : ℕ) : Euclidean n :=
  WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))

private noncomputable def chartPerturb {n : ℕ} (A B : ℝ) (x : Euclidean n) :
    Euclidean n :=
  (A * (∑ j, x j) - B * ‖x‖ ^ 2) • chartOnes n

private theorem chartPerturb_apply {n : ℕ} (A B : ℝ) (x : Euclidean n) (i : Fin n) :
    chartPerturb A B x i = A * (∑ j, x j) - B * ‖x‖ ^ 2 := by
  change (A * (∑ j, x j) - B * ‖x‖ ^ 2) * 1 = _
  ring

private theorem abs_coordinate_le {n : ℕ} (x : Euclidean n) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem chartPerturb_dist {n : ℕ} {A B r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 2 * B * r ≤ A)
    {x y : Euclidean n} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    dist (chartPerturb A B x) (chartPerturb A B y) ≤
      A * (n + 1) * ‖chartOnes n‖ * dist x y := by
  have hlin : |∑ j, (x j - y j)| ≤ n * ‖x - y‖ := by
    calc
      _ ≤ ∑ j, |x j - y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, ‖x - y‖ := Finset.sum_le_sum fun j _ =>
        abs_coordinate_le (x - y) j
      _ = _ := by simp
  have hquad : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (2 * r) * ‖x - y‖ := by
    rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le x y) (abs_nonneg _)
      (by linarith [norm_nonneg x])
  rw [dist_eq_norm, dist_eq_norm, chartPerturb, chartPerturb, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  rw [show A * (n + 1) * ‖chartOnes n‖ * ‖x - y‖ =
    (A * (n + 1) * ‖x - y‖) * ‖chartOnes n‖ by ring]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show A * (∑ j, x j) - B * ‖x‖ ^ 2 - (A * (∑ j, y j) - B * ‖y‖ ^ 2) =
    A * (∑ j, (x j - y j)) - B * (‖x‖ ^ 2 - ‖y‖ ^ 2) by
      rw [Finset.sum_sub_distrib]; ring]
  calc
    _ ≤ |A * (∑ j, (x j - y j))| + |B * (‖x‖ ^ 2 - ‖y‖ ^ 2)| := abs_sub _ _
    _ ≤ A * (n * ‖x - y‖) + B * ((2 * r) * ‖x - y‖) := by
      simp only [abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
      exact add_le_add (mul_le_mul_of_nonneg_left hlin hA) (mul_le_mul_of_nonneg_left hquad hB)
    _ ≤ A * (n + 1) * ‖x - y‖ := by
      have hh := mul_le_mul_of_nonneg_right hr (norm_nonneg (x - y))
      linarith only [hh]

private theorem weighted_norm_sq {n : ℕ} (x y : Euclidean n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1) :
    ‖α • x + β • y‖ ^ 2 + α * β * ‖x - y‖ ^ 2 =
      α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ, real_inner_smul_left, real_inner_smul_right]
  linear_combination (α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2) * hab

private theorem chart_perturbation_chord {n : ℕ} {A B r K Q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : 2 * B * r ≤ A)
    (hKQ : 0 ≤ K * Q)
    {x y z : Euclidean n} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1)
    (hchord : ∀ j, α * x j + β * y j - z j ≤ K * Q)
    (hstrong : (1 + 2 * A * n) * (K * Q) + Q ≤ B * (α * β * ‖x - y‖ ^ 2))
    (i : Fin n) :
    α * (x + chartPerturb A B x) i + β * (y + chartPerturb A B y) i + Q ≤
      (z + chartPerturb A B z) i := by
  let w := α • x + β • y
  have hwEq (j : Fin n) : w j = α * x j + β * y j := rfl
  have hw : ‖w‖ ≤ r := calc
    _ ≤ ‖α • x‖ + ‖β • y‖ := norm_add_le _ _
    _ ≤ α * r + β * r := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα, abs_of_nonneg hβ]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hα) (mul_le_mul_of_nonneg_left hy hβ)
    _ = r := by rw [← add_mul, hab, one_mul]
  have hcoef (j : Fin n) : A - B * (w j + z j) ∈ Icc 0 (2 * A) := by
    have h := (abs_add_le (w j) (z j)).trans
      (add_le_add ((abs_coordinate_le w j).trans hw) ((abs_coordinate_le z j).trans hz))
    have hb' := mul_le_mul_of_nonneg_left h hB
    have hlin := le_abs_self (w j + z j)
    have hlin' := neg_le_abs (w j + z j)
    have hp := mul_le_mul_of_nonneg_left hlin hB
    have hn := mul_le_mul_of_nonneg_left hlin' hB
    exact ⟨by linarith, by linarith⟩
  have hsum :
      (∑ j, (A - B * (w j + z j)) * (w j - z j)) ≤ n * (2 * A * (K * Q)) := by
    calc
      _ ≤ ∑ _ : Fin n, 2 * A * (K * Q) := Finset.sum_le_sum fun j _ => by
        have h := hchord j
        rw [← hwEq] at h
        exact (mul_le_mul_of_nonneg_left h (hcoef j).1).trans
          (mul_le_mul_of_nonneg_right (hcoef j).2 hKQ)
      _ = _ := by simp
  have he :
      (∑ j, (A - B * (w j + z j)) * (w j - z j)) =
        A * ((∑ j, w j) - ∑ j, z j) - B * (‖w‖ ^ 2 - ‖z‖ ^ 2) := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hwsum : (∑ j, w j) = α * (∑ j, x j) + β * (∑ j, y j) := by
    simp only [hwEq, Finset.sum_add_distrib, Finset.mul_sum]
  have hi := hchord i
  rw [← hwEq] at hi
  rw [he, hwsum] at hsum
  have hnorm : ‖w‖ ^ 2 + α * β * ‖x - y‖ ^ 2 = α * ‖x‖ ^ 2 + β * ‖y‖ ^ 2 :=
    weighted_norm_sq x y hα hβ hab
  simp only [PiLp.add_apply, chartPerturb_apply]
  rw [hwEq] at hi
  have hn := congrArg (fun k : ℝ => B * k) hnorm
  linarith only [hi, hsum, hn, hstrong]

end OMA

open Set MeasureTheory OMA.S_mo_222236

namespace OMA

variable {M : Type*} [MetricSpace M]

private theorem inner_signedBasis_eq {n : ℕ} (i j : Fin n ⊕ Fin n) :
    inner ℝ (signedBasis i) (signedBasis j) =
      if Sum.elim id id i = Sum.elim id id j then (if i = j then 1 else -1) else 0 := by
  classical
  cases i <;> cases j <;>
    simp [signedBasis, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply,
      eq_comm, apply_ite] <;>
      exact fun h hn => (hn h).elim

private theorem comparisonCos_self {x a : M} (ha : a ≠ x) : comparisonCos x a a = 1 := by
  have hs := (Real.sinh_pos_iff.mpr (dist_pos.mpr ha.symm)).ne'
  have h := comparison_cos ha ha
  change comparisonCos x a a * _ = _ at h
  rw [dist_self, Real.cosh_zero] at h
  apply (mul_right_cancel₀ (mul_ne_zero hs hs))
  linarith only [h, Real.cosh_sq_sub_sinh_sq (dist x a)]

private theorem coshChart_locally_lipschitz {m : ℕ} {p : M} (a : Fin m → M)
    (ha : ∀ i, a i ≠ p) :
    ∃ R > (0 : ℝ), ∃ K : NNReal, LipschitzOnWith K (coshChart p a) (Metric.closedBall p R) := by
  have hall := Filter.eventually_all.mpr (fun i => eventually_anchor_slopes (ha i) (by norm_num : 0 < (1 : ℝ)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨r / 3, by positivity, 3 * ((m : NNReal) + 1), LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  by_cases h : x = y
  · subst y
    simp
  have hd := dist_pos.mpr h
  have hne' : y ≠ x := Ne.symm h
  have ht : dist x y < r := by
    have hh := dist_triangle x p y
    rw [dist_comm p y] at hh
    linarith [Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]
  have hp : (x, dist x y) ∈ Metric.ball (p, (0 : ℝ)) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg]
    exact ⟨(Metric.mem_closedBall.mp hx).trans_lt (by linarith), ht⟩
  have hco (i : Fin m) :
      |(coshChart p a y - coshChart p a x) i| ≤ 3 * dist x y := by
    obtain ⟨hne, hs⟩ := hball hp i
    obtain ⟨h₀, h₁⟩ := hs hd
    have hnear := coshCoordinate_slope_near (ha i) hne hne' h₀ h₁
    have habs := abs_sub ((coshCoordinate p (a i) y - coshCoordinate p (a i) x) /
      dist x y + comparisonCos x (a i) y) (comparisonCos x (a i) y)
    rw [add_sub_cancel_right, abs_div, abs_of_pos hd] at habs
    change |coshCoordinate p (a i) y - coshCoordinate p (a i) x| ≤ _
    apply (div_le_iff₀ hd).mp
    linarith only [hnear, habs, comparisonCos_abs_le_one x (a i) y]
  have hh := euclidean_norm_bound (coshChart p a y - coshChart p a x) (by positivity) hco
  rw [← dist_eq_norm, dist_comm (coshChart p a y)] at hh
  push_cast
  linarith only [hh]

private theorem descent_of_signed_basis_steps {m : ℕ} {F : M → Euclidean m} {U : Set M}
    {R θ : ℝ} (hR : 0 < R) (hθ : θ ≤ 1 / (16 * ((m : ℝ) + 1)))
    (hstep : ∀ x ∈ U, ∀ i : Fin m ⊕ Fin m, ∀ t ∈ Ioo (0 : ℝ) R,
      ∃ y : M, dist y x = t ∧ dist (F y) (F x + t • signedBasis i) ≤ θ * t) :
    ∀ x ∈ U, ∀ b : Euclidean m, b ≠ F x → ∀ r > (0 : ℝ), ∃ y : M,
      dist y x < r ∧ dist (F y) b + (1 / (8 * ((m : ℝ) + 1))) * dist y x < dist (F x) b := by
  intro x hx b hb r hr
  let v := b - F x
  let d := ‖v‖
  let N : ℝ := (m : ℝ) + 1
  let c := 1 / (8 * N)
  have hN : 0 < N := by dsimp [N]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hc8 : 8 * c ≤ 1 := by
    calc
      8 * c = 1 / N := by dsimp [c]; field_simp [hN.ne']
      _ ≤ 1 := (div_le_one₀ hN).mpr (by dsimp [N]; simp)
  have hdEq : dist (F x) b = d := by rw [dist_comm, dist_eq_norm]
  have hd : 0 < d := hdEq ▸ dist_pos.mpr hb.symm
  have hcoord : ∃ i : Fin m, d / (2 * N) ≤ |v i| := by
    by_contra! h
    have hv := euclidean_norm_bound v (show 0 ≤ d / (2 * N) by positivity) (fun i => (h i).le)
    change d ≤ N * (d / (2 * N)) at hv
    have he : N * (d / (2 * N)) = d / 2 := by field_simp
    rw [he] at hv
    linarith
  obtain ⟨i, hi⟩ := hcoord
  obtain ⟨j, hj⟩ : ∃ j : Fin m ⊕ Fin m, inner ℝ (signedBasis j) v = |v i| := by
    by_cases h : 0 ≤ v i
    · exact ⟨Sum.inr i, by rw [inner_pos_basis, abs_of_nonneg h]⟩
    · exact ⟨Sum.inl i, by rw [inner_neg_basis, abs_of_nonpos (le_of_not_ge h)]⟩
  let w := signedBasis j
  have hw : ‖w‖ = 1 := signedBasis_norm j
  have hinner : 4 * c * d ≤ inner ℝ w v := by
    change _ ≤ inner ℝ (signedBasis j) v
    rw [hj]
    convert hi using 1
    dsimp [c]
    field_simp
    <;> ring
  let t := min (r / 2) (min (R / 2) (c * d))
  have ht : 0 < t := lt_min (half_pos hr) (lt_min (half_pos hR) (mul_pos hc hd))
  have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have htR : t < R := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hR)
  have htd : t ≤ c * d := (min_le_right _ _).trans (min_le_right _ _)
  have htd' : t ≤ d := htd.trans (mul_le_of_le_one_left hd.le (by linarith))
  obtain ⟨y, hdy, hFy⟩ := hstep x hx j t ⟨ht, htR⟩
  have hnorm : ‖v - t • w‖ ≤ d - 2 * c * t := by
    have hright : 0 ≤ d - 2 * c * t := by
      have hh := mul_le_of_le_one_left ht.le (show 2 * c ≤ 1 by linarith)
      linarith
    apply (sq_le_sq₀ (norm_nonneg _) hright).mp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hw, mul_one,
      real_inner_smul_right, ← real_inner_comm v w]
    change d ^ 2 - 2 * (t * inner ℝ w v) + t ^ 2 ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hinner ht.le
    have h₂ := mul_le_mul_of_nonneg_left htd ht.le
    nlinarith only [h₁, h₂, sq_nonneg (2 * c * t), mul_nonneg ht.le (mul_pos hc hd).le]
  have hdist : dist (F x + t • w) b ≤ d - 2 * c * t := by
    rw [dist_comm, dist_eq_norm, sub_add_eq_sub_sub]
    exact hnorm
  refine ⟨y, hdy.trans_lt htr, ?_⟩
  rw [hdEq, hdy]
  have hh := (dist_triangle (F y) (F x + t • w) b).trans (add_le_add hFy hdist)
  have hθ' : θ ≤ c / 2 := by
    calc
      θ ≤ 1 / (16 * ((m : ℝ) + 1)) := hθ
      _ = c / 2 := by
        change 1 / (16 * N) = c / 2
        dsimp [c]
        field_simp [hN.ne']
        <;> ring
  have hs := mul_le_mul_of_nonneg_right hθ' ht.le
  linarith only [hh, hs, mul_pos hc ht]

private theorem dimension_lower_of_orthogonal_anchors {m : ℕ} [ProperSpace M] {p : M}
    (hgeo : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ IsGeodesicSegment γ)
    (hcurv : HasCurvatureLowerBoundMinusOne M) (a : Fin m ⊕ Fin m → M)
    (ha : ∀ i, a i ≠ p) {τ : ℝ} (hτ : 0 < τ)
    (hsmall : 7 * ((m : ℝ) + 1) * τ ≤ 1 / (16 * ((m : ℝ) + 1)))
    (hangle : ∀ i, Real.pi - τ < hyperbolicComparisonAngle p (a (.inl i)) (a (.inr i)))
    (hmodel : ∀ i j, |comparisonCos p (a i) (a j) - inner ℝ (signedBasis i) (signedBasis j)| < τ) :
    (m : ENNReal) ≤ dimH (univ : Set M) := by
  obtain ⟨R, hR, hs⟩ := uniform_coshChart_steps hgeo hcurv (a ∘ Sum.inl) (a ∘ Sum.inr)
    a signedBasis (fun i => ha (.inl i)) (fun i => ha (.inr i)) ha hτ hangle
    (fun i j => by
      change |comparisonCos p (a (.inl i)) (a j) + signedBasis j i| < τ
      simpa only [inner_neg_basis, sub_neg_eq_add] using hmodel (.inl i) j)
    (fun i j => by
      change |comparisonCos p (a (.inr i)) (a j) - signedBasis j i| < τ
      simpa only [inner_pos_basis] using hmodel (.inr i) j)
  let F := coshChart p (a ∘ Sum.inl)
  have hstep (x : M) (hx : x ∈ Metric.ball p R) (j : Fin m ⊕ Fin m)
      (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      ∃ y, dist y x = t ∧ dist (F y) (F x + t • signedBasis j) ≤ (7 * ((m : ℝ) + 1) * τ) * t := by
    obtain ⟨y, hy, h⟩ := hs x hx j t ht
    refine ⟨y, hy, h.trans_eq ?_⟩
    ring
  have hdesc := descent_of_signed_basis_steps hR hsmall hstep
  obtain ⟨r, hr, K, hLip⟩ := coshChart_locally_lipschitz (a ∘ Sum.inl) (fun i => ha (.inl i))
  let s := min r (R / 2)
  have hs' : 0 < s := lt_min hr (half_pos hR)
  have hsub : Metric.closedBall p s ⊆ Metric.ball p R :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR))
  have hcover : Metric.ball (F p) ((1 / (8 * ((m : ℝ) + 1))) * s) ⊆
      F '' Metric.closedBall p s := by
    intro b hb
    obtain ⟨y, hy, rfl, _⟩ := image_closedBall_of_descent (coshChart_continuous p (a ∘ Sum.inl))
      (by positivity) hdesc hs' hsub (by simpa only [dist_comm] using Metric.mem_ball.mp hb)
    exact ⟨y, hy, rfl⟩
  have hdim := dimH_mono hcover
  rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity))] at hdim
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hdim
  exact hdim.trans ((hLip.mono (Metric.closedBall_subset_closedBall (min_le_left _ _))).dimH_image_le.trans
    (dimH_mono (subset_univ _)))

private theorem midpoint_comparison_of_equal_coordinate
    (hcurv : HasCurvatureLowerBoundMinusOne M) {p a b x y z : M} {U : Set M} {τ : ℝ}
    (hap : a ≠ p) (hbp : b ≠ p) (hτ : 0 ≤ τ)
    (hbase : ∀ u ∈ U, a ≠ u ∧ b ≠ u ∧ Real.pi - τ ≤ hyperbolicComparisonAngle u a b)
    (hsmall : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ c ∈ ({a, b} : Set M),
      slopeBase p c u (dist u v) ≤ τ ∧ |slopeFactor p c u (dist u v) - 1| ≤ τ)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpath : dist x y = dist x z + dist z y)
    (heq : coshCoordinate p a x = coshCoordinate p a y) :
    |comparisonCos z a x| ≤ 15 * τ ∧ |comparisonCos z b x| ≤ 15 * τ := by
  let s (c u v : M) := (coshCoordinate p c v - coshCoordinate p c u) / dist u v
  have hrev (c u v : M) : s c v u = -s c u v := by
    dsimp [s]
    rw [dist_comm v u, ← neg_div, neg_sub]
  have hsum {u v : M} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
      s a u v + s b u v ≤ 5 * τ := by
    obtain ⟨ha, hb, hab⟩ := hbase u hu
    exact coshCoordinate_pair_slope_upper hcurv hap hbp ha hb hne.symm hτ hab
      (hsmall u hu v hv hne a (by simp)) (hsmall u hu v hv hne b (by simp))
  have hnear {u v : M} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
      |s a u v + comparisonCos u a v| ≤ 2 * τ ∧
      |s b u v + comparisonCos u b v| ≤ 2 * τ := by
    obtain ⟨ha, hb, _⟩ := hbase u hu
    obtain ⟨ha₀, ha₁⟩ := hsmall u hu v hv hne a (by simp)
    obtain ⟨hb₀, hb₁⟩ := hsmall u hu v hv hne b (by simp)
    exact ⟨coshCoordinate_slope_near hap ha hne.symm ha₀ ha₁,
      coshCoordinate_slope_near hbp hb hne.symm hb₀ hb₁⟩
  have hsa : s a x y = 0 := by simp [s, heq]
  -- Apply the paired slope bound from the other endpoint to control the second anchor.
  have hsb : -5 * τ ≤ s b x y := by
    have hh := hsum hy hx hxy.symm
    rw [hrev a x y, hrev b x y, hsa, neg_zero, zero_add] at hh
    linarith
  have hn := hnear hx hy hxy
  have hca : comparisonCos x a y ≤ 2 * τ := by
    have hh := (abs_le.mp hn.1).2
    rw [hsa, zero_add] at hh
    exact hh
  have hcb : comparisonCos x b y ≤ 7 * τ := by
    linarith only [(abs_le.mp hn.2).2, hsb]
  have hla : -3 * τ ≤ s a x z := by
    have hh := coshCoordinate_hinge_slope_lower hcurv hap (hbase x hx).1 hxz hyz hxy.symm
      hpath (hsmall x hx z hz hxz a (by simp)).2
    change _ ≤ s a x z at hh
    linarith only [hh, hca]
  have hlb : -8 * τ ≤ s b x z := by
    have hh := coshCoordinate_hinge_slope_lower hcurv hbp (hbase x hx).2.1 hxz hyz hxy.symm
      hpath (hsmall x hx z hz hxz b (by simp)).2
    change _ ≤ s b x z at hh
    linarith only [hh, hcb]
  have hs := hsum hx hz hxz
  obtain ⟨ha, hb⟩ := hnear hz hx hxz.symm
  rw [hrev a x z] at ha
  rw [hrev b x z] at hb
  constructor <;> apply abs_le.mpr
  · exact ⟨by linarith only [(abs_le.mp ha).1, hla, hτ],
      by linarith only [(abs_le.mp ha).2, hs, hlb]⟩
  · exact ⟨by linarith only [(abs_le.mp hb).1, hlb, hτ],
      by linarith only [(abs_le.mp hb).2, hs, hla, hτ]⟩

private theorem dimension_lower_of_added_pair {n : ℕ} [ProperSpace M] {z x y : M}
    (hgeo : ∀ u v : M, ∃ γ : ℝ → M, γ 0 = u ∧ γ 1 = v ∧ IsGeodesicSegment γ)
    (hcurv : HasCurvatureLowerBoundMinusOne M) (a : Fin n ⊕ Fin n → M)
    (ha : ∀ i, a i ≠ z) (hx : x ≠ z) (hy : y ≠ z)
    (hpath : dist x y = dist z x + dist z y)
    {τ : ℝ} (hτ : 0 < τ)
    (hsmall : 7 * ((n + 1 : ℕ) + 1 : ℝ) * τ ≤ 1 / (16 * ((n + 1 : ℕ) + 1 : ℝ)))
    (hangle : ∀ i, Real.pi - τ < hyperbolicComparisonAngle z (a (.inl i)) (a (.inr i)))
    (hmodel : ∀ i j, |comparisonCos z (a i) (a j) - inner ℝ (signedBasis i) (signedBasis j)| < τ)
    (hcross : ∀ i, |comparisonCos z (a i) x| < τ ∧ |comparisonCos z (a i) y| < τ) :
    (↑(n + 1) : ENNReal) ≤ dimH (univ : Set M) := by
  let A : Fin (n + 1) ⊕ Fin (n + 1) → M :=
    Sum.elim (Fin.snoc (a ∘ Sum.inl) x) (Fin.snoc (a ∘ Sum.inr) y)
  let e : Fin n ⊕ Fin n → Fin (n + 1) ⊕ Fin (n + 1) := Sum.map Fin.castSucc Fin.castSucc
  let l : Fin (n + 1) ⊕ Fin (n + 1) := Sum.inl (Fin.last n)
  let r : Fin (n + 1) ⊕ Fin (n + 1) := Sum.inr (Fin.last n)
  have he (i) : A (e i) = a i := by cases i <;> simp [A, e]
  have hl : A l = x := by simp [A, l]
  have hr : A r = y := by simp [A, r]
  have hcases (i : Fin (n + 1) ⊕ Fin (n + 1)) : (∃ j, i = e j) ∨ i = l ∨ i = r := by
    cases i with
    | inl i => exact Fin.lastCases (Or.inr (Or.inl rfl)) (fun j => Or.inl ⟨Sum.inl j, rfl⟩) i
    | inr i => exact Fin.lastCases (Or.inr (Or.inr rfl)) (fun j => Or.inl ⟨Sum.inr j, rfl⟩) i
  have hA (i) : A i ≠ z := by
    rcases hcases i with ⟨j, rfl⟩ | rfl | rfl
    · rw [he]; exact ha j
    · rwa [hl]
    · rwa [hr]
  have hflat := comparison_flat hx hy hpath
  have hangle' (i : Fin (n + 1)) :
      Real.pi - τ < hyperbolicComparisonAngle z (A (.inl i)) (A (.inr i)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Real.pi - τ < hyperbolicComparisonAngle z (A l) (A r)
      rw [hl, hr, hflat]
      linarith
    · change Real.pi - τ < hyperbolicComparisonAngle z (A (e (.inl j))) (A (e (.inr j)))
      simpa only [he] using hangle j
  have hold (i j) : inner ℝ (signedBasis (e i)) (signedBasis (e j)) =
      inner ℝ (signedBasis i) (signedBasis j) := by
    rw [inner_signedBasis_eq, inner_signedBasis_eq]
    cases i <;> cases j <;> simp [e]
  have horth (i j) (hj : j = l ∨ j = r) : inner ℝ (signedBasis (e i)) (signedBasis j) = 0 := by
    rcases hj with rfl | rfl <;> cases i <;>
      simp [inner_signedBasis_eq, e, l, r, Fin.castSucc_ne_last]
  have hnew (i j) (hj : j = l ∨ j = r) :
      |comparisonCos z (A (e i)) (A j) - inner ℝ (signedBasis (e i)) (signedBasis j)| < τ := by
    rw [horth i j hj, sub_zero, he]
    rcases hj with rfl | rfl
    · rw [hl]; exact (hcross i).1
    · rw [hr]; exact (hcross i).2
  have hmodel' (i j) :
      |comparisonCos z (A i) (A j) - inner ℝ (signedBasis i) (signedBasis j)| < τ := by
    rcases hcases i with ⟨i, rfl⟩ | hi
    · rcases hcases j with ⟨j, rfl⟩ | hj
      · simpa only [he, hold] using hmodel i j
      · exact hnew i j hj
    · rcases hcases j with ⟨j, rfl⟩ | hj
      · rw [comparisonCos_symm z (A i), real_inner_comm]
        exact hnew j i hi
      · have hcos : comparisonCos z x y = -1 := by simp [comparisonCos, hflat]
        rcases hi with rfl | rfl
        · rcases hj with rfl | rfl
          · rw [hl, comparisonCos_self hx, inner_signedBasis_eq]
            simpa [l] using hτ
          · rw [hl, hr, hcos, inner_signedBasis_eq]
            simpa [l, r] using hτ
        · rcases hj with rfl | rfl
          · rw [hr, hl, comparisonCos_symm z y x, hcos, inner_signedBasis_eq]
            simpa [l, r] using hτ
          · rw [hr, comparisonCos_self hy, inner_signedBasis_eq]
            simpa [r] using hτ
  exact dimension_lower_of_orthogonal_anchors hgeo hcurv A hA hτ hsmall hangle' hmodel'

private theorem near_orthogonal_distances_injective {n : ℕ} [ProperSpace M]
    (hdim : dimH (univ : Set M) = n)
    (hgeo : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ IsGeodesicSegment γ)
    (hcurv : HasCurvatureLowerBoundMinusOne M) (_hn : 0 < n) :
    ∃ κ > (0 : ℝ), ∀ (p : M) (a : Fin n ⊕ Fin n → M), (∀ i, a i ≠ p) →
      (∀ i j, |comparisonCos p (a i) (a j) - inner ℝ (signedBasis i) (signedBasis j)| < κ) →
      ∃ R > (0 : ℝ), InjOn (coshChart p (a ∘ Sum.inl)) (Metric.ball p R) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ) + 1
  let T := 1 / (16 * N) / (7 * N)
  let τ := T / 16
  have hN : 0 < N := by dsimp [N]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτT : 15 * τ < T := by dsimp [τ]; linarith
  have hτ' : τ < T := by linarith
  have hsmall : 7 * N * T ≤ 1 / (16 * N) := by
    apply le_of_eq
    dsimp [T]
    field_simp [hN.ne']
    <;> ring
  obtain ⟨κ, hκ, hκ'⟩ := comparisonAngle_near_pi (M := M) hτ
  refine ⟨min κ τ, lt_min hκ hτ, fun p a ha hmodel => ?_⟩
  let o : M × ℝ := (p, 0)
  have hslopes := Filter.eventually_all.mpr (fun i => eventually_anchor_slopes (ha i) hτ)
  have hf : ContinuousAt (Prod.fst : M × ℝ → M) o := continuous_fst.continuousAt
  have hangle (i : Fin n) : ∀ᶠ q : M × ℝ in 𝓝 o,
      Real.pi - τ < hyperbolicComparisonAngle q.1 (a (.inl i)) (a (.inr i)) := by
    have h := (hmodel (.inl i) (.inr i)).trans_le (min_le_left _ _)
    rw [inner_signedBasis_eq] at h
    have hp := hκ' (by simpa using h)
    have hh := (comparisonAngle_continuousAt (ha (.inl i)) (ha (.inr i))).comp hf
    have hc : ContinuousAt (fun q : M × ℝ =>
        hyperbolicComparisonAngle q.1 (a (.inl i)) (a (.inr i))) o := hh
    exact hc.eventually (lt_mem_nhds hp)
  have hcos (i j) : ∀ᶠ q : M × ℝ in 𝓝 o,
      |comparisonCos q.1 (a i) (a j) - inner ℝ (signedBasis i) (signedBasis j)| < τ := by
    have hh := (comparisonCos_continuousAt (ha i) (ha j)).comp hf
    have hc : ContinuousAt (fun q : M × ℝ => comparisonCos q.1 (a i) (a j)) o := hh
    exact (hc.sub continuousAt_const).abs.eventually
      (gt_mem_nhds ((hmodel i j).trans_le (min_le_right _ _)))
  have hall := hslopes.and ((Filter.eventually_all.mpr hangle).and
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hcos i)))
  obtain ⟨B, hB, hball⟩ := Metric.mem_nhds_iff.mp hall
  let U := Metric.ball p (B / 3)
  have hp (u : M) (hu : u ∈ U) {t : ℝ} (ht : 0 ≤ t) (htB : t < B) :
      (u, t) ∈ Metric.ball o B := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hu).trans (by linarith),
      by simpa [o, Real.dist_eq, abs_of_nonneg ht] using htB⟩
  have hzero (u : M) (hu : u ∈ U) := hball (hp u hu le_rfl hB)
  have hslope (i) (u : M) (hu : u ∈ U) (v : M) (hv : v ∈ U) (hne : u ≠ v) :
      slopeBase p (a i) u (dist u v) ≤ τ ∧ |slopeFactor p (a i) u (dist u v) - 1| ≤ τ := by
    have hd := dist_pos.mpr hne
    have hduv : dist u v < B := by
      have h := dist_triangle u p v
      rw [dist_comm p v] at h
      linarith [Metric.mem_ball.mp hu, Metric.mem_ball.mp hv]
    exact ((hball (hp u hu hd.le hduv)).1 i).2 hd
  let R := B / 10
  refine ⟨R, by dsimp [R]; positivity, ?_⟩
  intro x hx y hy hF
  by_contra hxy
  have hxy' : x ≠ y := hxy
  have hd := dist_pos.mpr hxy'
  obtain ⟨z, hxz, hzy⟩ := geodesic_step hgeo (x := x) (q := y)
    (t := dist x y / 2) ⟨half_pos hd, half_lt_self hd⟩
  have hxz' : x ≠ z := dist_pos.mp (hxz ▸ half_pos hd)
  have hyz' : y ≠ z := (dist_pos.mp (hzy ▸ sub_pos.mpr (half_lt_self hd))).symm
  have hpath : dist x y = dist x z + dist z y := by linarith only [hxz, hzy]
  have hxU : x ∈ U := Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (by dsimp [R]; linarith))
  have hyU : y ∈ U := Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans (by dsimp [R]; linarith))
  have hzU : z ∈ U := by
    have h₁ := dist_triangle z x p
    rw [dist_comm z x] at h₁
    have h₂ := dist_triangle x p y
    rw [dist_comm p y] at h₂
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_ball.mp hy
    dsimp [R] at hx' hy'
    apply Metric.mem_ball.mpr
    linarith only [h₁, h₂, hx', hy', hxz, hB]
  have hcross (i : Fin n) (u v : M) (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
      (huz : u ≠ z) (hvz : v ≠ z) (hpath' : dist u v = dist u z + dist z v)
      (heq : coshCoordinate p (a (.inl i)) u = coshCoordinate p (a (.inl i)) v) :
      |comparisonCos z (a (.inl i)) u| < T ∧ |comparisonCos z (a (.inr i)) u| < T := by
    have hb (w : M) (hw : w ∈ U) :
        a (.inl i) ≠ w ∧ a (.inr i) ≠ w ∧
          Real.pi - τ ≤ hyperbolicComparisonAngle w (a (.inl i)) (a (.inr i)) :=
      ⟨((hzero w hw).1 (.inl i)).1, ((hzero w hw).1 (.inr i)).1,
        ((hzero w hw).2.1 i).le⟩
    have hs (w : M) (hw : w ∈ U) (w' : M) (hw' : w' ∈ U) (hne : w ≠ w')
        (c : M) (hc : c ∈ ({a (.inl i), a (.inr i)} : Set M)) :
        slopeBase p c w (dist w w') ≤ τ ∧ |slopeFactor p c w (dist w w') - 1| ≤ τ := by
      rcases Set.mem_insert_iff.mp hc with rfl | hc
      · exact hslope (.inl i) w hw w' hw' hne
      · obtain rfl := Set.mem_singleton_iff.mp hc
        exact hslope (.inr i) w hw w' hw' hne
    have h := midpoint_comparison_of_equal_coordinate hcurv (ha (.inl i)) (ha (.inr i))
      hτ.le hb hs hu hv hzU huv huz hvz hpath' heq
    exact ⟨h.1.trans_lt hτT, h.2.trans_lt hτT⟩
  have heq (i : Fin n) :
      coshCoordinate p (a (.inl i)) x = coshCoordinate p (a (.inl i)) y :=
    congrArg (fun f : Euclidean n => f i) hF
  have hpath' : dist y x = dist y z + dist z x := by
    rw [dist_comm y x, dist_comm y z, dist_comm z x, add_comm]
    exact hpath
  have hc (i : Fin n ⊕ Fin n) : |comparisonCos z (a i) x| < T ∧ |comparisonCos z (a i) y| < T := by
    cases i with
    | inl i =>
      exact ⟨(hcross i x y hxU hyU hxy' hxz' hyz' hpath (heq i)).1,
        (hcross i y x hyU hxU hxy'.symm hyz' hxz' hpath' (heq i).symm).1⟩
    | inr i =>
      exact ⟨(hcross i x y hxU hyU hxy' hxz' hyz' hpath (heq i)).2,
        (hcross i y x hyU hxU hxy'.symm hyz' hxz' hpath' (heq i).symm).2⟩
  -- The endpoints of the geodesic supply the additional opposing pair at its midpoint.
  have H := dimension_lower_of_added_pair hgeo hcurv a
    (fun i => ((hzero z hzU).1 i).1) hxz' hyz' (by simpa only [dist_comm x z] using hpath)
    hT hsmall (fun i => by have h := (hzero z hzU).2.1 i; linarith)
    (fun i j => ((hzero z hzU).2.2 i j).trans hτ') hc
  rw [hdim] at H
  exact (Nat.not_succ_le_self n) (by exact_mod_cast H)

private theorem normalised_distance_chart {n : ℕ} [ProperSpace M]
    (hdim : dimH (univ : Set M) = n)
    (hgeo : ∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ IsGeodesicSegment γ)
    (hcurv : HasCurvatureLowerBoundMinusOne M)
    (p : M) (hp : IsRegularPoint n p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (V : Set M) (a : Fin n → M) (c : Fin n → ℝ) (f : M → Euclidean n),
      IsOpen V ∧ p ∈ V ∧ V ⊆ Metric.ball p 1 ∧ IsOpen (f '' V) ∧
      (∀ j, 0 < c j) ∧
      (∀ x j, f x j = c j * (Real.cosh (dist x (a j)) - Real.cosh (dist p (a j)))) ∧
      (∀ x ∈ V, ∀ y ∈ V,
        dist x y / (1 + δ) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ (1 + δ) * dist x y) := by
  cases n with
  | zero =>
    haveI : Subsingleton (Euclidean 0) := ⟨fun x y => by ext i; exact Fin.elim0 i⟩
    have hs (x : M) : x = p := by
      by_contra hxp
      have hd : 0 < dist p x := dist_pos.mpr (Ne.symm hxp)
      obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := hgeo p x
      obtain ⟨r₀, hr₀, hreg⟩ := hp (1 / 2) (by norm_num)
      let r := min (r₀ / 2) (dist p x / 2)
      have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hd)
      have hrr₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
      have hrd : r < dist p x := (min_le_right _ _).trans_lt (half_lt_self hd)
      let t := r / dist p x
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_pos hr hd).le, (div_le_one₀ hd).mpr hrd.le⟩
      have hdist : dist p (γ t) = r := by
        have h := hγ 0 (by simp) t ht
        rwa [hγ₀, hγ₁, zero_sub, abs_neg, abs_of_nonneg ht.1, div_mul_cancel₀ _ hd.ne'] at h
      obtain ⟨f, _, _, hf, _⟩ := hreg r hr hrr₀
      have hclose := hf p (Metric.mem_closedBall_self hr.le) (γ t)
        (show dist (γ t) p ≤ r by rw [dist_comm, hdist])
      rw [Subsingleton.elim (f p) (f (γ t)), dist_self, hdist, div_self hr.ne'] at hclose
      norm_num at hclose
    let f : M → Euclidean 0 := fun _ => 0
    have him : f '' (univ : Set M) = univ := by
      ext z
      exact ⟨fun _ => mem_univ _, fun _ => ⟨p, mem_univ _, Subsingleton.elim _ _⟩⟩
    refine ⟨univ, Fin.elim0, Fin.elim0, f, isOpen_univ, mem_univ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      simp [hs x]
    · simp [him]
    · intro j
      exact Fin.elim0 j
    · intro x j
      exact Fin.elim0 j
    · intro x _ y _
      rw [hs x, hs y, dist_self, dist_self, zero_div, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  | succ n =>
    obtain ⟨κ, hκ, hinj⟩ := near_orthogonal_distances_injective hdim hgeo hcurv (Nat.succ_pos n)
    let θ := min (δ / 8) (1 / 8)
    have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
    have hθδ : 8 * θ ≤ δ := by have := min_le_left (δ / 8) (1 / 8); linarith
    have hθ₁ : 8 * θ ≤ 1 := by have := min_le_right (δ / 8) (1 / 8); linarith
    let c := 1 - 2 * θ
    have hc : 0 < c := by dsimp [c]; linarith
    have hct : c + θ < 1 := by dsimp [c]; linarith
    let N : ℝ := ((n + 1 : ℕ) : ℝ) + 1
    have hN : 0 < N := by dsimp [N]; positivity
    let τ := min κ (θ / (14 * N))
    have hτ : 0 < τ := lt_min hκ (by positivity)
    have hτ' : 7 * N * τ ≤ θ / 2 := by
      calc
        _ ≤ 7 * N * (θ / (14 * N)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = _ := by field_simp [hN.ne']; ring
    obtain ⟨a, ha, hmodel, R, hR, hstep⟩ :=
      regular_coshChart_steps hp hgeo hcurv hτ (half_pos hθ)
    obtain ⟨r, hr, hj⟩ := hinj p a ha (fun i j => (hmodel i j).trans_le (min_le_left _ _))
    let F := coshChart p (a ∘ Sum.inl)
    have hsteps : ∀ x ∈ Metric.ball p (min R r), ∀ w : Euclidean (n + 1), ‖w‖ = 1 →
        ∀ t ∈ Ioo (0 : ℝ) R, ∃ y, dist y x = t ∧ dist (F y) (F x + t • w) ≤ θ * t := by
      intro x hx w hw t ht
      have hx' : x ∈ Metric.ball p R :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
      obtain ⟨y, hy, hh⟩ := hstep x hx' w hw t ht
      exact ⟨y, hy, hh.trans (mul_le_mul_of_nonneg_right (by change 7 * N * τ + θ / 2 ≤ θ; linarith)
        ht.1.le)⟩
    obtain ⟨V, hV, hpV, hVsmall, hVo, hdist⟩ :=
      chart_of_uniform_steps (coshChart_continuous p (a ∘ Sum.inl)) p
        (lt_min hR hr) hR hθ.le hc hct
        (hj.mono (fun x hx =>
          Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _)))) hsteps
    refine ⟨V, a ∘ Sum.inl, fun i => (Real.sinh (dist p (a (.inl i))))⁻¹, F,
      hV, hpV, hVsmall, hVo, ?_, ?_, ?_⟩
    · intro i
      exact inv_pos.mpr (Real.sinh_pos_iff.mpr (dist_pos.mpr (ha (.inl i)).symm))
    · intro x i
      change (Real.cosh (dist x (a (.inl i))) - Real.cosh (dist p (a (.inl i)))) /
          Real.sinh (dist p (a (.inl i))) =
        (Real.sinh (dist p (a (.inl i))))⁻¹ *
          (Real.cosh (dist x (a (.inl i))) - Real.cosh (dist p (a (.inl i))))
      rw [div_eq_mul_inv, mul_comm]
    · intro x hx y hy
      have hD := hdist x hx y hy
      have hdpos : 0 < 1 + δ := by linarith
      have ht := mul_nonneg hδ.le (show 0 ≤ 1 - 8 * θ by linarith)
      have hl : 1 ≤ c * (1 + δ) := by dsimp [c]; linarith only [ht, hθδ, hδ.le]
      have hu : c ≤ (1 + δ) * (c - θ) := by dsimp [c]; linarith only [ht, hθδ, hδ.le]
      constructor
      · have H := (le_div_iff₀ hc).mp hD.1
        apply (div_le_iff₀ hdpos).mpr
        calc
          dist x y = dist x y * 1 := (mul_one _).symm
          _ ≤ dist x y * (c * (1 + δ)) := mul_le_mul_of_nonneg_left hl dist_nonneg
          _ = dist x y * c * (1 + δ) := by ring
          _ ≤ dist (F x) (F y) * (1 + δ) := mul_le_mul_of_nonneg_right H hdpos.le
      · have H : 1 ≤ (1 + δ) * (1 - θ / c) := by
          have he : (1 + δ) * (1 - θ / c) * c = (1 + δ) * (c - θ) := by
            rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hc.ne']
          exact le_of_mul_le_mul_right (by rw [one_mul, he]; exact hu) hc
        have H₁ := mul_le_mul_of_nonneg_right H (dist_nonneg (x := F x) (y := F y))
        have H₂ := mul_le_mul_of_nonneg_left hD.2 hdpos.le
        linarith only [H₁, H₂]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_222236.main := by
  intro M hM n hproper hdim hgeo hcurv p hp ε hε
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₄ : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : 4 * δ ≤ ε := by have := min_le_left (ε / 4) (1 / 4); linarith
  have hδ₁ : 0 ≤ 1 - δ := by linarith
  have hδplus : 0 < 1 + δ := by linarith
  let η : NNReal := ⟨δ, hδ.le⟩
  have hη : η < 1 := by change δ < 1; linarith
  obtain ⟨V, a, c, f, hV, hpV, hVball, hVo, hc, hfa, hf⟩ :=
    OMA.normalised_distance_chart hdim hgeo hcurv p hp δ hδ
  have hfp : f p = 0 := by
    ext j
    change f p j = 0
    rw [hfa, sub_self, mul_zero]
  have hfcont : ContinuousOn f V :=
    (LipschitzOnWith.of_dist_le_mul (K := 1 + η) fun x hx y hy =>
      (hf x hx y hy).2).continuousOn
  let C : Fin n → ℝ := fun j => Real.cosh (dist p (a j) + 1)
  let K : ℝ := ∑ j, c j * C j
  have hC (j : Fin n) : 0 < C j := Real.cosh_pos _
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => mul_nonneg (hc j).le (hC j).le
  have hKC (j : Fin n) : c j * C j ≤ K :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hc i).le (hC i).le) (Finset.mem_univ j)
  let A := δ / (((n : ℝ) + 1) * (‖OMA.chartOnes n‖ + 1))
  have hA : 0 < A := by dsimp [A]; positivity
  have hAη : A * (n + 1) * ‖OMA.chartOnes n‖ ≤ δ := by
    have hD : 0 < ((n : ℝ) + 1) * (‖OMA.chartOnes n‖ + 1) := by positivity
    dsimp [A]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hD).mpr
    have hP : 0 ≤ δ * ((n : ℝ) + 1) := by positivity
    linarith only [hP]
  let B₀ := (1 + 2 * A * n) * K + 1
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  let B := B₀ * (1 + δ) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  let r := A / (2 * B)
  have hr : 0 < r := by dsimp [r]; positivity
  have hsmall : 2 * B * r ≤ A := by
    dsimp [r]
    apply le_of_eq
    field_simp [hB.ne']
  let U := V ∩ f ⁻¹' Metric.ball 0 r
  have hU : IsOpen U := hfcont.isOpen_inter_preimage hV Metric.isOpen_ball
  have hpU : p ∈ U := by
    refine ⟨hpV, ?_⟩
    change f p ∈ Metric.ball 0 r
    rw [hfp]
    exact Metric.mem_ball_self hr
  let P := OMA.chartPerturb (n := n) A B
  have hP : LipschitzOnWith η P (Metric.ball 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : ‖x‖ ≤ r := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le
    have hy' : ‖y‖ ≤ r := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le
    exact (OMA.chartPerturb_dist hA.le hB.le hsmall hx' hy').trans
      (mul_le_mul_of_nonneg_right hAη dist_nonneg)
  have hV' : f '' U = (f '' V) ∩ Metric.ball 0 r := Set.image_inter_preimage _ _ _
  have hUC (x : M) (hx : x ∈ U) (j : Fin n) : Real.cosh (dist x (a j)) ≤ C j := by
    have hd := dist_triangle x p (a j)
    have hx' := Metric.mem_ball.mp (hVball hx.1)
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
    linarith
  let g : M → Euclidean n := fun x => f x + P (f x)
  refine ⟨U, g, -2, hU, hpU, ?_, by norm_num, ?_, ?_⟩
  · have him : g '' U = (fun z => z + P z) '' (f '' U) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [him, hV']
    exact OMA.isOpen_add_perturbation_image hη (hVo.inter Metric.isOpen_ball)
      (hP.mono inter_subset_right)
  · intro i γ hγ hmaps
    refine ⟨convex_Icc _ _, ?_⟩
    intro s hs t ht α β hα hβ hab
    let u := α * s + β * t
    have hu : u ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hs ht hα hβ hab
    have hsU := hmaps hs
    have htU := hmaps ht
    have huU := hmaps hu
    let L := dist (γ s) (γ t)
    let Q := α * β * L ^ 2
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hJ (j : Fin n) : α * f (γ s) j + β * f (γ t) j - f (γ u) j ≤ K * Q := by
      have h := OMA.cosh_geodesic_upper hcurv hγ (a j) hs ht hα hβ hab
      change _ ≤ Real.cosh (dist (γ u) (a j)) + _ * Q at h
      have h₁ := mul_le_mul_of_nonneg_left h (hc j).le
      have h₂ : (Real.cosh (dist (γ s) (a j)) + Real.cosh (dist (γ t) (a j))) / 2 ≤ C j := by
        linarith [hUC _ hsU j, hUC _ htU j]
      have h₃ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h₂ (hc j).le).trans (hKC j)) hQ
      have he := congrArg (fun k : ℝ => (c j * Real.cosh (dist p (a j))) * k) hab
      rw [hfa, hfa, hfa]
      linarith only [h₁, h₃, he]
    have hlow : L ≤ ‖f (γ s) - f (γ t)‖ * (1 + δ) := by
      apply (div_le_iff₀ hδplus).mp
      rw [← dist_eq_norm]
      exact (hf _ hsU.1 _ htU.1).1
    have hlow₂ := pow_le_pow_left₀ (show 0 ≤ L from dist_nonneg) hlow 2
    rw [mul_pow] at hlow₂
    have hstrong : (1 + 2 * A * n) * (K * Q) + Q ≤
        B * (α * β * ‖f (γ s) - f (γ t)‖ ^ 2) := by
      have hh := mul_le_mul_of_nonneg_left hlow₂ (show 0 ≤ B₀ * (α * β) by positivity)
      dsimp only [B, B₀, Q] at hh ⊢
      linarith only [hh]
    have hnorm (x : M) (hx : x ∈ U) : ‖f x‖ ≤ r := by
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hx.2).le
    have hq := OMA.chart_perturbation_chord hA.le hB.le hsmall (mul_nonneg hK hQ)
      (hnorm _ hsU) (hnorm _ htU) (hnorm _ huU) hα hβ hab hJ hstrong i
    change α * g (γ s) i + β * g (γ t) i + Q ≤ g (γ u) i at hq
    let D := dist (γ 0) (γ 1)
    have hL : L = |s - t| * D := hγ s hs t ht
    have hsq : α * (D * s) ^ 2 + β * (D * t) ^ 2 - (D * u) ^ 2 = Q := by
      dsimp only [Q, u]
      rw [hL]
      simp only [mul_pow, sq_abs]
      linear_combination -(α * s ^ 2 + β * t ^ 2) * D ^ 2 * hab
    change α * (g (γ s) i - ((-2 : ℝ) / 2) * (D * s) ^ 2) +
      β * (g (γ t) i - ((-2 : ℝ) / 2) * (D * t) ^ 2) ≤
        g (γ u) i - ((-2 : ℝ) / 2) * (D * u) ^ 2
    linarith only [hq, hsq]
  · intro x hx y hy
    have hDx := hf x hx.1 y hy.1
    have hg := OMA.dist_add_perturbation_bounds (hP.dist_le_mul (f x) hx.2 (f y) hy.2)
    have hεplus : 0 < 1 + ε := by linarith
    have hcross : 1 + δ ≤ (1 - δ) * (1 + ε) := by
      have h₁ := mul_le_mul_of_nonneg_left hδε hδ₁
      have h₂ : 0 ≤ δ * (1 - 2 * δ) := mul_nonneg hδ.le (by linarith)
      linarith only [h₁, h₂]
    have hsquare : (1 + δ) ^ 2 ≤ 1 + ε := by
      have h₁ := mul_nonneg hδ.le hδ₁
      linarith only [h₁, hδε, hδ.le]
    constructor
    · calc
        dist x y / (1 + ε) ≤ (1 - δ) * (dist x y / (1 + δ)) := by
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ hεplus hδplus).mpr
          have h := mul_le_mul_of_nonneg_left hcross (dist_nonneg (x := x) (y := y))
          linarith only [h]
        _ ≤ (1 - δ) * dist (f x) (f y) := mul_le_mul_of_nonneg_left hDx.1 hδ₁
        _ ≤ dist (g x) (g y) := hg.1
    · calc
        dist (g x) (g y) ≤ (1 + δ) * dist (f x) (f y) := hg.2
        _ ≤ (1 + δ) * ((1 + δ) * dist x y) := mul_le_mul_of_nonneg_left hDx.2 hδplus.le
        _ = (1 + δ) ^ 2 * dist x y := by ring
        _ ≤ (1 + ε) * dist x y := mul_le_mul_of_nonneg_right hsquare dist_nonneg
